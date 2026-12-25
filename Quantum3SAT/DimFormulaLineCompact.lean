/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineChart
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Compactness bounds the number of product lines

Normalize each factor on its unit sphere. At the central product clauses,
any proposed tuple with more entries than matchings either violates an
equation or has two entries with the same matching. In the second case
local uniqueness prevents these entries from separating into distinct
solution lines. Compactness gives one neighborhood for all tuples.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

private theorem normalized_distinct (h : DistinctProducts e c z) :
    ∃ w : J → V → LocalVec, DistinctProducts e c w ∧
      ∀ j v, w j v ∈ Metric.sphere (0 : LocalVec) 1 := by
  let t (j) (v) := (‖z j v‖ : ℂ)⁻¹
  let w (j) (v) := t j v • z j v
  let s (j) := ∏ v, t j v
  have hne (j) : s j ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v _
    simp [t, pureState_ne_zero_iff.mp (h.2.1 j) v]
  have heq (j) : pureState (w j) = s j • pureState (z j) := ProductChart.pure_scale _ _
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [heq]
    exact Submodule.smul_mem _ _ (h.1 j)
  · intro j
    rw [heq]
    exact smul_ne_zero (hne j) (h.2.1 j)
  · intro j k hjk a ha
    apply h.2.2 j k hjk ((s j)⁻¹ * (a * s k))
    rw [← smul_smul, ← smul_smul, ← heq k, ← ha, heq j, inv_smul_smul₀ (hne j)]
  · intro j v
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (pureState_ne_zero_iff.mp (h.2.1 j) v)

private theorem closed_solutions (e : I → Finset V) (J : Type) :
    IsClosed {p : (I → Vec V) × (J → V → LocalVec) |
      ∀ j, pureState (p.2 j) ∈ solution e (rows e p.1)} := by
  simp only [mem_solution, Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun y =>
    isClosed_eq ?_ continuous_const
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
  · unfold lifted rows localize
    split <;> fun_prop
  · unfold pureState
    fun_prop

variable [Fintype I] [DecidableEq I] [Fintype J] {f : I → V → LocalVec}

private theorem fixed_tuple_exclusion (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) (hj : sdrCount e < Fintype.card J)
    (z : J → V → LocalVec) (hz : ∀ j v, z j v ≠ 0) :
    ∀ᶠ p in 𝓝 (prodRows e f, z), ¬ DistinctProducts e (rows e p.1) p.2 := by
  by_cases hm : ∀ j, pureState (z j) ∈ solution e (rows e (prodRows e f))
  · rw [rows_prodRows] at hm
    have hw (j : J) : ∃ a : Representative e,
        ∀ i, pairing (f i (a.val i)) (z j (a.val i)) = 0 := by
      obtain ⟨a, hain, ha, hp⟩ := ht.extract_sdr (hz j) (hm j)
      exact ⟨⟨a, hain, ha⟩, hp⟩
    choose a ha using hw
    obtain ⟨j, k, hjk, hmatch⟩ := Fintype.exists_ne_map_eq_of_card_lt a
      (by rw [card_representative]; exact hj)
    obtain ⟨L, hL⟩ := ProductChart.predictor ht hc (a j)
    have hsingle (i : J) (heq : a j = a i) :
        ∀ᶠ p in 𝓝 (prodRows e f, z),
          pureState (p.2 i) ≠ 0 → pureState (p.2 i) ∈ solution e (rows e p.1) →
          ∃ t : ℂ, t ≠ 0 ∧ pureState (p.2 i) = t • L p.1 := by
      have hcont : ContinuousAt (fun p : (I → Vec V) × (J → V → LocalVec) =>
          (p.1, p.2 i)) (prodRows e f, z) := by fun_prop
      exact hcont.eventually (p := fun q =>
        pureState q.2 ≠ 0 → pureState q.2 ∈ solution e (rows e q.1) →
          ∃ t : ℂ, t ≠ 0 ∧ pureState q.2 = t • L q.1)
        (hL _ (hz i) (by rw [heq]; exact ha i))
    filter_upwards [hsingle j rfl, hsingle k hmatch] with p h₁ h₂
    intro h
    obtain ⟨u, _, hu⟩ := h₁ (h.2.1 j) (h.1 j)
    obtain ⟨v, hv₀, hv⟩ := h₂ (h.2.1 k) (h.1 k)
    apply h.2.2 j k hjk (u * v⁻¹)
    rw [hu, hv, ← smul_smul, inv_smul_smul₀ hv₀]
  · have hn := (closed_solutions e J).isOpen_compl.mem_nhds
      (x := (prodRows e f, z)) hm
    filter_upwards [hn] with p hp
    exact fun h => hp h.1

/-- A Euclidean neighborhood of a transverse product instance admits no
family of product solutions on more lines than there are matchings. -/
theorem Transverse.nearby_product_upper (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) (hj : sdrCount e < Fintype.card J) :
    ∀ᶠ c in 𝓝 (prodRows e f), ¬ HasProductLines J e (rows e c) := by
  let K : Set (J → V → LocalVec) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.sphere 0 1
  have hk : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_sphere _ _
  have h : ∀ᶠ c in 𝓝 (prodRows e f), ∀ z ∈ K, ¬ DistinctProducts e (rows e c) z := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    apply fixed_tuple_exclusion ht hc hj z
    intro j v h
    have hn := hz j (Set.mem_univ _) v (Set.mem_univ _)
    rw [Metric.mem_sphere, h, dist_self] at hn
    exact zero_ne_one hn
  filter_upwards [h] with c hc'
  rintro ⟨z, hz⟩
  obtain ⟨w, hw, hn⟩ := normalized_distinct hz
  exact hc' w (fun j _ v _ => hn j v) hw

end Quantum3SAT
