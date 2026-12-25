/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormula

/-!
# Square incidence systems

When the number of sites equals the number of clauses, an incident surjection
must use every site. Its inverse is a system of distinct representatives, and
this identifies the alternating formula with the number of such systems.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

open scoped Classical

/-- The number of systems of distinct representatives of the indexed supports. -/
noncomputable def sdrCount (e : I → Finset V) : ℕ :=
  (univ.filter fun a : I → V => Function.Injective a ∧ ∀ i, a i ∈ e i).card

/-- A positive count is equivalent to existence of a system of distinct representatives. -/
theorem sdrCount_pos_iff (e : I → Finset V) : 0 < sdrCount e ↔ SDR e := by
  simp [sdrCount, card_pos, Finset.Nonempty, SDR]

/-- In the square case, taking the inverse of a surjection is a bijection
between the two finite sets being counted. -/
theorem surjectionCount_univ_eq_sdrCount (e : I → Finset V)
    (h : Fintype.card I = Fintype.card V) :
    surjectionCount e univ = sdrCount e := by
  unfold surjectionCount sdrCount
  refine card_bij (fun f hf i => (Function.surjInv (mem_filter.mp hf).2.1 i).val) ?_ ?_ ?_
  · intro f hf
    obtain ⟨honto, hinc⟩ := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      have heq : Function.surjInv honto i = Function.surjInv honto j := Subtype.ext hij
      simpa only [Function.surjInv_eq] using congrArg f heq
    · intro i
      simpa only [Function.surjInv_eq] using hinc (Function.surjInv honto i)
  · intro f hf g hg hfg
    have hf' := (mem_filter.mp hf).2.1
    have hg' := (mem_filter.mp hg).2.1
    have hfg' (i : I) : Function.surjInv hf' i = Function.surjInv hg' i :=
      Subtype.ext (congrFun hfg i)
    have hb : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf', by simp [h]⟩
    funext v
    have hv : Function.surjInv hf' (f v) = v := hb.1 (Function.surjInv_eq _ _)
    calc
      f v = g (Function.surjInv hg' (f v)) := (Function.surjInv_eq _ _).symm
      _ = g v := by rw [← hfg', hv]
  · intro a ha
    obtain ⟨hinj, hinc⟩ := (mem_filter.mp ha).2
    have hs : Function.Surjective a :=
      ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hinj, h⟩).2
    let f : ↥(univ : Finset V) → I := fun v => Function.surjInv hs v.val
    have hf (v : ↥(univ : Finset V)) : a (f v) = v.val := Function.surjInv_eq _ _
    have honto : Function.Surjective f := fun i =>
      ⟨⟨a i, mem_univ _⟩, hinj (hf _)⟩
    have hfinc (v : ↥(univ : Finset V)) : v.val ∈ e (f v) := by
      simpa only [hf v] using hinc (f v)
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, honto, hfinc⟩, ?_⟩
    funext i
    simpa only [Function.surjInv_eq] using (hf (Function.surjInv honto i)).symm

/-- Every site must be used in a square system. In particular, the weighted
alternating sum is independent of the weights. -/
theorem weighted_square (e : I → Finset V) (h : Fintype.card I = Fintype.card V)
    (w : V → ℤ) :
    (∑ S : Finset I, (-1 : ℤ) ^ S.card * ∏ v, (w v - (deg e S v : ℤ))) =
      sdrCount e := by
  rw [weighted_surjections, sum_eq_single_of_mem univ (mem_univ _)]
  · simp [surjectionCount_univ_eq_sdrCount e h, h]
  · intro T _ hT
    have hlt : T.card < Fintype.card I := by
      rw [h, ← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hT⟩)
    simp [surjectionCount_zero_of_lt e hlt]

/-- For equal numbers of sites and clauses the dimension formula counts SDRs.
This identity holds even without sparsity or an a priori SDR. -/
theorem formula_square (e : I → Finset V) (h : Fintype.card I = Fintype.card V) :
    formula e = sdrCount e :=
  weighted_square e h (fun _ => 2)

end Quantum3SAT
