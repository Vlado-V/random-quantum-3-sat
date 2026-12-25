/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCore
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Existence of a product state for arbitrary supports

A nonzero product can be normalized one factor at a time. Compactness of the
normalized parameter space makes existence closed in the coefficients.
The matching criterion at a transverse specialization then transfers to
generic coefficients. Its positive direction extends to all coefficients.
-/
@[expose] public section

open Finset Filter Topology MvPolynomial
open scoped Classical BigOperators
namespace Quantum3SAT
variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V}

/-- The kernel contains a nonzero pure state. -/
def HasPureSolution (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ z, pureState z ∈ solution e c ∧ pureState z ≠ 0

theorem HasPureSolution.dim_pos (h : HasPureSolution e c) : 0 < dim e c := by
  obtain ⟨z, hz, hn⟩ := h
  rw [dim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact fun hb => hn ((Submodule.eq_bot_iff _).mp hb _ hz)

private theorem pure_iff_family : HasPureSolution e c ↔ HasPureFamily Unit e c := by
  constructor
  · rintro ⟨z, hm, hn⟩
    exact ⟨fun _ => z, fun _ => hm, linearIndependent_unique_iff.mpr hn⟩
  · rintro ⟨z, hm, hn⟩
    exact ⟨z (), hm (), linearIndependent_unique_iff.mp hn⟩

private abbrev UnitFactors (V : Type) := V → Metric.sphere (0 : LocalVec) 1

private theorem pure_iff_normalized :
    HasPureSolution e c ↔
      ∃ z : UnitFactors V, pureState (fun v => (z v).val) ∈ solution e c := by
  constructor
  · rintro ⟨z, hm, hn⟩
    let t := fun v => (‖z v‖ : ℂ)⁻¹
    have ht (v : V) : t v • z v ∈ Metric.sphere (0 : LocalVec) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (pureState_ne_zero_iff.mp hn v)
    refine ⟨fun v => ⟨_, ht v⟩, ?_⟩
    have he : pureState (fun v => t v • z v) = (∏ v, t v) • pureState z := by
      funext x
      simp only [pureState, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    exact he.symm ▸ Submodule.smul_mem _ _ hm
  · rintro ⟨z, hz⟩
    refine ⟨_, hz, pureState_ne_zero_iff.mpr ?_⟩
    intro v h
    have hs := (z v).property
    rw [Metric.mem_sphere, h, dist_self] at hs
    exact zero_ne_one hs

/-- Product satisfiability is a closed condition, including at degenerate
coefficients. Restricting each local factor to its unit sphere avoids zero. -/
theorem isClosed_hasPureSolution (e : I → Finset V) :
    IsClosed {c | HasPureSolution e (rows e c)} := by
  let A := {p : (I → Vec V) × UnitFactors V |
    pureState (fun v => (p.2 v).val) ∈ solution e (rows e p.1)}
  have ha : IsClosed A := by
    simp only [A, mem_solution, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
    · unfold lifted rows localize
      split <;> fun_prop
    · refine continuous_finsetProd _ fun v _ => ?_
      exact (continuous_apply (x v)).comp
        (continuous_subtype_val.comp ((continuous_apply v).comp continuous_snd))
  have h : {c | HasPureSolution e (rows e c)} = Prod.fst '' A := by
    ext c
    rw [Set.mem_ofPred, pure_iff_normalized]
    exact ⟨fun ⟨z, hz⟩ => ⟨(c, z), hz, rfl⟩, fun ⟨p, hp, he⟩ => he ▸ ⟨p.2, hp⟩⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ha

variable [Fintype I]

/-- At a transverse specialization the SDR test for a single product solution
persists locally. The two directions use continuation and compactness respectively. -/
private theorem nearby_pure_iff {f : I → V → LocalVec} (ht : Transverse e f) :
    ∀ᶠ c in 𝓝 (prodRows e f), HasPureFamily Unit e (rows e c) ↔ SDR e := by
  by_cases h : SDR e
  · obtain ⟨z, hz⟩ := ht.exists_clean h
    have hi : LinearIndependent ℂ (fun _ : Unit => pureState z) :=
      linearIndependent_unique_iff.mpr (pureState_ne_zero_iff.mpr hz.1)
    have hs := HasPureFamily.nearby (z := fun _ : Unit => z) hi
      (fun _ => exists_solution_branch ht hz)
    exact hs.mono fun _ hc => iff_of_true hc h
  · have hnone : prodRows e f ∈ {c | HasPureSolution e (rows e c)}ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_ofPred, rows_prodRows]
      exact fun hs => h (ht.sdr_iff.mpr hs)
    filter_upwards [(isClosed_hasPureSolution e).isOpen_compl.mem_nhds hnone] with c hc
    exact iff_of_false (fun hi => hc (pure_iff_family.mpr hi)) h

/-- Generic existence of a nonzero product solution is exactly the SDR
condition, without a sparsity or arity hypothesis. -/
theorem generic_pure_iff_sdr (e : I → Finset V) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        (HasPureSolution e (rows e c) ↔ SDR e) := by
  obtain ⟨f, ht⟩ := exists_transverse e
  obtain ⟨P, hP, h⟩ := HasPureFamily.polynomial_iff (SDR e) (nearby_pure_iff ht)
  exact ⟨P, hP, fun c hc => pure_iff_family.trans (h c hc)⟩

/-- A matching guarantees a product solution even for exceptional coefficients. -/
theorem SDR.hasPureSolution (h : SDR e) (c : I → Vec V) :
    HasPureSolution e (rows e c) := by
  obtain ⟨P, hP, hiff⟩ := generic_pure_iff_sdr e
  by_contra hn
  obtain ⟨x, hx, hxp⟩ := denseOpen_exists (eventually_nonzero_local hP)
    (isClosed_hasPureSolution e).isOpen_compl ⟨c, hn⟩
  exact hx ((hiff x hxp).mpr h)

/-- The generic general kernel is nonzero whenever there is a matching. -/
theorem SDR.gDim_pos (h : SDR e) : 0 < gDim e := by
  obtain ⟨c, hc⟩ := exists_gDim e
  exact (h.hasPureSolution c).dim_pos.trans_eq hc

theorem SDR.pDim_pos (h : SDR e) : 0 < pDim e :=
  h.gDim_pos.trans_le (gDim_le_pDim e)

end Quantum3SAT
