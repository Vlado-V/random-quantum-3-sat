/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherGenericBasic
public import Quantum3SAT.HigherChevalley
public import Quantum3SAT.HigherMinors
public import Quantum3SAT.HigherPerturb
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Capacitated matchings and pure solutions in arbitrary local dimensions

A product solution at a clean specialization persists locally. When no
matching exists, compactness of the normalized factors makes nonexistence
persist locally as well. Polynomial projection transfers this criterion
to generic clauses. The positive direction extends to every coefficient
array by the same compactness argument.
-/
@[expose] public section
open Finset Filter Topology MvPolynomial
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
variable {I V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {c : I → Vec q}

private theorem pure_iff_family : HasPureSolution e c ↔ HasPureFamily Unit e c := by
  constructor
  · rintro ⟨z, hn, hm⟩
    exact ⟨fun _ => z, fun _ => hm, linearIndependent_unique_iff.mpr hn⟩
  · rintro ⟨z, hm, hn⟩
    exact ⟨z (), linearIndependent_unique_iff.mp hn, hm ()⟩

private abbrev UnitFactors (q : V → ℕ) := ∀ v : V, Metric.sphere (0 : Fin (q v) → ℂ) 1

private theorem pure_iff_normalized :
    HasPureSolution e c ↔
      ∃ z : UnitFactors q, pureState (fun v => (z v).val) ∈ solution e c := by
  constructor
  · rintro ⟨z, hn, hm⟩
    let t := fun v => (‖z v‖ : ℂ)⁻¹
    have ht (v : V) : t v • z v ∈ Metric.sphere (0 : Fin (q v) → ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (pureState_ne_zero_iff.mp hn v)
    refine ⟨fun v => ⟨_, ht v⟩, ?_⟩
    have he : pureState (fun v => t v • z v) = (∏ v, t v) • pureState z := by
      funext x
      simp only [pureState, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    exact he.symm ▸ Submodule.smul_mem _ _ hm
  · rintro ⟨z, hz⟩
    refine ⟨_, pureState_ne_zero_iff.mpr ?_, hz⟩
    intro v h
    have hs := (z v).property
    rw [Metric.mem_sphere, h, dist_self] at hs
    exact zero_ne_one hs

/-- Existence is closed because the unit factors are compact. -/
theorem isClosed_hasPureSolution (q : V → ℕ) (e : I → Finset V) :
    IsClosed {c | HasPureSolution e (rows q e c)} := by
  let A := {p : (I → Vec q) × UnitFactors q |
    pureState (fun v => (p.2 v).val) ∈ solution e (rows q e p.1)}
  have ha : IsClosed A := by
    simp only [A, mem_solution, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ ?_
    · unfold lifted rows
      split <;> fun_prop
    · refine continuous_finsetProd _ fun v _ => ?_
      exact (continuous_apply (x v)).comp
        (continuous_subtype_val.comp ((continuous_apply v).comp continuous_snd))
  have h : {c | HasPureSolution e (rows q e c)} = Prod.fst '' A := by
    ext c
    rw [Set.mem_ofPred, pure_iff_normalized]
    exact ⟨fun ⟨z, hz⟩ => ⟨(c, z), hz, rfl⟩, fun ⟨p, hp, he⟩ => he ▸ ⟨p.2, hp⟩⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ha

variable [Fintype I]

private theorem nearby_pure_iff {f : I → Factors q} (hf : GeneralPosition e f) :
    ∀ᶠ c in 𝓝 (prodRows e f), HasPureFamily Unit e (rows q e c) ↔ CapSDR q e := by
  by_cases h : CapSDR q e
  · obtain ⟨a, z, hz⟩ := h.exists_clean hf
    have hi : LinearIndependent ℂ (fun _ : Unit => pureState z) :=
      linearIndependent_unique_iff.mpr (pureState_ne_zero_iff.mpr hz.1)
    have hs := HasPureFamily.nearby (z := fun _ : Unit => z) hi
      (fun _ => exists_solution_branch hf (hz.assignment hf) hz)
    exact hs.mono fun _ hc => iff_of_true hc h
  · have hnone : prodRows e f ∈ {c | HasPureSolution e (rows q e c)}ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_ofPred, rows_prodRows]
      exact fun hs => h ((capSDR_iff_pure hf).mpr hs)
    filter_upwards [(isClosed_hasPureSolution q e).isOpen_compl.mem_nhds hnone] with c hc
    exact iff_of_false (fun hi => hc (pure_iff_family.mpr hi)) h

/-- Generic product solvability is equivalent to a capacitated matching for
all support families, without a sparsity or arity hypothesis. -/
theorem generic_pure_iff_capSDR (q : V → ℕ) (e : I → Finset V) :
    ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec q, eval (Function.uncurry c) P ≠ 0 →
        (HasPureSolution e (rows q e c) ↔ CapSDR q e) := by
  obtain ⟨f, hf⟩ := exists_generalPosition q e
  obtain ⟨P, hP, h⟩ := HasPureFamily.polynomial_iff (CapSDR q e) (nearby_pure_iff hf)
  exact ⟨P, hP, fun c hc => pure_iff_family.trans (h c hc)⟩

/-- A capacitated matching suffices even for exceptional clause coefficients. -/
theorem CapSDR.hasPureSolution (h : CapSDR q e) (c : I → Vec q) :
    HasPureSolution e (rows q e c) := by
  obtain ⟨P, hP, hiff⟩ := generic_pure_iff_capSDR q e
  by_contra hn
  obtain ⟨x, hx, hxp⟩ := denseOpen_exists (eventually_nonzero_local hP)
    (isClosed_hasPureSolution q e).isOpen_compl ⟨c, hn⟩
  exact hx ((hiff x hxp).mpr h)

theorem CapSDR.gDim_pos (h : CapSDR q e) : 0 < gDim q e := by
  obtain ⟨c, hc⟩ := exists_gDim q e
  exact (h.hasPureSolution c).dim_pos.trans_eq hc

theorem CapSDR.pDim_pos (h : CapSDR q e) : 0 < pDim q e :=
  h.gDim_pos.trans_le (gDim_le_pDim q e)

end Quantum3SAT.LocalDim
