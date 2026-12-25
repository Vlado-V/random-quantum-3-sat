/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PerturbLocal
public import Quantum3SAT.PerturbImplicit

/-! # Local continuation of a clean product solution

Use one affine coordinate on each selected qubit and keep all other sites fixed.
At the product clauses the corresponding scalar equations are coordinate functions
times nonvanishing factors, so the implicit function theorem applies.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

private theorem pairing_eq_one {u : LocalVec} (hu : u ≠ 0) :
    ∃ d : LocalVec, pairing u d = 1 := by
  by_cases h : u 0 = 0
  · have h' : u 1 ≠ 0 := by
      intro h'
      apply hu
      funext b
      exact Fin.cases h (fun i => (Subsingleton.elim i 0) ▸ h') b
    exact ⟨fun _ => (u 1)⁻¹, by simp [pairing, h, h']⟩
  · exact ⟨fun b => if b = 0 then (u 0)⁻¹ else 0, by simp [pairing, h]⟩

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {e : I → Finset V} {f : I → V → LocalVec} {z : V → LocalVec}

private theorem exists_chart {a : I → V} (ha : Function.Injective a)
    (hf : ∀ i, f i (a i) ≠ 0) (hz : ∀ i, pairing (f i (a i)) (z (a i)) = 0) :
    ∃ W : (I → ℂ) → V → LocalVec, ContDiff ℂ 1 W ∧ W 0 = z ∧
      ∀ t i, pairing (f i (a i)) (W t (a i)) = t i := by
  classical
  choose d hd using fun i => pairing_eq_one (hf i)
  let W : (I → ℂ) → V → LocalVec :=
    fun t v b => z v b + ∑ i, t i * (if a i = v then d i b else 0)
  refine ⟨W, ?_, ?_, ?_⟩
  · unfold W
    fun_prop
  · funext v b
    simp [W]
  · intro t i
    have hW (b : Bit) : W t (a i) b = z (a i) b + t i * d i b := by
      simp [W, ha.eq_iff]
    calc
      _ = pairing (f i (a i)) (z (a i)) + t i * pairing (f i (a i)) (d i) := by
        simp only [pairing, hW, mul_add]
        rw [add_add_add_comm, mul_left_comm (f i (a i) 0) (t i),
          mul_left_comm (f i (a i) 1) (t i)]
      _ = _ := by rw [hz, hd, mul_one, zero_add]

/-- A clean product solution continues continuously at the product instance to
solutions of nearby clauses with arbitrary coefficients on the same supports. -/
theorem exists_solution_branch (ht : Transverse e f) (hz : Clean e f z) :
    ∃ Z : (I → Vec V) → V → LocalVec, ContinuousAt Z (prodRows e f) ∧
    Z (prodRows e f) = z ∧ ∀ᶠ c in 𝓝 (prodRows e f), pureState (Z c) ∈ solution e (rows e c) := by
  obtain ⟨_, a, ha, he, hpair⟩ := hz
  obtain ⟨W, hW, hW₀, hcoord⟩ := exists_chart ha
    (fun i => ht.1 i (a i) (he i)) (fun i => (hpair i (a i) (he i)).2 rfl)
  let F : (I → Vec V) × (I → ℂ) → I → ℂ :=
    fun p i => localEval (e i) (p.1 i) (W p.2)
  let H : (I → ℂ) → I → ℂ :=
    fun t i => ∏ v ∈ (e i).erase (a i), pairing (f i v) (W t v)
  have hF : ContDiff ℂ 1 F := by
    unfold F localEval
    fun_prop
  have hH : ContDiff ℂ 1 H := by
    unfold H pairing
    fun_prop
  have hne (i : I) : H 0 i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    rw [hW₀]
    exact mt (hpair i v hv).mp hne
  have hcentral (t : I → ℂ) (i : I) : F (prodRows e f, t) i = t i * H t i := by
    unfold F prodRows H
    rw [localEval_prodRow, ← mul_prod_erase _ _ (he i), hcoord t i]
  obtain ⟨T, hc, ht₀, hsol⟩ := implicit_of_factored hF hH hne hcentral
  refine ⟨W ∘ T, hW.continuous.continuousAt.comp hc, by rw [Function.comp_apply, ht₀, hW₀], ?_⟩
  filter_upwards [hsol] with c h
  refine mem_solution.mpr fun i y => ?_
  have hi : localEval (e i) (c i) ((W ∘ T) c) = 0 := congrFun h i
  rw [rows, sum_lifted_localize_pure, hi, zero_mul]

end Quantum3SAT
