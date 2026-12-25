/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanLinearDefs
public import Quantum3SAT.Minors
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A witness to failure of product spanning

Independence of the thirteen tests at one point gives generic surjectivity of
the test map. A preimage of the coordinate vector of the additional test is
a solution outside the span of the product solutions.
-/

@[expose] public section

open Finset Module MvPolynomial

namespace Quantum3SAT.Flower

/-- A polynomial family of row vectors independent at one specialization
gives a surjective linear map on a principal open containing that point. -/
theorem surjective_polynomial {X σ ι τ : Type} [Fintype ι] [Fintype τ]
    (read : X → σ → ℂ) (A : X → ι → τ → ℂ)
    (hA : ∀ i j, ∃ p : MvPolynomial σ ℂ, ∀ x, eval (read x) p = A x i j)
    (y : X) (hy : LinearIndependent ℂ (A y)) :
    ∃ p : MvPolynomial σ ℂ, eval (read y) p ≠ 0 ∧
      ∀ x, eval (read x) p ≠ 0 → Function.Surjective (Matrix.of (A x)).mulVec := by
  let M := fun x => Matrix.of (A x)
  let H := fun x => (M x).mulVecLin
  have hH (ψ : τ → ℂ) (i : ι) :
      ∃ p : MvPolynomial σ ℂ, ∀ x, eval (read x) p = H x ψ i := by
    choose P hP using hA i
    refine ⟨∑ j, P j * C (ψ j), ?_⟩
    intro x
    simp only [map_sum, map_mul, eval_C, hP]
    rfl
  obtain ⟨p, hp, hker⟩ := exists_kernel_polynomial read H hH y
  refine ⟨p, hp, fun x hx => Matrix.mulVec_surjective_iff_rank_eq_card.mpr ?_⟩
  have hr (a : X) : (M a).rank + finrank ℂ (H a).ker = finrank ℂ (τ → ℂ) :=
    (H a).finrank_range_add_finrank_ker
  have hy' : (M y).rank = Fintype.card ι :=
    LinearIndependent.rank_matrix (M := M y) hy
  refine le_antisymm (M x).rank_le_card_height ?_
  rw [← hy']
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left (hker x hx) _).trans_eq
    ((hr y).trans (hr x).symm))

/-- The equations indexed by one assignment to each pair of exterior sites
include all the lifted equations, up to repetition. -/
private theorem ordinary_complete (c : Fin 3 → Vec Site) (i : Fin 3) (y : Word Site) :
    ∃ t : Test, lifted (edge i) (c i) y = ordinary c t := by
  let p : Word (Fin 3) := fun k => if k = i then 0 else y (.inr k)
  refine ⟨⟨i, ⟨p, by simp [p]⟩⟩, ?_⟩
  have he (v : Site) (hv : v ∉ edge i) : y v = padded p v := by
    cases v with
    | inl b =>
      have hall : ∀ a : Fin 2, (Sum.inl a : Site) ∈ edge i := by
        rw [Fin.forall_fin_two]
        simp [edge]
      exact (hv (hall b)).elim
    | inr k =>
      have hk : k ≠ i := by
        intro h
        apply hv
        simp [h, edge]
      simp [padded, p, hk]
  funext w
  change (if ∀ v ∉ edge i, w v = y v then c i w else 0) =
    (if ∀ v ∉ edge i, w v = padded p v then c i w else 0)
  congr 1
  exact propext ⟨fun h v hv => (h v hv).trans (he v hv),
    fun h v hv => (h v hv).trans (he v hv).symm⟩

/-- The extra test separates one solution from the span of all pure solutions. -/
theorem not_spanned_of_surjective (c : Fin 3 → Vec Site)
    (hvanish : ∀ z, pureState z ∈ solution edge c → ∑ w, extra c w * pureState z w = 0)
    (hsurj : Function.Surjective (Matrix.of (tests c)).mulVec) : ¬ Spanned edge c := by
  let v : Option Test → ℂ := fun t => Option.elim t 1 (fun _ => 0)
  obtain ⟨ψ, hψ⟩ := hsurj v
  have hsol : ψ ∈ solution edge c := by
    rw [mem_solution]
    intro i y
    obtain ⟨t, ht⟩ := ordinary_complete c i y
    rw [ht]
    exact congrFun hψ (some t)
  let L : Vec Site →ₗ[ℂ] ℂ := (LinearMap.proj none).comp (Matrix.of (tests c)).mulVecLin
  intro h
  have hsub : solution edge c ≤ L.ker := by
    rw [show solution edge c = _ from h]
    apply Submodule.span_le.mpr
    rintro _ ⟨hs, z, rfl⟩
    exact LinearMap.mem_ker.mpr (hvanish z hs)
  have hzero : L ψ = 0 := LinearMap.mem_ker.mp (hsub hsol)
  have hone : L ψ = 1 := congrFun hψ none
  exact one_ne_zero (hone.symm.trans hzero)

end Quantum3SAT.Flower
