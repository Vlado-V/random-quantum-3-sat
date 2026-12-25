/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCore
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Independent solutions in polynomial subfamilies

A principal open for general rows can miss the entire product locus.
Instead compose the witness equations with the parameterization before
projecting. A neighborhood of a product specialization then gives a
nonempty principal open in the product parameter space.
-/
@[expose] public section
open Finset Filter Topology MvPolynomial
open scoped Classical BigOperators
namespace Quantum3SAT
namespace HasPureFamily

variable {I V J σ : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]
  {e : I → Finset V}

/-- Pull back the witness equations along a polynomial parameterization of the rows. -/
theorem polynomial_image [Fintype σ] (C : I → Word V → MvPolynomial σ ℂ) (x₀ : σ → ℂ)
    (h : ∀ᶠ c in 𝓝 (fun i w => eval x₀ (C i w)), HasPureFamily J e (rows e c)) :
    ∃ P : MvPolynomial σ ℂ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 →
      HasPureFamily J e (rows e (fun i w => eval x (C i w))) := by
  let c := fun (x : σ → ℂ) i w => eval x (C i w)
  let A : ((I × Word V) ⊕ Witness V J) → MvPolynomial (σ ⊕ Witness V J) ℂ :=
    Sum.elim (fun p => rename Sum.inl (C p.1 p.2)) (fun p => X (Sum.inr p))
  let F := fun t => bind₁ A (system e J t)
  have hs (x : σ → ℂ) (y : Witness V J → ℂ) (t : Tests I V J) :
      eval (Sum.elim x y) (F t) =
        eval (Sum.elim (Function.uncurry (c x)) y) (system e J t) := by
    have he : (fun u => eval (Sum.elim x y) (A u)) =
        Sum.elim (Function.uncurry (c x)) y := by
      funext u
      cases u with
      | inl p => exact eval_rename Sum.inl _ _
      | inr p => exact eval_X _
    exact (aeval_bind₁ (Sum.elim x y) A (system e J t)).trans
      (congrArg (fun z => eval z (system e J t)) he)
  have hi (x : σ → ℂ) :
      (∃ y, ∀ t, eval (Sum.elim x y) (F t) = 0) ↔ HasPureFamily J e (rows e (c x)) := by
    simp only [hs]
    exact exists_iff (Function.uncurry (c x))
  have hc : Continuous c :=
    continuous_pi fun i => continuous_pi fun w => (C i w).continuous_eval
  have hx := (hc.continuousAt (x := x₀)).eventually
    (p := fun z => HasPureFamily J e (rows e z)) h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hx
  obtain ⟨P, hP, hp⟩ := generic_projection F
    ⟨U, ho, ⟨_, hu⟩, fun x hxu => (hi x).mpr (hU hxu)⟩
  exact ⟨P, hP, fun x hpx => (hi x).mp (hp _ hpx)⟩

theorem product_polynomial {f : I → V → LocalVec}
    (h : ∀ᶠ c in 𝓝 (prodRows e f), HasPureFamily J e (rows e c)) :
    ∃ P : MvPolynomial (I × V × Bit) ℂ, P ≠ 0 ∧
      ∀ g : I → V → LocalVec, eval (factorVars g) P ≠ 0 →
        HasPureFamily J e (prodRows e g) := by
  let C : I → Word V → MvPolynomial (I × V × Bit) ℂ :=
    fun i w => ∏ v ∈ e i, X (i, v, w v)
  have he (g : I → V → LocalVec) :
      (fun i w => eval (factorVars g) (C i w)) = prodRows e g := by
    funext i w
    simp only [C, map_prod, eval_X]
    rfl
  obtain ⟨P, hP, hp⟩ := polynomial_image (e := e) (J := J) C (factorVars f) (by rwa [he])
  refine ⟨P, hP, fun g hg => ?_⟩
  simpa only [he g, rows_prodRows] using hp (factorVars g) hg

end HasPureFamily
end Quantum3SAT
