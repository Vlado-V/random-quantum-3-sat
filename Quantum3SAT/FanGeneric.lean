/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanGenericCore
public import Quantum3SAT.FanDet
public import Quantum3SAT.FanWitness

/-!
# Generic nonspanning on a common pair of sites

The same product specialization of the clauses gives independent tests in
both parameter spaces. In each model it suffices to lift every test entry
to the respective polynomial ring.
-/

@[expose] public section

open Finset MvPolynomial

namespace Quantum3SAT.Flower

private theorem tests_polynomial {X σ : Type} (read : X → σ → ℂ)
    (c : X → Fin 3 → Vec Site)
    (hc : ∀ i w, ∃ p : MvPolynomial σ ℂ, ∀ x, eval (read x) p = c x i w)
    (t : Option Test) (w : Word Site) :
    ∃ p : MvPolynomial σ ℂ, ∀ x, eval (read x) p = tests (c x) t w := by
  choose P hP using hc
  cases t with
  | none =>
    refine ⟨extra P w, ?_⟩
    intro x
    rw [extra_map]
    simp only [hP]
    rfl
  | some t =>
    refine ⟨if ∀ v ∉ edge t.1, w v = padded t.2.val v then P t.1 w else 0, ?_⟩
    intro x
    change eval (read x) _ = ordinary (c x) t w
    simp only [ordinary, lifted, apply_ite (eval (read x)), hP, map_zero]

private theorem family_failure {X σ : Type} (read : X → σ → ℂ)
    (c : X → Fin 3 → Vec Site)
    (hc : ∀ i w, ∃ p : MvPolynomial σ ℂ, ∀ x, eval (read x) p = c x i w)
    (hlocal : ∀ x, rows edge (c x) = c x)
    (y : X) (hy : LinearIndependent ℂ (tests (c y))) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ x, eval (read x) p ≠ 0 → ¬ Spanned edge (c x) := by
  obtain ⟨p, hp, h⟩ := surjective_polynomial read (fun x => tests (c x))
    (tests_polynomial read c hc) y hy
  refine ⟨p, fun he => hp (by rw [he, map_zero]), fun x hx => ?_⟩
  exact not_spanned_of_surjective _ (fun z hz => extra_vanish _ z hz (hlocal x)) (h x hx)

/-- Three general clauses on a common pair generically have a solution
outside the span of all product solutions. -/
theorem generic_failure :
    ∃ P : MvPolynomial (Fin 3 × Word Site) ℂ, P ≠ 0 ∧
      ∀ c : Fin 3 → Vec Site, eval (Function.uncurry c) P ≠ 0 →
        ¬ Spanned edge (rows edge c) := by
  obtain ⟨f, hf⟩ := specialization
  refine family_failure Function.uncurry (rows edge) ?_ ?_ (prodRows edge f) ?_
  · exact fun i w => ⟨X (i, fun v => if v ∈ edge i then w v else 0), fun _ => eval_X _⟩
  · intro c
    funext i w
    apply congrArg (c i)
    funext v
    by_cases hv : v ∈ edge i <;> simp [hv]
  · rwa [rows_prodRows]

/-- Three product clauses on a common pair also generically have a solution
outside the span of all product solutions. -/
theorem product_failure :
    ∃ P : MvPolynomial (Fin 3 × Site × Bit) ℂ, P ≠ 0 ∧
      ∀ f : Fin 3 → Site → LocalVec, eval (factorVars f) P ≠ 0 →
        ¬ Spanned edge (prodRows edge f) := by
  obtain ⟨f, hf⟩ := specialization
  refine family_failure factorVars (prodRows edge) ?_ (rows_prodRows edge) f hf
  intro i w
  refine ⟨∏ v ∈ edge i, X (i, v, w v), ?_⟩
  intro g
  rw [map_prod]
  exact prod_congr rfl fun _ _ => eval_X _

end Quantum3SAT.Flower
