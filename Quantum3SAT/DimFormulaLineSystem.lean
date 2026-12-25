/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineData

/-!
# A polynomial test for the number of product lines

A nonvanishing minor can be expressed by setting a linear combination of
the minors equal to one. This adds only witness variables. Projection then
transfers both lower and upper bounds from a nonempty Euclidean open set.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

namespace HasProductLines
open MvPolynomial

private abbrev Witness (V J : Type) :=
  (J × V × Bit) ⊕ (J × J × Word V × Word V)

private abbrev Tests (I V J : Type) := (J × I × Word V) ⊕ (J × J)

private noncomputable def productPoly (I : Type) (j : J) (x : Word V) :
    MvPolynomial ((I × Word V) ⊕ Witness V J) ℂ :=
  ∏ v, X (.inr (.inl (j, v, x v)))

private noncomputable def testPoly (I : Type) (j k : J) (p : Word V × Word V) :
    MvPolynomial ((I × Word V) ⊕ Witness V J) ℂ :=
  if j = k then productPoly I j p.1 else
    productPoly I j p.1 * productPoly I k p.2 - productPoly I j p.2 * productPoly I k p.1

private noncomputable def system (e : I → Finset V) (J : Type) :
    Tests I V J → MvPolynomial ((I × Word V) ⊕ Witness V J) ℂ
  | .inl (j, i, y) =>
    ∑ x : Word V,
      (if ∀ v ∉ e i, x v = y v then
        X (.inl (i, fun v => if v ∈ e i then x v else 0)) else 0) * productPoly I j x
  | .inr (j, k) =>
    (∑ p : Word V × Word V, testPoly I j k p * X (.inr (.inr (j, k, p)))) - 1

private theorem eval_system (x : I × Word V → ℂ) (y : Witness V J → ℂ)
    (z : J → V → LocalVec) (b : J → J → Word V × Word V → ℂ)
    (hz : ∀ j v a, y (.inl (j, v, a)) = z j v a)
    (hb : ∀ j k p, y (.inr (j, k, p)) = b j k p) :
    (∀ t, eval (Sum.elim x y) (system e J t) = 0) ↔
      (∀ j, pureState (z j) ∈ solution e (rows e (Function.curry x))) ∧
      ∀ j k, (∑ p, DistinctProducts.minor z j k p * b j k p) = 1 := by
  simp only [Sum.forall, Prod.forall, system, testPoly, productPoly, map_sum, map_mul,
    map_prod, map_sub, apply_ite (eval _), map_zero, map_one, eval_X, Sum.elim_inl,
    Sum.elim_inr, hz, hb, sub_eq_zero, mem_solution, lifted, rows, localize, Function.curry,
    DistinctProducts.minor, pureState]

private theorem solvable_iff (e : I → Finset V) (J : Type) (x : I × Word V → ℂ) :
    (∃ y : Witness V J → ℂ, ∀ t, eval (Sum.elim x y) (system e J t) = 0) ↔
      HasProductLines J e (rows e (Function.curry x)) := by
  constructor
  · rintro ⟨y, hy⟩
    let z : J → V → LocalVec := fun j v a => y (.inl (j, v, a))
    let b : J → J → Word V × Word V → ℂ := fun j k p => y (.inr (j, k, p))
    obtain ⟨hm, htest⟩ := (eval_system x y z b (by intros; rfl) (by intros; rfl)).mp hy
    refine ⟨z, DistinctProducts.minor_iff.mpr ⟨hm, ?_⟩⟩
    intro j k
    by_contra! h
    simpa [h] using htest j k
  · rintro ⟨z, hz⟩
    obtain ⟨hm, htest⟩ := DistinctProducts.minor_iff.mp hz
    choose p hp using htest
    let b : J → J → Word V × Word V → ℂ := fun j k q =>
      if q = p j k then (DistinctProducts.minor z j k q)⁻¹ else 0
    let y : Witness V J → ℂ := Sum.elim (fun t => z t.1 t.2.1 t.2.2)
      (fun t => b t.1 t.2.1 t.2.2)
    refine ⟨y, (eval_system x y z b (by intros; rfl) (by intros; rfl)).mpr ⟨hm, ?_⟩⟩
    intro j k
    rw [sum_eq_single_of_mem (p j k) (mem_univ _)]
    · simp [b, hp]
    · intro q _ hq
      simp [b, hq]

variable [Fintype I] [Fintype J]

/-- Transfer a bound on the number of product lines, in either direction. -/
theorem polynomial_iff (p : Prop)
    (h : ∀ᶠ d in 𝓝 c, HasProductLines J e (rows e d) ↔ p) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ d : I → Vec V, eval (Function.uncurry d) P ≠ 0 →
        (HasProductLines J e (rows e d) ↔ p) := by
  have hc : Continuous (Function.curry : (I × Word V → ℂ) → I → Vec V) :=
    continuous_pi fun i => continuous_pi fun x => continuous_apply (i, x)
  have hx : ∀ᶠ x in 𝓝 (Function.uncurry c),
      HasProductLines J e (rows e (Function.curry x)) ↔ p :=
    (hc.continuousAt (x := Function.uncurry c)).eventually
      (p := fun d => HasProductLines J e (rows e d) ↔ p) h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hx
  obtain ⟨P, hP, hp⟩ := generic_projection_iff (system e J) p
    ⟨U, ho, ⟨_, hu⟩, fun x hxu => (solvable_iff e J x).trans (hU hxu)⟩
  exact ⟨P, hP, fun d hv => (solvable_iff e J (Function.uncurry d)).symm.trans (hp _ hv)⟩

end HasProductLines
end Quantum3SAT
