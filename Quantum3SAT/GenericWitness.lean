/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial witnesses for independent product solutions

The unknowns are the local factors of each product vector and a common right inverse
of the matrix having these vectors as rows. This gives a system of equations, with
no inequations and no choice of a distinguished minor. The empty family is allowed.
-/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V}

/-- A collection of independent pure states in the solution space. -/
def HasPureFamily (J : Type) (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ z : J → V → LocalVec, (∀ j, pureState (z j) ∈ solution e c) ∧
    LinearIndependent ℂ (fun j => pureState (z j))

namespace HasPureFamily

variable [Fintype J]

/-- An upper bound matching the number of independent product solutions
forces both equality and product spanning. -/
theorem saturate (h : HasPureFamily J e c) (hd : dim e c ≤ Fintype.card J) :
    dim e c = Fintype.card J ∧ Spanned e c := by
  obtain ⟨z, hz, hi⟩ := h
  have hl : Submodule.span ℂ (Set.range fun j => pureState (z j)) ≤ solution e c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hz j
  have he := Submodule.eq_of_le_of_finrank_le hl (by
    rw [finrank_span_eq_card hi]
    exact hd)
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [dim, ← he, finrank_span_eq_card hi]
  · refine he.ge.trans (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨hz j, z j, rfl⟩
  · exact Submodule.span_le.mpr fun _ hψ => hψ.1

/-- Local factors and the dual coefficients certifying linear independence. -/
abbrev Witness (V J : Type) := (J × V × Bit) ⊕ (Word V × J)

/-- The constraint equations and the entries of the right inverse identity. -/
abbrev Tests (I V J : Type) := (J × I × Word V) ⊕ (J × J)

variable [DecidableEq J]
open MvPolynomial

/-- The equations for a pure family, polynomial in both the data and the witnesses. -/
noncomputable def system (e : I → Finset V) (J : Type) [DecidableEq J] :
    Tests I V J → MvPolynomial ((I × Word V) ⊕ Witness V J) ℂ
  | .inl (j, i, y) =>
    ∑ x : Word V,
      (if ∀ v ∉ e i, x v = y v then
        X (.inl (i, fun v => if v ∈ e i then x v else 0)) else 0) *
        ∏ v, X (.inr (.inl (j, v, x v)))
  | .inr (j, k) =>
    (∑ x : Word V, (∏ v, X (.inr (.inl (j, v, x v)))) * X (.inr (.inr (x, k)))) -
      if j = k then 1 else 0

private theorem right_inverse_iff (m : Matrix J (Word V) ℂ) :
    (∃ b : Matrix (Word V) J ℂ, m * b = 1) ↔ LinearIndependent ℂ m.row := by
  rw [← Matrix.mulVec_surjective_iff_exists_right_inverse,
    Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank]
  exact eq_comm

omit [Fintype J] in
private theorem eval_system (x : I × Word V → ℂ) (y : Witness V J → ℂ)
    (z : J → V → LocalVec) (b : Matrix (Word V) J ℂ)
    (hz : ∀ j v a, y (.inl (j, v, a)) = z j v a)
    (hb : ∀ w j, y (.inr (w, j)) = b w j) :
    (∀ t, eval (Sum.elim x y) (system e J t) = 0) ↔
      (∀ j, pureState (z j) ∈ solution e (rows e (Function.curry x))) ∧
      Matrix.of (fun j => pureState (z j)) * b = 1 := by
  rw [← Matrix.ext_iff]
  simp only [Sum.forall, Prod.forall, system, map_sum, map_mul, map_prod,
    map_sub, apply_ite (eval _), map_zero, map_one, eval_X, Sum.elim_inl, Sum.elim_inr,
    hz, hb, sub_eq_zero, mem_solution, lifted, rows, localize, Function.curry,
    pureState, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]

/-- Solvability is exactly the projection of the common zero set of `system`. -/
theorem exists_iff (x : I × Word V → ℂ) :
    (∃ y : Witness V J → ℂ, ∀ t, eval (Sum.elim x y) (system e J t) = 0) ↔
      HasPureFamily J e (rows e (Function.curry x)) := by
  constructor
  · rintro ⟨y, hy⟩
    let z : J → V → LocalVec := fun j v a => y (.inl (j, v, a))
    let b := Matrix.of (fun w j => y (.inr (w, j)))
    obtain ⟨hm, hi⟩ := (eval_system x y z b (by intros; rfl) (by intros; rfl)).mp hy
    exact ⟨z, hm, (right_inverse_iff (Matrix.of fun j => pureState (z j))).mp ⟨b, hi⟩⟩
  · rintro ⟨z, hm, hi⟩
    obtain ⟨b, hb⟩ := (right_inverse_iff (Matrix.of fun j => pureState (z j))).mpr hi
    let y : Witness V J → ℂ := Sum.elim (fun p => z p.1 p.2.1 p.2.2)
      (fun p => b p.1 p.2)
    exact ⟨y, (eval_system x y z b (by intros; rfl) (by intros; rfl)).mpr ⟨hm, hb⟩⟩

end HasPureFamily
end Quantum3SAT
