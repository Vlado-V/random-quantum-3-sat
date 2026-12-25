/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial witnesses for products with varying local dimensions

A dependent sum indexes the coordinates of the one-site factors. The auxiliary
variables give a right inverse of the matrix of product states, so a single
polynomial system covers independent families of any size, including zero.
-/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

variable {I V J : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {c : I → Vec q}

/-- A collection of independent pure states in the solution space. -/
def HasPureFamily (J : Type) (e : I → Finset V) (c : I → Vec q) : Prop :=
  ∃ z : J → Factors q, (∀ j, pureState (z j) ∈ solution e c) ∧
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
abbrev Witness (q : V → ℕ) (J : Type) := (J × (Σ v, Fin (q v))) ⊕ (Word q × J)

/-- The constraint equations and the entries of the right inverse identity. -/
abbrev Tests (I : Type) (q : V → ℕ) (J : Type) := (J × I × Word q) ⊕ (J × J)

variable [DecidableEq J]
open MvPolynomial

/-- The equations for a pure family, polynomial in both the data and the witnesses. -/
noncomputable def system (q : V → ℕ) (e : I → Finset V) (J : Type) [DecidableEq J] :
    Tests I q J → MvPolynomial ((I × Word q) ⊕ Witness q J) ℂ
  | .inl (j, i, y) =>
    ∑ x : Word q,
      (if ∀ v ∉ e i, x v = y v then
        X (.inl (i, fun v => if v ∈ e i then x v else ⟨0, Nat.zero_lt_of_lt (x v).isLt⟩)) else 0) *
        ∏ v, X (.inr (.inl (j, ⟨v, x v⟩)))
  | .inr (j, k) =>
    (∑ x : Word q, (∏ v, X (.inr (.inl (j, ⟨v, x v⟩)))) * X (.inr (.inr (x, k)))) -
      if j = k then 1 else 0

private theorem right_inverse_iff (m : Matrix J (Word q) ℂ) :
    (∃ b : Matrix (Word q) J ℂ, m * b = 1) ↔ LinearIndependent ℂ m.row := by
  rw [← Matrix.mulVec_surjective_iff_exists_right_inverse,
    Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank]
  exact eq_comm

omit [Fintype J] in
private theorem eval_system (x : I × Word q → ℂ) (y : Witness q J → ℂ)
    (z : J → Factors q) (b : Matrix (Word q) J ℂ)
    (hz : ∀ j v a, y (.inl (j, ⟨v, a⟩)) = z j v a)
    (hb : ∀ w j, y (.inr (w, j)) = b w j) :
    (∀ t, eval (Sum.elim x y) (system q e J t) = 0) ↔
      (∀ j, pureState (z j) ∈ solution e (rows q e (Function.curry x))) ∧
      Matrix.of (fun j => pureState (z j)) * b = 1 := by
  rw [← Matrix.ext_iff]
  simp only [Sum.forall, Prod.forall, system, map_sum, map_mul, map_prod,
    map_sub, apply_ite (eval _), map_zero, map_one, eval_X, Sum.elim_inl, Sum.elim_inr,
    hz, hb, sub_eq_zero, mem_solution, lifted, rows, Function.curry,
    pureState, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]

/-- Solvability is exactly the projection of the common zero set of `system`. -/
theorem exists_iff (x : I × Word q → ℂ) :
    (∃ y : Witness q J → ℂ, ∀ t, eval (Sum.elim x y) (system q e J t) = 0) ↔
      HasPureFamily J e (rows q e (Function.curry x)) := by
  constructor
  · rintro ⟨y, hy⟩
    let z : J → Factors q := fun j v a => y (.inl (j, ⟨v, a⟩))
    let b := Matrix.of (fun w j => y (.inr (w, j)))
    obtain ⟨hm, hi⟩ := (eval_system x y z b (by intros; rfl) (by intros; rfl)).mp hy
    exact ⟨z, hm, (right_inverse_iff (Matrix.of fun j => pureState (z j))).mp ⟨b, hi⟩⟩
  · rintro ⟨z, hm, hi⟩
    obtain ⟨b, hb⟩ := (right_inverse_iff (Matrix.of fun j => pureState (z j))).mpr hi
    let y : Witness q J → ℂ := Sum.elim (fun p => z p.1 p.2.1 p.2.2)
      (fun p => b p.1 p.2)
    exact ⟨y, (eval_system x y z b (by intros; rfl) (by intros; rfl)).mpr ⟨hm, hb⟩⟩

end HasPureFamily
end Quantum3SAT.LocalDim
