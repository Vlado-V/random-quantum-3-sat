/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs

/-! # Local equations with varying site dimensions

A single multilinear equation suffices for each clause on product states.
The coordinates outside the support contribute only an exterior factor.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {V I : Type} [DecidableEq V] {q : V → ℕ}

/-- Evaluate a local coefficient array after padding the word by zeros. -/
noncomputable def localEval (hp : ∀ v, 0 < q v) (E : Finset V) (c : Vec q)
    (z : Factors q) : ℂ :=
  ∑ x : (∀ v : E, Fin (q v)), c (fun v => if h : v ∈ E then x ⟨v, h⟩ else ⟨0, hp v⟩) *
    ∏ v : E, z v (x v)

theorem localEval_prodRows (hp : ∀ v, 0 < q v) (e : I → Finset V) (f : I → Factors q)
    (i : I) (z : Factors q) :
    localEval hp (e i) (prodRows e f i) z = ∏ v ∈ e i, pair (f i v) (z v) := by
  let g : ∀ v : e i, Fin (q v) → ℂ := fun v b => f i v b * z v b
  calc
    _ = ∑ x : (∀ v : e i, Fin (q v)), ∏ v : e i, g v (x v) := by
      apply sum_congr rfl
      intro x _
      unfold prodRows g
      rw [← prod_coe_sort, prod_mul_distrib]
      simp
    _ = ∏ v : e i, ∑ b, g v b := (Fintype.prod_sum g).symm
    _ = _ := prod_coe_sort (e i) (fun v => pair (f i v) (z v))

variable [Fintype V]

theorem sum_lifted_rows_pure (hp : ∀ v, 0 < q v) (e : I → Finset V) (c : I → Vec q)
    (i : I) (z : Factors q) (y : Word q) :
    ∑ x, lifted (e i) (rows q e c i) y x * pureState z x =
    localEval hp (e i) (c i) z * ∏ v ∈ (e i)ᶜ, z v (y v) := by
  simp only [lifted, ite_mul, zero_mul, ← sum_filter, localEval, sum_mul]
  refine sum_nbij' (fun x (v : e i) => x v)
    (fun x v => if h : v ∈ e i then x ⟨v, h⟩ else y v)
    (fun x _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, fun v hv => dite_eq_right hv⟩
  · intro x hx
    funext v
    by_cases h : v ∈ e i
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans ((mem_filter.mp hx).2 v h).symm
  · intro x _
    funext v
    exact dite_eq_left v.2
  · intro x hx
    have hl : rows q e c i x =
        c i (fun v => if _ : v ∈ e i then x v else ⟨0, hp v⟩) := by
      unfold rows
      congr 1
    have he : ∏ v ∈ (e i)ᶜ, z v (x v) = ∏ v ∈ (e i)ᶜ, z v (y v) := by
      apply prod_congr rfl
      intro v hv
      rw [(mem_filter.mp hx).2 v (mem_compl.mp hv)]
    unfold pureState
    rw [hl, ← prod_mul_prod_compl (e i), he,
      prod_coe_sort (e i) (fun v => z v (x v)), mul_assoc]

end Quantum3SAT.LocalDim
