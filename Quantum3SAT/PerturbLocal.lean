/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransverseDefs

/-! # One scalar equation per local constraint on a product state

Write the equation using only the bits in the support. For a product constraint it
factors over that support. For arbitrary coefficients, every lifted row on a product
state equals the scalar equation times the product of the exterior coordinates.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {V : Type} [DecidableEq V]

/-- The local contraction of a clause with the corresponding factors of a product state. -/
noncomputable def localEval (E : Finset V) (c : Vec V) (z : V → LocalVec) : ℂ :=
  ∑ x : E → Bit, c (fun v => if h : v ∈ E then x ⟨v, h⟩ else 0) * ∏ v : E, z v (x v)

theorem localEval_prodRow (E : Finset V) (f z : V → LocalVec) :
    localEval E (prodRow E f) z = ∏ v ∈ E, pairing (f v) (z v) := by
  let g : E → Bit → ℂ := fun v b => f v b * z v b
  calc
    _ = ∑ x : E → Bit, ∏ v : E, g v (x v) := by
      apply sum_congr rfl
      intro x _
      unfold prodRow g
      rw [← prod_coe_sort, prod_mul_distrib]
      simp
    _ = ∏ v : E, ∑ b, g v b := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [← prod_coe_sort E]
      apply prod_congr rfl
      intro v _
      exact Fin.sum_univ_two (g v)

variable [Fintype V]

theorem sum_lifted_localize_pure (E : Finset V) (c : Vec V) (z : V → LocalVec) (y : Word V) :
    ∑ x, lifted E (localize E c) y x * pureState z x =
    localEval E c z * ∏ v ∈ Eᶜ, z v (y v) := by
  simp only [lifted, ite_mul, zero_mul, ← sum_filter, localEval, sum_mul]
  refine sum_nbij' (fun x (v : E) => x v)
    (fun x v => if h : v ∈ E then x ⟨v, h⟩ else y v)
    (fun x _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, fun v hv => dite_eq_right hv⟩
  · intro x hx
    funext v
    by_cases h : v ∈ E
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans ((mem_filter.mp hx).2 v h).symm
  · intro x _
    funext v
    exact dite_eq_left v.2
  · intro x hx
    have hl : localize E c x = c (fun v => if h : v ∈ E then x v else 0) := by
      unfold localize
      congr 1
    have he : ∏ v ∈ Eᶜ, z v (x v) = ∏ v ∈ Eᶜ, z v (y v) := by
      apply prod_congr rfl
      intro v hv
      rw [(mem_filter.mp hx).2 v (mem_compl.mp hv)]
    unfold pureState
    rw [hl, ← prod_mul_prod_compl E, he, prod_coe_sort E (fun v => z v (x v)), mul_assoc]

end Quantum3SAT
