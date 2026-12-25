/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherAggregateBoundary

/-! # Recovering the original vector from transversal faces

If the chain for each collection of clauses has the previous chains as
its signed boundary, projection onto the clauses identifies every diagonal
coefficient with the augmentation at the empty face.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
noncomputable section

variable {J I A : Type} [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  [AddCommGroup A] [Module ℂ A]


namespace Aggregate

omit [Fintype I] [Module ℂ A] in
theorem empty (p : J → I) (c : Finset J → A) :
    aggregate p c ∅ = c ∅ := by
  rw [aggregate, sum_eq_single ∅]
  · intro T hT hn
    exact (hn (card_eq_zero.mp (mem_filter.mp hT).2.2)).elim
  · simp

omit [Fintype I] [Module ℂ A] [LinearOrder J] in
theorem vanish {p : J → I} {c : Finset I → Finset J → A}
    (hs : ∀ F T, c F T ≠ 0 → T.image p ⊆ F)
    {F G : Finset I} (h : ¬ G ⊆ F) : aggregate p (c F) G = 0 := by
  refine sum_eq_zero fun T hT => ?_
  by_contra hn
  apply h
  rw [← (mem_filter.mp hT).2.1]
  exact hs F T hn

omit [Fintype I] [LinearOrder J] in
theorem faces_eq (p : J → I) (c : Finset I → Finset J → A) (F G : Finset I) :
    aggregate p (faces c F) G = ∑ i ∈ F, signAt F i • aggregate p (c (F.erase i)) G := by
  simp only [aggregate, faces, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  rw [sum_comm]

theorem diagonal {p : J → I} (hp : Monotone p) {c : Finset I → Finset J → A}
    (hs : ∀ F T, c F T ≠ 0 → T.image p ⊆ F)
    (hb : ∀ F, bd (c F) = faces c F) {F : Finset I} {i : I} (hi : i ∈ F) :
    aggregate p (c F) F = aggregate p (c (F.erase i)) (F.erase i) := by
  have he := congrFun (aggregate_bd hp (c F)) (F.erase i)
  rw [hb, faces_eq, bd] at he
  rw [sum_eq_single_of_mem i hi, sum_eq_single_of_mem i (mem_compl.mpr
    (notMem_erase i F))] at he
  · rw [signAt_erase_self, insert_erase hi] at he
    have hs' := congrArg (fun x : A => signAt F i • x) he.symm
    simpa only [signAt_smul_smul] using hs'
  · intro j hj hji
    have hj' : j ∉ F := fun h => mem_compl.mp hj (mem_erase.mpr ⟨hji,h⟩)
    rw [vanish hs (show ¬ insert j (F.erase i) ⊆ F from fun h => hj' (h (mem_insert_self _ _))),
      smul_zero]
  · intro j hj hji
    have hbad : ¬ F.erase i ⊆ F.erase j :=
      fun h => notMem_erase j F (h (mem_erase.mpr ⟨hji,hj⟩))
    rw [vanish hs hbad, smul_zero]

end Aggregate

/-- The sum over faces touching each clause exactly once recovers the
coefficient of the empty face. -/
theorem aggregate_recover {p : J → I} (hp : Monotone p)
    {c : Finset I → Finset J → A}
    (hs : ∀ F T, c F T ≠ 0 → T.image p ⊆ F)
    (hb : ∀ F, bd (c F) = faces c F) (F : Finset I) :
    (∑ T ∈ univ.filter (fun T : Finset J => T.image p = F ∧ T.card = F.card), c F T) = c ∅ ∅ := by
  change aggregate p (c F) F = c ∅ ∅
  induction F using Finset.induction_on with
  | empty => exact Aggregate.empty p (c ∅)
  | @insert i F hi ih =>
    rw [Aggregate.diagonal hp hs hb (mem_insert_self i F), erase_insert hi]
    exact ih

end
end Quantum3SAT.LocalDim
