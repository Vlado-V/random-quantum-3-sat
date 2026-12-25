/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeSum

/-!
# Exact dimension recursion on rooted incidence trees

A rooted forest can be assembled from single sites by disjoint unions and by
joining a parent site to the roots of a disjoint child forest through a new
clause. The constructors of `ForestMessage` track the sets of clauses, sites
and roots as well as the two messages. A child forest is nonempty, so every
clause has at least two sites.

The message update is integral. Its equivalent simultaneous form with a
product and a sum of ratios is given in the next module.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

/-- The root weight is two in the first entry and one in the second. -/
@[ext] structure TreeMessage where
  D : ℤ
  C : ℤ

namespace TreeMessage

def leaf : TreeMessage := ⟨2, 1⟩

/-- Multiply the messages of independent rooted trees. -/
def join (a b : TreeMessage) : TreeMessage := ⟨a.D * b.D, a.C * b.C⟩

/-- Attach the child forest carrying `b` at a root already carrying `a`. -/
def attach (a b : TreeMessage) : TreeMessage :=
  ⟨a.D * (b.D - b.C) + (a.D - a.C) * b.C,
   a.C * (b.D - b.C) + (a.D - a.C) * b.C⟩

def Positive (a : TreeMessage) : Prop := 0 < a.C ∧ a.C < a.D

theorem Positive.join {a b : TreeMessage} (ha : a.Positive) (hb : b.Positive) :
    (a.join b).Positive :=
  ⟨mul_pos ha.1 hb.1, mul_lt_mul_of_pos_left hb.2 ha.1 |>.trans
    (mul_lt_mul_of_pos_right ha.2 (hb.1.trans hb.2))⟩

theorem attach_gap (a b : TreeMessage) :
    (a.attach b).D - (a.attach b).C = (a.D - a.C) * (b.D - b.C) := by
  unfold attach
  dsimp
  ring

theorem Positive.attach {a b : TreeMessage} (ha : a.Positive) (hb : b.Positive) :
    (a.attach b).Positive := by
  constructor
  · exact add_pos (mul_pos ha.1 (sub_pos.mpr hb.2)) (mul_pos (sub_pos.mpr ha.2) hb.1)
  · rw [← sub_pos, attach_gap]
    exact mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)

end TreeMessage

/-- A construction of a nonempty rooted incidence forest. The indices after
`e` are the clauses, the sites, the roots and the message respectively. -/
inductive ForestMessage (e : I → Finset V) :
    Finset I → Finset V → Finset V → TreeMessage → Prop
  | leaf (r : V) : ForestMessage e ∅ {r} {r} TreeMessage.leaf
  | join {A B T U R Q a b} (left : ForestMessage e A T R a)
      (right : ForestMessage e B U Q b) (hd : Disjoint A B) (ht : Disjoint T U) :
      ForestMessage e (A ∪ B) (T ∪ U) (R ∪ Q) (a.join b)
  | attach {A B T U Q r i a b} (parent : ForestMessage e A T {r} a)
      (children : ForestMessage e B U Q b) (hd : Disjoint A B) (ht : Disjoint T U)
      (hi : i ∉ A ∪ B) (he : e i = insert r Q) :
      ForestMessage e (insert i (A ∪ B)) (T ∪ U) {r} (a.attach b)

namespace ForestMessage
variable {a : TreeMessage}

theorem positive (h : ForestMessage e A T R a) : a.Positive := by
  induction h with
  | leaf => exact ⟨by decide, by decide⟩
  | join _ _ _ _ h₁ h₂ => exact h₁.join h₂
  | attach _ _ _ _ _ _ h₁ h₂ => exact h₁.attach h₂

theorem roots_nonempty (h : ForestMessage e A T R a) : R.Nonempty := by
  induction h with
  | leaf => exact singleton_nonempty _
  | join _ _ _ _ h₁ _ => exact h₁.mono subset_union_left
  | attach => exact singleton_nonempty _

theorem roots_subset (h : ForestMessage e A T R a) : R ⊆ T := by
  induction h with
  | leaf => exact Subset.refl _
  | join _ _ _ _ h₁ h₂ => exact union_subset_union h₁ h₂
  | attach _ _ _ _ _ _ h₁ _ => exact h₁.trans subset_union_left

theorem covers (h : ForestMessage e A T R a) : ∀ i ∈ A, e i ⊆ T := by
  induction h with
  | leaf => simp
  | join _ _ _ _ h₁ h₂ =>
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (h₁ i hi).trans subset_union_left
    · exact (h₂ i hi).trans subset_union_right
  | attach parent children _ _ _ he h₁ h₂ =>
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [he, insert_eq]
      exact union_subset_union parent.roots_subset children.roots_subset
    rcases mem_union.mp hj with hj | hj
    · exact (h₁ j hj).trans subset_union_left
    · exact (h₂ j hj).trans subset_union_right

theorem bound (h : ForestMessage e A T R a) : RootBound e A T R := by
  induction h with
  | leaf => exact RootBound.leaf _ _
  | join _ _ hd ht h₁ h₂ => exact h₁.join h₂ hd ht
  | attach _ _ hd ht _ he h₁ h₂ => exact (h₁.join h₂ hd ht).attach he

theorem values (h : ForestMessage e A T R a) :
    a.D = rootSum e A T R 2 ∧ a.C = rootSum e A T R 1 := by
  induction h with
  | leaf => simp [TreeMessage.leaf, rootSum, deg]
  | join left right hd ht h₁ h₂ =>
    simp only [TreeMessage.join, h₁.1, h₁.2, h₂.1, h₂.2,
      rootSum_union left.covers right.covers hd ht left.roots_subset right.roots_subset, and_self]
  | attach parent children hd ht hi he h₁ h₂ =>
    have hr := singleton_subset_iff.mp parent.roots_subset
    have heq := rootSum_attach parent.covers children.covers hd ht hr children.roots_subset hi he
    simp only [TreeMessage.attach, h₁.1, h₁.2, h₂.1, h₂.2, heq, sub_self,
      show (2 : ℤ) - 1 = 1 from rfl, rootSum_zero _ _ hr]
    constructor <;> ring

theorem sparse [Fintype I] [Fintype V] (h : ForestMessage e univ T R a) : Sparse e :=
  h.bound.pseudoforest.sparse

/-- In particular the root reports the alternating dimension formula. -/
theorem formula_eq [Fintype I] [Fintype V] (h : ForestMessage e univ univ R a) :
    formula e = a.D :=
  (h.values.1.trans (rootSum_two e R)).symm

end ForestMessage
end Quantum3SAT
