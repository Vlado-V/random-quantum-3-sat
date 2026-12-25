/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoeffDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Counting allocations by removing one bin

For a chosen constrained bin, partition the allocations by the exact set of
slots sent there. Restriction to its complement removes one constrained bin
without changing the number of unrestricted bins. This gives the binomial
recurrence `allocEnum` including the boundary case of an empty set of bins.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

/-- `allocEnum r n t` counts assignments of `t` labelled slots to `r` unrestricted
and `n` constrained bins, each constrained bin receiving at least two slots. -/
def allocEnum (r : ℕ) : ℕ → ℕ → ℕ
  | 0, t => r ^ t
  | n+1, t => ∑ j ∈ range (t+1), t.choose j * if 2 ≤ j then allocEnum r n (t-j) else 0

namespace AllocEnum

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

private abbrev Words (A : Type) [Fintype A] (U : Finset B) :=
  {w : A → B // ∀ b ∈ U, 2 ≤ allocLoad w b}

/-- The labelled slots assigned to a specified bin. -/
def fiber (w : A → B) (b : B) : Finset A :=
  univ.filter fun a => w a = b

/-- Restore a bin with prescribed fiber `S` to an allocation of the remaining slots. -/
def extend (S : Finset A) (b : B) (u : ↥(Sᶜ) → {v : B // v ≠ b}) (a : A) : B :=
  if ha : a ∈ S then b else (u ⟨a, mem_compl.mpr ha⟩).val

omit [DecidableEq B] in
theorem extend_apply (S : Finset A) (b : B) (u : ↥(Sᶜ) → {v : B // v ≠ b})
    (a : ↥(Sᶜ)) : extend S b u a.val = (u a).val := by
  simp [extend, mem_compl.mp a.property]

theorem fiber_extend (S : Finset A) (b : B) (u : ↥(Sᶜ) → {v : B // v ≠ b}) :
    fiber (extend S b u) b = S := by
  ext a
  simp only [fiber, mem_filter, mem_univ, true_and]
  by_cases ha : a ∈ S
  · simp [extend, ha]
  · simp [extend, ha, (u ⟨a, mem_compl.mpr ha⟩).property]

theorem exists_extend (S : Finset A) (b : B) (w : A → B) (hw : fiber w b = S) :
    ∃ u : ↥(Sᶜ) → {v : B // v ≠ b}, extend S b u = w := by
  have h (a : A) : a ∈ S ↔ w a = b := by simp [← hw, fiber]
  refine ⟨fun a => ⟨w a, fun he => mem_compl.mp a.property ((h a).mpr he)⟩, ?_⟩
  funext a
  by_cases ha : a ∈ S
  · simp [extend, ha, (h a).mp ha]
  · simp [extend, ha]

theorem load_extend (S : Finset A) (b : B) (u : ↥(Sᶜ) → {v : B // v ≠ b})
    (v : {v : B // v ≠ b}) : allocLoad (extend S b u) v.val = allocLoad u v := by
  symm
  unfold allocLoad
  refine card_bij (fun a _ => a.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by rw [extend_apply, (mem_filter.mp ha).2]⟩
  · intro a ha
    have h := (mem_filter.mp ha).2
    have haS : a ∈ Sᶜ := mem_compl.mpr fun ha' => v.property (h.symm.trans (by simp [extend, ha']))
    refine ⟨⟨a, haS⟩, mem_filter.mpr ⟨mem_univ _, Subtype.ext ?_⟩, rfl⟩
    exact (extend_apply S b u ⟨a, haS⟩).symm.trans h

variable [Fintype B]

/-- At a fixed fiber, the other slots can be assigned to the remaining bins
with precisely the remaining load conditions. -/
private theorem card_fiber (U : Finset B) {b : B} (hb : b ∈ U) (S : Finset A) :
    Fintype.card {w : Words A U // fiber w.val b = S} =
      if 2 ≤ S.card then Fintype.card (Words ↥(Sᶜ) (U.subtype (· ≠ b))) else 0 := by
  split
  next hS =>
    let g (u : Words ↥(Sᶜ) (U.subtype (· ≠ b))) : {w : Words A U // fiber w.val b = S} :=
      ⟨⟨extend S b u.val, by
        intro v hv
        by_cases h : v = b
        · subst v
          change 2 ≤ (fiber (extend S b u.val) b).card
          rwa [fiber_extend]
        · exact (load_extend S b u.val ⟨v, h⟩).symm ▸
            u.property ⟨v, h⟩ (mem_subtype.mpr hv)⟩, fiber_extend S b u.val⟩
    symm
    apply Fintype.card_of_bijective (f := g)
    constructor
    · intro u u' h
      have he : extend S b u.val = extend S b u'.val :=
        congrArg (fun w : {w : Words A U // fiber w.val b = S} => w.val.val) h
      apply Subtype.ext
      funext a
      apply Subtype.ext
      rw [← extend_apply, ← extend_apply, he]
    · intro w
      obtain ⟨u, hu⟩ := exists_extend S b w.val.val w.property
      have hv : ∀ v ∈ U.subtype (· ≠ b), 2 ≤ allocLoad u v := by
        intro v hv
        rw [← load_extend, hu]
        exact w.val.property _ (mem_subtype.mp hv)
      exact ⟨⟨u, hv⟩, Subtype.ext (Subtype.ext hu)⟩
  next hS =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun w => hS ?_⟩
    rw [← w.property]
    exact w.val.property b hb

/-- The counting recurrence is independent of the labels of the slots, the
bins and the distinguished subset of constrained bins. -/
theorem card_eq (A : Type) [Fintype A] [DecidableEq A]
    {B : Type} [Fintype B] [DecidableEq B] (U : Finset B) :
    Fintype.card {w : A → B // ∀ b ∈ U, 2 ≤ allocLoad w b} =
      allocEnum (Fintype.card B - U.card) U.card (Fintype.card A) := by
  generalize hn : U.card = n
  induction n generalizing A B with
  | zero =>
    have hU := card_eq_zero.mp hn
    subst U
    rw [Fintype.card_subtype]
    simp [allocEnum]
  | succ n ih =>
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < U.card by omega)
    have hn' : (U.subtype (· ≠ b)).card = n := by
      rw [card_subtype, filter_ne', card_erase_of_mem hb, hn, Nat.succ_sub_one]
    have hr : Fintype.card {v : B // v ≠ b} - n = Fintype.card B - (n+1) := by
      rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ b), card_univ]
      omega
    let f (j : ℕ) := if 2 ≤ j then allocEnum (Fintype.card B - (n+1)) n
        (Fintype.card A - j) else 0
    have hs (S : Finset A) :
        Fintype.card {w : Words A U // fiber w.val b = S} = f S.card := by
      rw [card_fiber U hb, ih ↥(Sᶜ) _ hn', hr, Fintype.card_coe, card_compl]
    calc
      Fintype.card (Words A U) =
          ∑ S ∈ (univ : Finset A).powerset,
            Fintype.card {w : Words A U // fiber w.val b = S} := by
        rw [← card_univ]
        simp_rw [Fintype.card_subtype (fun w : Words A U => fiber w.val b = _)]
        exact card_eq_sum_card_fiberwise (f := fun w : Words A U => fiber w.val b)
          fun _ _ => mem_powerset.mpr (subset_univ _)
      _ = ∑ S ∈ (univ : Finset A).powerset, f S.card := sum_congr rfl fun S _ => hs S
      _ = _ := by
        rw [sum_powerset, card_univ, allocEnum]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_powersetCard j _ f, card_univ, smul_eq_mul]

end AllocEnum

end Quantum3SAT
