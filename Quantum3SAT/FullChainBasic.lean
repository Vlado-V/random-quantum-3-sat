/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs

/-!
# A common clock for the initial throws and the peeling process

The first three times per row reveal one endpoint apiece in row-major
order. The peeling clock then begins at zero, on exactly the occupancies
formed by those throws.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

variable {n m i : ℕ}

namespace Peeling

def slotNumber (a : Slot m) : ℕ := a.1.val * 3 + a.2.val

def slotAt (hi : i < 3*m) : Slot m := (⟨i/3, by omega⟩, ⟨i%3, by omega⟩)

theorem slotNumber_injective : Function.Injective (@slotNumber m) := by
  intro a b h
  unfold slotNumber at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

@[simp] theorem slotNumber_slotAt (hi : i < 3*m) : slotNumber (slotAt hi) = i := by
  change i / 3 * 3 + i % 3 = i
  omega

def prefixPool (m i : ℕ) : Finset (Slot m) := univ.filter fun a => slotNumber a < i

@[simp] theorem mem_prefixPool {a : Slot m} : a ∈ prefixPool m i ↔ slotNumber a < i := by
  simp [prefixPool]

@[simp] theorem slotAt_notMem (hi : i < 3*m) : slotAt hi ∉ prefixPool m i := by simp

@[simp] theorem prefixPool_zero (m : ℕ) : prefixPool m 0 = ∅ := by ext; simp

theorem prefixPool_full (m : ℕ) : prefixPool m (3*m) = slots univ := by
  ext a
  rw [mem_prefixPool, mem_slots]
  unfold slotNumber
  exact iff_of_true (by omega) (mem_univ _)

theorem prefixPool_succ (hi : i < 3*m) :
    prefixPool m (i+1) = insert (slotAt hi) (prefixPool m i) := by
  ext a
  rw [mem_prefixPool, mem_insert, mem_prefixPool]
  constructor
  · intro ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | h
    · exact Or.inr h
    · exact Or.inl (slotNumber_injective (h.trans (slotNumber_slotAt hi).symm))
  · rintro (rfl|h)
    · simp
    · omega

theorem prefixPool_card (hi : i ≤ 3*m) : (prefixPool m i).card = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prefixPool_succ hi, card_insert_of_notMem (slotAt_notMem hi), ih (by omega)]

def preState (i : ℕ) (w : Toss n m) : PeelState n :=
  ⟨0, counts w (prefixPool m i)⟩

theorem preState_succ (hi : i < 3*m) (w : Toss n m) :
    preState (i+1) w = raiseLoad (preState i w) (w (slotAt hi).1 (slotAt hi).2) := by
  unfold preState raiseLoad
  congr 1
  funext v
  simp only [counts, prefixPool_succ hi, filter_insert]
  split
  · rename_i h
    rw [card_insert_of_notMem (fun h' => slotAt_notMem hi (mem_filter.mp h').1), ite_eq_left h.symm]
  · rename_i h
    rw [ite_eq_right (Ne.symm h)]

end Peeling

open Peeling

def fullState (i : ℕ) (w : Toss n m) : PeelState n :=
  if i < 3*m then preState i w else peel (i-3*m) w

theorem fullState_peel (h : ℕ) (w : Toss n m) : fullState (3*m+h) w = peel h w := by
  simp [fullState]

theorem fullState_pre (hi : i ≤ 3*m) (w : Toss n m) : fullState i w = preState i w := by
  rcases hi.lt_or_eq with h|rfl
  · exact ite_eq_left h
  · simp [fullState, preState, prefixPool_full, counts_slots, peel_initial, PeelState.initial]

theorem fullState_zero (w : Toss n m) : fullState 0 w = ⟨0, fun _ => 0⟩ := by
  rw [fullState_pre (Nat.zero_le _)]
  simp [preState]
  funext v
  simp [counts]

theorem fullState_clock (hi : i ≤ 3*m) (w : Toss n m) : (fullState i w).clock = 0 := by
  rw [fullState_pre hi]
  rfl

theorem fullState_sum_load (hi : i ≤ 3*m) (w : Toss n m) :
    ∑ v, (fullState i w).load v = i := by
  rw [fullState_pre hi]
  exact (counts_sum w _).trans (prefixPool_card hi)

theorem fullState_succ (hi : i < 3*m) (w : Toss n m) :
    fullState (i+1) w = raiseLoad (fullState i w) (w (slotAt hi).1 (slotAt hi).2) := by
  rw [fullState_pre hi.le, fullState_pre hi, preState_succ hi]

end
end Quantum3SAT
