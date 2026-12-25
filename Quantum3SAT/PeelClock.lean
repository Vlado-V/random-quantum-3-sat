/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelSlots

/-! # Clock and endpoint of the exploration

Each peeled row carries a singleton and is absent from the largest stable
subsystem. The first state with no singleton is therefore the full two-core.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

variable {w : Toss n m} {t : ℕ} {u : Slot m}

theorem core_subset_live (w : Toss n m) (t : ℕ) :
    coreRows w ⊆ live w t := by
  induction t with
  | zero => exact subset_univ _
  | succ t ih =>
    cases he : pick w (live w t) with
    | none => rwa [live_succ_none he]
    | some u =>
      rw [live_succ_some he]
      exact coreRows_avoid_singleton w ih (pick_one he)

theorem live_eq_core (he : pick w (live w t) = none) :
    live w t = coreRows w :=
  Subset.antisymm (pick_none.mp he).subset_coreRows (core_subset_live w t)

theorem core_lt_live (he : pick w (live w t) = some u) :
    coreM w < (live w t).card := by
  have hs := coreRows_avoid_singleton w (core_subset_live w t) (pick_one he)
  exact lt_of_le_of_lt (card_le_card hs)
    (card_lt_card (erase_ssubset (mem_slots.mp (pick_mem he))))

theorem live_card (w : Toss n m) (t : ℕ) :
    (live w t).card = max (m - t) (coreM w) := by
  induction t with
  | zero =>
    have hb : coreM w ≤ m := by simpa [coreM] using card_le_univ (coreRows w)
    simp [live, max_eq_left hb]
  | succ t ih =>
    cases he : pick w (live w t) with
    | none =>
      have h : (live w t).card = coreM w := congrArg Finset.card (live_eq_core he)
      rw [live_succ_none he]
      omega
    | some u =>
      have h := core_lt_live he
      rw [live_succ_some he, card_erase_of_mem (mem_slots.mp (pick_mem he))]
      omega

theorem live_none_le (he : pick w (live w t) = none) :
    m - coreM w ≤ t := by
  have h : (live w t).card = coreM w := congrArg Finset.card (live_eq_core he)
  have := live_card w t
  omega

theorem live_some_lt (he : pick w (live w t) = some u) :
    t < m - coreM w := by
  have h := core_lt_live he
  have := live_card w t
  omega

theorem split_clock (h : ℕ) : ∃ t : ℕ, h = 2*t ∨ h = 2*t+1 := by
  exact ⟨h / 2, by omega⟩

theorem before_sum (w : Toss n m) (S : Rows m) :
    ∑ v, (before w S).load v = 3 * (m - (before w S).clock / 2) -
      2 * ((before w S).clock % 2) := by
  change ∑ v, counts w (slots S) v =
    3 * (m - 2 * (m - S.card) / 2) - 2 * (2 * (m - S.card) % 2)
  rw [counts_sum, slots_card]
  have h : S.card ≤ m := by simpa using card_le_univ S
  omega

theorem between_sum (w : Toss n m) (S : Rows m) (u : Slot m) (hu : u ∈ slots S) :
    ∑ v, (between w S u).load v = 3 * (m - (between w S u).clock / 2) -
      2 * ((between w S u).clock % 2) := by
  change ∑ v, counts w (poolTwo S u) v =
    3 * (m - (2 * (m - S.card) + 1) / 2) - 2 * ((2 * (m - S.card) + 1) % 2)
  rw [counts_sum, poolTwo, card_erase_of_mem (partner_mem hu), poolOne,
    card_erase_of_mem hu, slots_card]
  have h : S.card ≤ m := by simpa using card_le_univ S
  omega

end Peeling
open Peeling
variable {n m : ℕ}

theorem peel_initial (w : Toss n m) : peel 0 w = PeelState.initial w := by
  simpa [before, live, PeelState.initial] using peel_even 0 w

theorem peel_clock (h : ℕ) (w : Toss n m) :
    (peel h w).clock = min h (2 * (m - coreM w)) := by
  obtain ⟨t,rfl|rfl⟩ := split_clock h
  · rw [peel_even]
    change 2 * (m - (live w t).card) = _
    have := live_card w t
    omega
  · cases he : pick w (live w t) with
    | none =>
      rw [peel_odd_none he, live_eq_core he]
      change 2 * (m - coreM w) = _
      have := live_none_le he
      omega
    | some u =>
      rw [peel_odd_some he]
      change 2 * (m - (live w t).card) + 1 = _
      have := live_some_lt he
      have := live_card w t
      omega

theorem peel_active (h : ℕ) (w : Toss n m) :
    (peel h w).active ↔ h < 2 * (m - coreM w) := by
  obtain ⟨t,rfl|rfl⟩ := split_clock h
  · rw [peel_even]
    cases he : pick w (live w t) with
    | none =>
      have := live_none_le he
      exact iff_of_false (before_inactive he) (by omega)
    | some u =>
      have := live_some_lt he
      exact iff_of_true (before_active_some he) (by omega)
  · cases he : pick w (live w t) with
    | none =>
      rw [peel_odd_none he]
      have := live_none_le he
      exact iff_of_false (before_inactive he) (by omega)
    | some u =>
      rw [peel_odd_some he]
      have := live_some_lt he
      exact iff_of_true (between_active _ _ _) (by omega)

theorem peel_stopped (h : ℕ) (w : Toss n m) (hh : 2 * (m - coreM w) ≤ h) :
    peel h w = PeelState.final w := by
  obtain ⟨t,rfl|rfl⟩ := split_clock h <;> cases he : pick w (live w t) with
  | none =>
    first | rw [peel_even, live_eq_core he] | rw [peel_odd_none he, live_eq_core he]
    rfl
  | some u => have := live_some_lt he; omega

theorem peel_final (w : Toss n m) : peel (2 * m) w = PeelState.final w :=
  peel_stopped _ w (by omega)

theorem peel_sum_load (h : ℕ) (w : Toss n m) :
    ∑ v, (peel h w).load v = 3 * (m - (peel h w).clock / 2) - 2 * ((peel h w).clock % 2) := by
  obtain ⟨t,rfl|rfl⟩ := split_clock h
  · rw [peel_even]
    exact before_sum _ _
  · cases he : pick w (live w t) with
    | none =>
      rw [peel_odd_none he]
      exact before_sum _ _
    | some u =>
      rw [peel_odd_some he]
      exact between_sum _ _ _ (pick_mem he)

end
end Quantum3SAT
