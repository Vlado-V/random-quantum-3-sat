/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelClock
public import Mathlib.Algebra.BigOperators.Field

/-! # Number of eligible partner slots and normalization -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

open Peeling
variable {n m h : ℕ}

theorem peel_active_pool_sum (w : Toss n m) (ha : (peel h w).active) :
    (∑ v, ((peel h w).pool v : ℝ)) = ((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  obtain ⟨t,rfl|rfl⟩ := split_clock h <;> cases he : pick w (live w t) with
  | none =>
    first | rw [peel_even] at ha | rw [peel_odd_none he] at ha
    exact (before_inactive he ha).elim
  | some u =>
    have hc := live_card w t
    have hl := live_some_lt he
    first
    | rw [peel_even, before_pool he, counts_sum, poolOne, card_erase_of_mem (pick_mem he),
        slots_card]
      omega
    | rw [peel_odd_some he, between_pool, counts_sum, poolTwo,
        card_erase_of_mem (partner_mem (pick_mem he)), poolOne, card_erase_of_mem (pick_mem he),
        slots_card]
      omega

theorem peel_active_pool_pos (w : Toss n m) (ha : (peel h w).active) :
    0 < ∑ v, ((peel h w).pool v : ℝ) := by
  rw [peel_active_pool_sum w ha]
  have := (peel_active h w).mp ha
  exact Nat.cast_pos.mpr (by omega)

theorem peel_prob_nonneg (w : Toss n m) (h : ℕ) (v : Fin n) :
    0 ≤ (peel h w).prob v := by
  unfold PeelState.prob
  split
  · exact div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem peel_prob_total (hn : 0 < n) (w : Toss n m) (h : ℕ) :
    ∑ v, (peel h w).prob v = 1 := by
  by_cases ha : (peel h w).active
  · simp only [PeelState.prob, ha, ↓reduceIte, ← sum_div]
    exact div_self (peel_active_pool_pos w ha).ne'
  · simp only [PeelState.prob, ha, ↓reduceIte, ← sum_div, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hn.ne')

end
end Quantum3SAT
