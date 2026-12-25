/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopBounds
public import Quantum3SAT.StopSign
public import Quantum3SAT.ScoreTimeBounds

/-! # The heavy load at an attained even clock

At the unit thinning parameter the heavy score counts every ball except
singletons. It is bounded by the total load, with equality at the stopping time.
These two comparisons suffice to locate the stop.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n m t h H : ℕ}

/-- Mean chosen so that, if the process reaches this clock, no thinning is needed. -/
noncomputable def stopParam (n m h : ℕ) := lam (density n m) (timeAt n h)

theorem Safe.stopParam (hs : Safe n m h) : Param (Quantum3SAT.stopParam n m h) :=
  ⟨le_trans (by norm_num) hs.lam_bounds.1, le_trans hs.lam_bounds.2 (by norm_num)⟩

private theorem score_at_unit (j : ℕ) :
    score true 1 0 j = if j = 1 then 0 else (j : ℝ) := by
  rcases j with _ | _ | j
  · simp [score]
  · simp [score]
  · simp [score]

private theorem peel_load_identity (w : Toss n m) (hn : 0 < n)
    (ht : 2*t ≤ 2*(m - coreM w)) :
    ∑ v, ((peel (2*t) w).load v : ℝ) =
      (n : ℝ) * (3 * (density n m - timeAt n (2*t))) := by
  have hl : ∑ v, (peel (2*t) w).load v = 3 * (m - t) := by
    rw [peel_sum_load, peel_clock, min_eq_left ht]
    omega
  rw [← Nat.cast_sum, hl, Nat.cast_mul, Nat.cast_sub (by omega : t ≤ m), density, timeAt]
  push_cast
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem peel_heavy_load (w : Toss n m) (hs : Safe n m (2*t)) (ht : 2*t ≤ 2*(m - coreM w)) :
    let F := postScore true (stopParam n m (2*t)) n m (peel (2*t) w)
    let T := (n : ℝ) * (3 * (density n m - timeAt n (2*t)))
    F ≤ T ∧ (2*(m - coreM w) ≤ 2*t → F = T) := by
  have hp : par (stopParam n m (2*t)) n m (peel (2*t) w).clock = 1 := by
    rw [par, peel_clock, min_eq_left ht, stopParam]
    exact div_self (by linarith only [hs.lam_bounds.1])
  dsimp only [postScore]
  rw [hp, ← peel_load_identity w hs.n_pos ht]
  constructor
  · refine sum_le_sum fun v _ => ?_
    rw [score_at_unit]
    split <;> simp
  · intro he
    have ha : ¬ (peel (2*t) w).active := by rwa [peel_active, not_lt]
    refine sum_congr rfl fun v _ => ?_
    rw [score_at_unit, ite_eq_right]
    exact fun hv => ha (Or.inr ⟨v, hv⟩)

end Quantum3SAT
