/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreBoundsBasic
public import Quantum3SAT.FullChainBasic
public import Quantum3SAT.ScorePre
public import Quantum3SAT.ScorePost

/-! # Uniform score estimates across the two phases -/
@[expose] public section
open Filter
namespace Quantum3SAT
variable {n m H i : ℕ} {B : ℝ}

/-- Uniform jump and drift bounds up to the deterministic horizon, including the
transition from the last throw to the first peeling state. -/
theorem score_bounds (hs : Safe n m H) (hB : Param B) (hi : i < 3*m+H)
    (heavy : Bool) (w : Toss n m) :
    (∀ v : Fin n, 0 < fullProb n m i (fullState i w) v →
      |change (fullStep n m) (fullScore heavy B n m) i (fullState i w) v| ≤ 10^30) ∧
    |drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i (fullState i w)| ≤
      10^30 / (n : ℝ) := by
  by_cases h : i < 3*m
  · constructor
    · exact fun v _ => (change_pre_le hs hB h heavy _ v).trans (by norm_num)
    · exact (drift_pre_le hs hB h heavy _).trans
        (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hj : j + 1 ≤ H := by omega
    have hp := score_post_bounds (hs.mono hj) hB heavy w
    rw [fullState_peel]
    refine ⟨?_, hp.2⟩
    intro v hv
    rw [fullProb, ite_eq_right h] at hv
    exact hp.1 v hv

end Quantum3SAT
