/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScorePostMean
public import Quantum3SAT.ScoreTime
public import Quantum3SAT.ScoreTaylor

/-! # Uniform drift and increment bounds for the peeling phase -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

variable {n m h : ℕ} {B : ℝ}

open ScorePost in
/-- The active step consists of a parameter shift and a size-biased
decrement. After the stopping time neither the score nor the clock moves. -/
theorem score_post_bounds (hs : Safe n m (h+1)) (hb : Param B)
    (heavy : Bool) (w : Toss n m) :
    (∀ v : Fin n, 0 < (peel h w).prob v →
      |change (fullStep n m) (fullScore heavy B n m) (3*m+h) (peel h w) v| ≤ 10^30) ∧
    |drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) (3*m+h) (peel h w)| ≤
      10^30 / n := by
  by_cases ha : (peel h w).active
  · have hs' := hs.mono (Nat.le_succ h)
    obtain ⟨hb₀, hb₁⟩ := hs'.par_bounds hb
    obtain ⟨hb'₀, hb'₁⟩ := hs.par_bounds hb
    have hstep := hs.par_step hb (Nat.lt_succ_self h)
    have herr := hs.par_step_error hb (Nat.lt_succ_self h)
    rw [← peel_active_pool_sum w ha] at herr
    let X := fun v => shift heavy (par B n m h) (par B n m (h+1)) ((peel h w).pool v)
    let R := fun v => jump heavy (par B n m (h+1)) ((peel h w).pool v)
    have hr (v : Fin n) : |R v| ≤ 5 := by
      unfold R jump
      rw [abs_sub_comm]
      exact score_decrement_le heavy hb'₀ hb'₁ _
    have hT : (∑ v, ((peel h w).pool v : ℝ)) ≤ 3 * n := by
      rw [peel_active_pool_sum w ha]
      exact_mod_cast hs'.pool_bounds.2
    have hm : |∑ v, (X v + (peel h w).prob v * R v)| ≤ 1310000 / (n:ℝ) := by
      apply aggregate hs.n_pos hT
      intro v
      rw [PeelState.prob, ite_eq_left ha]
      refine cancellation (Nat.cast_pos.mpr hs.n_pos) (Nat.cast_nonneg _) hb'₀
        (peel_active_pool_pos w ha) (hr v) hstep herr ?_
      unfold X R shift jump
      rw [neg_sub]
      exact score_taylor_b heavy hb₀ hb₁ hb'₀ hb'₁ _
    obtain ⟨hc, hd⟩ := bounds hs.n_pos (peel_prob_total hs.n_pos w h)
      (peel_prob_nonneg w h) hr hm
    simp only [drift, fullProb, show ¬ 3*m+h < 3*m by omega, ↓reduceIte, active heavy B w ha]
    exact ⟨fun v _ => hc v, hd⟩
  · simp only [drift, frozen heavy B m h (peel h w) ha, mul_zero, sum_const_zero, abs_zero]
    exact ⟨fun _ _ => by positivity, by positivity⟩

end Quantum3SAT
