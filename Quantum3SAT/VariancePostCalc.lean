/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScorePostBasic
public import Quantum3SAT.ScoreTimeBounds
public import Quantum3SAT.CriticalRiemannDefs

/-!
# The two observable moments in a peeling step

At an active step, a partner is drawn with probability proportional to
the current pool. Weighting the first and second powers of the random
decrement by these loads recovers two of the heavy-load observables.
Their parameters are chosen at the current clock to reproduce thinning
at the next clock.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.VariancePost
noncomputable section

variable {n m k : ℕ} {ξ : ℝ}

/-- The pool size per vertex, including the parity correction. -/
def mass (n m k : ℕ) : ℝ := ((3 * (m-k/2) - 1 - k%2 : ℕ) : ℝ) / n

def intensity (n m k : ℕ) : ℝ := lam (density n m) (timeAt n k)

def thin (ξ : ℝ) (n m k : ℕ) : ℝ := par ξ n m (k+1)

def firstParam (ξ : ℝ) (n m k : ℕ) : ℝ :=
  thin ξ n m k * intensity n m k

def secondParam (ξ : ℝ) (n m k : ℕ) : ℝ :=
  thin ξ n m k * (2 - thin ξ n m k) * intensity n m k

/-- Variance as a function of thinning, total load, and two heavy scores.
The last three arguments must all use the same normalization. -/
def fromScores (b r x y : ℝ) : ℝ :=
  (2*b*x - b/(2-b)*y)/r - (x/r)^2

theorem fromScores_scale (b r x y N : ℝ) (hN : N ≠ 0) :
    fromScores b (r/N) (x/N) (y/N) = fromScores b r x y := by
  rw [fromScores, fromScores, ← mul_div_assoc, ← mul_div_assoc, ← sub_div,
    div_div_div_cancel_right₀ hN, div_div_div_cancel_right₀ hN]

theorem first_load (b : ℝ) (j : ℕ) :
    (j : ℝ) * (-b * (1 - (1-b)^(j-1))) = -score true b 0 j := by
  simp [score]
  ring

theorem second_load {b : ℝ} (hb : 2-b ≠ 0) (j : ℕ) :
    (j : ℝ) * (-b * (1 - (1-b)^(j-1)))^2 =
      2*b*score true b 0 j - b/(2-b)*score true (b*(2-b)) 0 j := by
  have hp : (1-b*(2-b))^(j-1) = ((1-b)^(j-1))^2 := by
    rw [show 1-b*(2-b) = (1-b)^2 from by ring, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  simp [score, hp]
  field_simp
  ring

/-- Changing from current state loads to the pool leaves these scores unchanged. -/
theorem pool_score (w : Toss n m) (ha : (peel k w).active)
    (hμ : intensity n m k ≠ 0) (b : ℝ) :
    (∑ v, score true b 0 ((peel k w).pool v)) =
      postScore true (b * intensity n m k) n m (peel k w) := by
  have hclock : (peel k w).clock = k := by
    rw [peel_clock, min_eq_left ((peel_active k w).mp ha).le]
  have hp : par (b * intensity n m k) n m k = b := mul_div_cancel_right₀ b hμ
  simp only [postScore, hclock, hp, score_pool]

theorem pool_moments (s : PeelState n) (ha : s.active) {b : ℝ} (hb : 2-b ≠ 0) :
    let R := fun v => -b * (1 - (1-b)^(s.pool v - 1))
    (∑ v, s.prob v * (R v)^2) - (∑ v, s.prob v * R v)^2 =
      fromScores b (∑ v, (s.pool v : ℝ)) (∑ v, score true b 0 (s.pool v))
        (∑ v, score true (b*(2-b)) 0 (s.pool v)) := by
  dsimp only
  simp only [PeelState.prob, ha, ↓reduceIte, div_mul_eq_mul_div, first_load,
    ← sum_div, sum_neg_distrib, neg_div, neg_sq]
  simp only [second_load hb, sum_sub_distrib, ← mul_sum, fromScores]

theorem thin_bounds (hc : Critical ξ) (hs : Safe n m (k+1)) :
    0.75 ≤ thin ξ n m k ∧ thin ξ n m k ≤ 1.1 := by
  obtain ⟨hl,hu⟩ := hs.lam_bounds
  have hp : 0 < lam (density n m) (timeAt n (k+1)) := by linarith
  rw [thin, par, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [hc.xi_bounds.1, hc.xi_bounds.2]

/-- Exact finite-time identity, with the drift retained as a squared term. -/
theorem moment_eq (hc : Critical ξ) (hs : Safe n m (k+1))
    (w : Toss n m) (ha : (peel k w).active) :
    secondMoment (fullProb n m) (fullStep n m) (fullScore false ξ n m)
        (3*m+k) (peel k w) =
      (drift (fullProb n m) (fullStep n m) (fullScore false ξ n m) (3*m+k) (peel k w))^2 +
        fromScores (thin ξ n m k) (mass n m k)
          (postScore true (firstParam ξ n m k) n m (peel k w) / n)
          (postScore true (secondParam ξ n m k) n m (peel k w) / n) := by
  have hμ : intensity n m k ≠ 0 := by
    unfold intensity
    linarith [(hs.mono (Nat.le_succ _)).lam_bounds.1]
  have hb : 2 - thin ξ n m k ≠ 0 := by linarith [(thin_bounds hc hs).2]
  have hpool := pool_moments _ ha hb
  dsimp only at hpool
  rw [peel_active_pool_sum w ha, pool_score w ha hμ, pool_score w ha hμ] at hpool
  rw [mass, fromScores_scale _ _ _ _ _ (Nat.cast_ne_zero.mpr hs.n_pos.ne'),
    firstParam, secondParam, ← hpool]
  have he := score_post_moment (B := ξ) w hs ha
  dsimp only at he
  rw [he, add_sub_assoc]
  rfl

end
end Quantum3SAT.VariancePost
