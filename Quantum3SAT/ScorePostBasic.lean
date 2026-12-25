/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Quantum3SAT.PeelPool

/-!
# Backward score after the initial throws

The singleton removal has no effect on either score. The active increment
is the sum of a common parameter shift and one decrement, chosen with
probability proportional to the number of balls left in the bin.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

variable {n m h : ℕ} {B : ℝ}

theorem score_pool (s : PeelState n) (heavy : Bool) (b : ℝ) (v : Fin n) :
    score heavy b 0 (s.pool v) = score heavy b 0 (s.load v) := by
  unfold PeelState.pool
  split
  · rfl
  · split
    · next he =>
      unfold PeelState.dropBall
      split
      · next hv =>
        have hone : s.load v = 1 := hv.symm ▸ Classical.choose_spec he
        rw [hone]
        cases heavy <;> simp [score]
      · rfl
    · rfl

namespace ScorePost

def jump (heavy : Bool) (b : ℝ) (j : ℕ) :=
  score heavy b 0 (j-1) - score heavy b 0 j

def shift (heavy : Bool) (b b' : ℝ) (j : ℕ) :=
  score heavy b' 0 j - score heavy b 0 j

lemma jump_false (b : ℝ) (j : ℕ) :
    jump false b j = -b * (1 - (1-b)^(j-1)) := by
  cases j with
  | zero => simp [jump]
  | succ j =>
    simp only [jump, score, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, neg_zero, Real.exp_zero, pow_succ]
    ring

lemma frozen (heavy : Bool) (B : ℝ) (m h : ℕ) (s : PeelState n) (ha : ¬s.active)
    (v : Fin n) :
    change (fullStep n m) (fullScore heavy B n m) (3*m+h) s v = 0 := by
  simp [change, fullStep, fullScore, PeelState.hit, ha, show ¬ 3*m+h < 3*m by omega,
    show ¬ 3*m+h+1 < 3*m by omega]

lemma active (heavy : Bool) (B : ℝ) (w : Toss n m) (ha : (peel h w).active)
    (v : Fin n) :
    change (fullStep n m) (fullScore heavy B n m) (3*m+h) (peel h w) v =
      (∑ u, shift heavy (par B n m h) (par B n m (h+1)) ((peel h w).pool u)) +
        jump heavy (par B n m (h+1)) ((peel h w).pool v) := by
  have hclock : (peel h w).clock = h := by
    rw [peel_clock, min_eq_left ((peel_active h w).mp ha).le]
  let s := peel h w
  let b := par B n m (h+1)
  have hdrop (u : Fin n) : score heavy b 0 (PeelState.dropBall s.pool v u) =
      score heavy b 0 (s.pool u) + if u = v then jump heavy b (s.pool v) else 0 := by
    by_cases he : u = v
    · subst u; simp [PeelState.dropBall, jump]
    · simp [PeelState.dropBall, he]
  simp only [change, fullStep, fullScore, show ¬ 3*m+h < 3*m by omega,
    show ¬ 3*m+h+1 < 3*m by omega, ↓reduceIte, postScore, PeelState.hit, ha, hclock]
  change (∑ u, score heavy b 0 (PeelState.dropBall s.pool v u)) -
    (∑ u, score heavy (par B n m h) 0 (s.load u)) = _
  simp_rw [hdrop, ← score_pool s heavy (par B n m h)]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ v)]
  unfold shift
  rw [sum_sub_distrib]
  unfold s b
  ring

lemma avg_add {p R : Fin n → ℝ} (hp : ∑ v, p v = 1) (d : ℝ) :
    (∑ v, p v * (d + R v)) = d + ∑ v, p v * R v := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp, one_mul]

/-- The additive term affects the mean but drops out of the variance. -/
lemma avg_square {p R : Fin n → ℝ} (hp : ∑ v, p v = 1) (d : ℝ) :
    (∑ v, p v * (d + R v)^2) =
      (∑ v, p v * (d + R v))^2 + (∑ v, p v * (R v)^2) - (∑ v, p v * R v)^2 := by
  have he (v : Fin n) : p v * (d + R v)^2 =
      p v * d^2 + 2*d * (p v * R v) + p v * (R v)^2 := by ring
  simp_rw [he]
  rw [avg_add hp, sum_add_distrib, sum_add_distrib, ← sum_mul, hp, ← mul_sum]
  ring

end ScorePost

open ScorePost in
theorem score_post_moment (w : Toss n m) (hs : Safe n m (h+1))
    (ha : (peel h w).active) :
    let s := peel h w
    let b := par B n m (h+1)
    let R := fun v => -b * (1 - (1-b)^(s.pool v - 1))
    secondMoment (fullProb n m) (fullStep n m) (fullScore false B n m) (3*m+h) s =
      (drift (fullProb n m) (fullStep n m) (fullScore false B n m) (3*m+h) s)^2 +
        (∑ v, s.prob v * (R v)^2) - (∑ v, s.prob v * R v)^2 := by
  have hn := hs.1
  simp only [secondMoment, drift, fullProb, show ¬ 3*m+h < 3*m by omega, ↓reduceIte,
    active false B w ha, jump_false]
  exact avg_square (peel_prob_total (by omega) w h) _

end
end Quantum3SAT
