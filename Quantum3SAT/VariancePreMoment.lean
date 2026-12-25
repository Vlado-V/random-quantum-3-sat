/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePreCompact
public import Quantum3SAT.FullChainStart
public import Quantum3SAT.ScorePreMoment
public import Quantum3SAT.CriticalRiemannDefs

/-!
# Exponential moments during the initial allocation

At time `i` the sum of all loads is exactly `i`. Subtracting the affine
terms from the surplus score therefore recovers the empirical mean of
`(1-b)^j`. A second choice of the parameter gives the empirical second
moment in the same way.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.VariancePre
noncomputable section

variable {n m i : ℕ}

def avgPower (b : ℝ) (s : PeelState n) : ℝ := (∑ v, (1 - b) ^ s.load v) / n

/-- The remaining mean equals its initial value less the mean already exposed. -/
theorem leftMean_eq (hn : 0 < n) (hm : 0 < m) (hi : i ≤ 3*m) (B : ℝ) :
    leftMean B n m i = B - par B n m 0 * ((i:ℝ) / n) := by
  have h := leftMean_at_zero hn hm B
  rw [leftMean, Nat.sub_zero] at h
  rw [leftMean, Nat.cast_sub hi, sub_div, mul_sub, h]

theorem avgPower_eq (hn : 0 < n) (hi : i < 3*m) (B : ℝ) (w : Toss n m) :
    avgPower (par B n m 0) (fullState i w) =
      Real.exp (leftMean B n m i) *
        (fullScore false B n m i (fullState i w) / n - (B - 1)) := by
  have haux : fullScore false B n m i (fullState i w) / n =
      B - 1 + Real.exp (-leftMean B n m i) * avgPower (par B n m 0) (fullState i w) := by
    rw [fullScore, ite_eq_left hi]
    simp only [preScore, score, Bool.false_eq_true, ite_false, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← Nat.cast_sum, fullState_sum_load hi.le, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, avgPower]
    rw [leftMean_eq hn (by omega) hi.le]
    field_simp
    ring
  rw [haux, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Transform the parameter so that the observed power is squared. -/
def secondParam (B : ℝ) (n m : ℕ) : ℝ := B * (2 - par B n m 0)

theorem par_secondParam (B : ℝ) (n m : ℕ) :
    par (secondParam B n m) n m 0 = 2 * par B n m 0 - (par B n m 0)^2 := by
  unfold secondParam par
  ring

theorem avgPower_secondParam (B : ℝ) (m : ℕ) (s : PeelState n) :
    avgPower (par (secondParam B n m) n m 0) s =
      (∑ v, ((1 - par B n m 0) ^ s.load v)^2) / n := by
  have h : 1 - par (secondParam B n m) n m 0 = (1 - par B n m 0)^2 := by
    rw [par_secondParam]
    ring
  simp only [avgPower, h, ← pow_mul, Nat.mul_comm 2]

variable {k M j : ℕ → ℕ} {z : ℝ} {B : ℕ → ℝ} {t b : ℝ}

theorem tendsto_leftMean (hk : Tendsto k atTop atTop) (hM : ∀ n, 0 < M n)
    (hj : ∀ n, j n ≤ 3 * M n) (hz : Tendsto (fun n => (j n:ℝ) / k n) atTop (𝓝 z))
    (hB : Tendsto B atTop (𝓝 t))
    (hb : Tendsto (fun n => par (B n) (k n) (M n) 0) atTop (𝓝 b)) :
    Tendsto (fun n => leftMean (B n) (k n) (M n) (j n)) atTop (𝓝 (t - b*z)) := by
  refine (hB.sub (hb.mul hz)).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  exact (leftMean_eq hn (hM n) (hj n) (B n)).symm

theorem tendsto_avgPower (hk : Tendsto k atTop atTop)
    (hj : ∀ n, j n < 3 * M n) (hz : Tendsto (fun n => (j n:ℝ) / k n) atTop (𝓝 z))
    (hB : Tendsto B atTop (𝓝 t))
    (hb : Tendsto (fun n => par (B n) (k n) (M n) 0) atTop (𝓝 b))
    (w : (n : ℕ) → Toss (k n) (M n))
    (hs : ∀ n, |fullScore false (B n) (k n) (M n) (j n) (fullState (j n) (w n)) -
        k n * target false (B n)| ≤ k n * gap (k n)) :
    Tendsto (fun n => avgPower (par (B n) (k n) (M n) 0) (fullState (j n) (w n))) atTop
      (𝓝 (Real.exp (-b * z))) := by
  have hc := tendsto_leftMean hk (fun n => by have := hj n; omega)
    (fun n => (hj n).le) hz hB hb
  have ht : Tendsto (fun n => target false (B n)) atTop (𝓝 (t - 1 + Real.exp (-t))) :=
    (hB.sub_const 1).add hB.neg.rexp
  have hf := tendsto_of_score_gap hk ht (Eventually.of_forall hs)
  have hl := hc.rexp.mul (hf.sub (hB.sub_const 1))
  rw [add_sub_cancel_left, ← Real.exp_add, show t - b * z + -t = -b * z by ring] at hl
  refine hl.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  exact (avgPower_eq hn (hj n) (B n) (w n)).symm

end
end Quantum3SAT.VariancePre
