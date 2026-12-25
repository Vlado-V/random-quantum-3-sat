/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Mathlib.Algebra.BigOperators.Field

/-!
# Exact increments in the initial allocation process

A throw advances the common remaining mean for all bins and raises exactly
one load. For the surplus score, the random part is an affine function of
`(1-b)^j`, where `j` is the load of the chosen bin before the throw.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n m i : ℕ}

namespace ScorePre

/-- The part of the change that depends on the bin chosen. -/
noncomputable def inc (heavy : Bool) (b c : ℝ) (j : ℕ) : ℝ :=
  score heavy b c (j+1) - score heavy b c j

/-- At the very last throw, the remaining mean and the peeling clock are both
zero, so the two definitions of the observable agree. -/
private theorem next_eq (heavy : Bool) (B : ℝ) (hi : i < 3*m) (s : PeelState n) (v : Fin n) :
    fullScore heavy B n m (i+1) (fullStep n m i s v) =
      preScore heavy B n m (i+1) (raiseLoad s v) := by
  rw [fullStep, ite_eq_left hi, fullScore]
  split
  · rfl
  · have h : i+1 = 3*m := by omega
    simp [h, preScore, postScore, raiseLoad, leftMean]

theorem change_eq (heavy : Bool) (B : ℝ) (hi : i < 3*m) (s : PeelState n) (v : Fin n) :
    change (fullStep n m) (fullScore heavy B n m) i s v =
      (preScore heavy B n m (i+1) s - preScore heavy B n m i s) +
        inc heavy (par B n m 0) (leftMean B n m (i+1)) (s.load v) := by
  have h : preScore heavy B n m (i+1) (raiseLoad s v) =
      preScore heavy B n m (i+1) s + inc heavy (par B n m 0) (leftMean B n m (i+1)) (s.load v) := by
    rw [← sub_eq_iff_eq_add', preScore, preScore, ← sum_sub_distrib, sum_eq_single v]
    · simp [raiseLoad, inc]
    · intro u _ hu
      simp [raiseLoad, hu]
    · simp
  rw [change, next_eq heavy B hi, fullScore, ite_eq_left hi, h, sub_add_eq_add_sub]

theorem drift_eq (hn : 0 < n) (heavy : Bool) (B : ℝ) (hi : i < 3*m) (s : PeelState n) :
    drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i s =
      (preScore heavy B n m (i+1) s - preScore heavy B n m i s) +
        (∑ v, inc heavy (par B n m 0) (leftMean B n m (i+1)) (s.load v)) / n := by
  unfold drift
  simp_rw [change_eq heavy B hi, fullProb, ite_eq_left hi, mul_add]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  field_simp

theorem drift_sum (hn : 0 < n) (heavy : Bool) (B : ℝ) (hi : i < 3*m) (s : PeelState n) :
    drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i s =
      ∑ v, (score heavy (par B n m 0) (leftMean B n m (i+1)) (s.load v) -
        score heavy (par B n m 0) (leftMean B n m i) (s.load v) +
        inc heavy (par B n m 0) (leftMean B n m (i+1)) (s.load v) / n) := by
  rw [drift_eq hn heavy B hi, preScore, preScore, sum_add_distrib, sum_sub_distrib, ← sum_div]

private theorem affine_moment (hn : 0 < n) (d a : ℝ) (f : Fin n → ℝ) :
    (∑ v, 1/(n : ℝ) * (d - a * f v)^2) =
      (∑ v, 1/(n : ℝ) * (d - a * f v))^2 +
        a^2 * ((∑ v, f v ^ 2) / n - ((∑ v, f v) / n)^2) := by
  simp_rw [← mul_sum, sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem inc_false (b c : ℝ) (j : ℕ) :
    inc false b c j = b - b * Real.exp (-c) * (1-b)^j := by
  simp [inc, score, pow_succ]
  ring

end ScorePre

/-- The exact one-step second moment for surplus, including its squared drift.
The first and second empirical powers of `1-b` determine the entire variance. -/
theorem secondMoment_pre_eq (hn : 0 < n) (B : ℝ) (hi : i < 3*m) (s : PeelState n) :
    secondMoment (fullProb n m) (fullStep n m) (fullScore false B n m) i s =
      (drift (fullProb n m) (fullStep n m) (fullScore false B n m) i s)^2 +
      (par B n m 0 * Real.exp (-leftMean B n m (i+1)))^2 *
        ((∑ v, ((1-par B n m 0)^(s.load v))^2) / n -
         ((∑ v, (1-par B n m 0)^(s.load v)) / n)^2) := by
  unfold secondMoment drift
  simp_rw [ScorePre.change_eq false B hi, ScorePre.inc_false, fullProb, ite_eq_left hi,
    ← add_sub_assoc]
  exact ScorePre.affine_moment hn _ _ (fun v => (1-par B n m 0)^(s.load v))

end Quantum3SAT
