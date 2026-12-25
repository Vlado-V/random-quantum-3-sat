/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScorePreMoment
public import Quantum3SAT.ScoreTaylorPow

/-!
# Uniform one-bin estimates for the throw phase

As a function of the remaining mean, each score is affine plus an affine
function times a decaying exponential. We expand only the exponential. This
makes the quadratic error uniform in the load and in every nonnegative mean.
-/

@[expose] public section
namespace Quantum3SAT.ScorePre

private noncomputable def tailTerm (heavy : Bool) (b c : ℝ) (j : ℕ) : ℝ :=
  if heavy then -(Real.exp (-c) * c * (1-b)^j +
      Real.exp (-c) * b * ((j : ℝ) * (1-b)^(j-1)))
  else Real.exp (-c) * (1-b)^j

private noncomputable def slopeTerm (heavy : Bool) (b c : ℝ) (j : ℕ) : ℝ :=
  if heavy then -(Real.exp (-c) * (1-b)^j) else 0

private theorem inc_formula (heavy : Bool) (b c : ℝ) (j : ℕ) :
    inc heavy b c j = b * (1 + slopeTerm heavy b c j - tailTerm heavy b c j) := by
  cases heavy <;> cases j <;> simp [inc, score, slopeTerm, tailTerm, pow_succ] <;> ring

private theorem shift_formula (heavy : Bool) (b c t : ℝ) (j : ℕ) :
    score heavy b (c+t) j = score heavy b c j + t +
      Real.exp (-t) * (tailTerm heavy b c j + t * slopeTerm heavy b c j) -
      tailTerm heavy b c j := by
  cases heavy <;> simp [score, slopeTerm, tailTerm, Real.exp_add] <;> ring

variable {b c : ℝ}

private theorem exp_abs (hc : 0 ≤ c) : |Real.exp (-c)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr hc

private theorem tail_bound (heavy : Bool) (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (hc : 0 ≤ c) (j : ℕ) :
    |tailTerm heavy b c j| ≤ 3 := by
  have he := exp_abs hc
  have hp := score_pow_bound hb hb' j
  cases heavy
  · simp only [tailTerm, Bool.false_eq_true, ↓reduceIte, abs_mul]
    exact (mul_le_mul he hp (abs_nonneg _) zero_le_one).trans (by norm_num)
  · have hec : |Real.exp (-c) * c| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp c]
    have heb : |Real.exp (-c) * b| ≤ 1.5 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ b)]
      exact (mul_le_mul he hb' (by linarith) zero_le_one).trans (by norm_num)
    simp only [tailTerm, ↓reduceIte, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (Real.exp (-c) * b)]
    exact (add_le_add (mul_le_mul hec hp (abs_nonneg _) zero_le_one)
      (mul_le_mul heb (score_pow_one hb hb' j) (abs_nonneg _) (by norm_num))).trans
        (by norm_num)

private theorem slope_bound (heavy : Bool) (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (hc : 0 ≤ c) (j : ℕ) :
    |slopeTerm heavy b c j| ≤ 1 := by
  cases heavy
  · simp [slopeTerm]
  · simp only [slopeTerm, ↓reduceIte, abs_neg, abs_mul]
    exact (mul_le_mul (exp_abs hc) (score_pow_bound hb hb' j) (abs_nonneg _) zero_le_one).trans
      (by norm_num)

/-- Increment from adding a ball, uniformly over all loads. -/
theorem inc_le (heavy : Bool) (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (hc : 0 ≤ c) (j : ℕ) :
    |inc heavy b c j| ≤ 8 := by
  rw [inc_formula, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b)]
  have h : |1 + slopeTerm heavy b c j - tailTerm heavy b c j| ≤ 5 := by
    refine (abs_sub _ _).trans ?_
    have hs := (abs_add_le (1 : ℝ) (slopeTerm heavy b c j)).trans
      (add_le_add (le_refl _) (slope_bound heavy hb hb' hc j))
    exact (add_le_add hs (tail_bound heavy hb hb' hc j)).trans (by norm_num)
  exact (mul_le_mul hb' h (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem exp_remainder {x y t : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(1 - Real.exp (-t) - t) * x + t * (1 - Real.exp (-t)) * y| ≤ 5 * t^2 := by
  have ht₁ : |-t| ≤ 1 := by rwa [abs_neg, abs_of_nonneg ht]
  have h₂ : |1 - Real.exp (-t) - t| ≤ t^2 := by
    rw [show 1 - Real.exp (-t) - t = -(Real.exp (-t) - 1 - -t) by ring, abs_neg]
    simpa using Real.abs_exp_sub_one_sub_id_le ht₁
  have h₁ : |1 - Real.exp (-t)| ≤ 2*t := by
    rw [abs_sub_comm]
    simpa [abs_of_nonneg ht] using Real.abs_exp_sub_one_le ht₁
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul _ y, abs_mul t, abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul h₂ hx (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ ht) hy (abs_nonneg _) (by positivity))).trans
      (le_of_eq (by ring))

/-- Cancellation between a small shift of the remaining mean and a uniform
random raise leaves a quadratic error for each bin. -/
theorem residual_le (heavy : Bool) (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (hc : 0 ≤ c)
    {N : ℝ} (hN : 10 ≤ N) (j : ℕ) :
    |score heavy b c j - score heavy b (c + b/N) j + inc heavy b c j / N| ≤ 12 / N^2 := by
  have hn : 0 < N := by linarith
  have ht : 0 ≤ b/N := div_nonneg (by linarith) hn.le
  have ht' : b/N ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  refine le_trans ?_ (show 5 * (b/N)^2 ≤ 12 / N^2 by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))
  rw [shift_formula, inc_formula]
  convert exp_remainder (tail_bound heavy hb hb' hc j) (slope_bound heavy hb hb' hc j)
    ht ht' using 2
  ring

end Quantum3SAT.ScorePre
