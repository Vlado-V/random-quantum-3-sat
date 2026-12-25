/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreTaylorPow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The backward peeling observables

Multiplying the derivative in the thinning parameter by the parameter
itself gives precisely the load times its discrete decrement. Both scores
have uniformly bounded curvature in the required interval.
-/

@[expose] public section
namespace Quantum3SAT

private theorem score_residual (heavy : Bool) {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5)
    (j : ℕ) :
    |score heavy b 0 j - (b * j - if heavy then 0 else 1)| ≤ 1.5 := by
  cases heavy
  · simpa [score] using (score_pow_bound hb hb' j).trans (by norm_num : (1 : ℝ) ≤ 1.5)
  · have hh := mul_le_mul_of_nonneg_left (score_pow_one hb hb' j) (by linarith : 0 ≤ b)
    simpa [score, mul_assoc, abs_of_pos (by linarith : 0 < b)] using
      hh.trans (by simpa using hb')

theorem score_decrement_le (heavy : Bool) {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (j : ℕ) :
    |score heavy b 0 j - score heavy b 0 (j-1)| ≤ 5 := by
  have h := abs_le.mp (score_residual heavy hb hb' j)
  have h' := abs_le.mp (score_residual heavy hb hb' (j-1))
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ] at *
    rw [abs_le]
    constructor <;> linarith

namespace ScoreCalc

noncomputable def slope (heavy : Bool) (j : ℕ) (b : ℝ) : ℝ :=
  j - (j : ℝ) * (1-b)^(j-1) +
    if heavy then b * (j : ℝ) * (j-1 : ℕ) * (1-b)^(j-2) else 0

noncomputable def curvature (heavy : Bool) (j : ℕ) (b : ℝ) : ℝ :=
  let q := (j : ℝ) * (j-1 : ℕ) * (1-b)^(j-2)
  if heavy then 2*q - b * ((j : ℝ) * (j-1 : ℕ) * (j-2 : ℕ) * (1-b)^(j-3)) else q

theorem slope_eq (heavy : Bool) (j : ℕ) (b : ℝ) :
    b * slope heavy j b = (j : ℝ) * (score heavy b 0 j - score heavy b 0 (j-1)) := by
  match j with
  | 0 => simp [slope]
  | 1 => cases heavy <;> simp [score, slope]
  | j+2 =>
    cases heavy <;> simp [slope, score, Nat.cast_succ, pow_succ] <;> ring

theorem hasDeriv_score (heavy : Bool) (j : ℕ) (b : ℝ) :
    HasDerivAt (fun t => score heavy t 0 j) (slope heavy j b) b := by
  have h := hasDerivAt_id' b
  have h' := h.const_sub (1 : ℝ)
  cases heavy
  · simp only [score, slope, Bool.false_eq_true, ↓reduceIte, add_zero, neg_zero, Real.exp_zero,
      one_mul]
    refine ((((h.mul_const (j : ℝ)).sub_const (1 : ℝ)).add (h'.pow j))).congr_deriv ?_
    ring
  · simp only [score, slope, ↓reduceIte, add_zero, neg_zero, Real.exp_zero, one_mul,
      zero_mul, zero_add]
    refine ((h.mul_const (j : ℝ)).sub ((h.mul_const (j : ℝ)).mul (h'.pow (j-1)))).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.sub_sub]
    ring

theorem hasDeriv_slope (heavy : Bool) (j : ℕ) (b : ℝ) :
    HasDerivAt (fun t => slope heavy j t) (curvature heavy j b) b := by
  have h := hasDerivAt_id' b
  have h' := h.const_sub (1 : ℝ)
  have hp := ((h'.pow (j-1)).const_mul (j : ℝ)).const_sub (j : ℝ)
  cases heavy
  · simp only [slope, curvature, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine hp.congr_deriv ?_
    simp only [Nat.sub_sub]
    ring
  · simp only [slope, curvature, ↓reduceIte]
    refine (hp.add (((h.mul_const (j : ℝ)).mul_const ((j-1 : ℕ) : ℝ)).mul
      (h'.pow (j-2)))).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.sub_sub]
    ring

theorem curvature_bound (heavy : Bool) (j : ℕ) {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) :
    |curvature heavy j b| ≤ 128 := by
  have h₁ : ((j-1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
  have h₂ : ((j-2 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 2
  have hq : |(j : ℝ) * (j-1 : ℕ) * (1-b)^(j-2)| ≤ 8 := by
    apply le_trans _ (score_pow_two hb hb' j)
    rw [abs_mul, abs_mul ((j : ℝ)^2), abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)^2),
      abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * (j-1 : ℕ)), pow_two]
    gcongr
  have hr : |(j : ℝ) * (j-1 : ℕ) * (j-2 : ℕ) * (1-b)^(j-3)| ≤ 64 := by
    apply le_trans _ (score_pow_three hb hb' j)
    rw [abs_mul, abs_mul ((j : ℝ)^3), abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)^3),
      abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * (j-1 : ℕ) * (j-2 : ℕ)), pow_succ, pow_two]
    gcongr
  cases heavy
  · simpa [curvature] using hq.trans (by norm_num : (8 : ℝ) ≤ 128)
  · simp only [curvature, ↓reduceIte]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul b, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : 0 < b)]
    have hh := mul_le_mul hb' hr (abs_nonneg _) (by norm_num)
    linarith


end ScoreCalc

open ScoreCalc

/-- First-order expansion about the new parameter, in terms of a load
decrement at that parameter. The error is independent of the bin load. -/
theorem score_taylor_b (heavy : Bool) {b b' : ℝ}
    (hb : 0.5 ≤ b) (hb₁ : b ≤ 1.5) (hb' : 0.5 ≤ b') (hb'₁ : b' ≤ 1.5) (j : ℕ) :
    |score heavy b' 0 j - score heavy b 0 j -
      (b'-b) * ((j : ℝ) * (score heavy b' 0 j - score heavy b' 0 (j-1)) / b')| ≤
      128 * (b'-b)^2 := by
  have hc := convex_uIcc (𝕜 := ℝ) b' b
  have hi : Set.uIcc b' b ⊆ Set.Icc (0.5 : ℝ) 1.5 :=
    Set.uIcc_subset_Icc ⟨hb', hb'₁⟩ ⟨hb, hb₁⟩
  have h₂ : ∀ x ∈ Set.uIcc b' b, ‖curvature heavy j x‖ ≤ 128 := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact curvature_bound heavy j (hi hx).1 (hi hx).2
  have h₁ : ∀ x ∈ Set.uIcc b' b, ‖slope heavy j x - slope heavy j b'‖ ≤ 128 * ‖b'-b‖ := by
    intro x hx
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDeriv_slope heavy j y).hasDerivWithinAt) h₂ Set.left_mem_uIcc hx
    apply h.trans
    rw [norm_sub_rev b' b]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment ((segment_eq_uIcc b' b).symm ▸ hx)) (by norm_num)
  have hf : ∀ x ∈ Set.uIcc b' b,
      HasDerivWithinAt (fun t => score heavy t 0 j - (t-b) * slope heavy j b')
        (slope heavy j x - slope heavy j b') (Set.uIcc b' b) x := by
    intro x _
    refine HasDerivAt.hasDerivWithinAt ?_
    refine ((hasDeriv_score heavy j x).sub
      (((hasDerivAt_id' x).sub_const b).mul_const (slope heavy j b'))).congr_deriv ?_
    rw [one_mul]
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hf h₁
    Set.right_mem_uIcc Set.left_mem_uIcc
  simp only [sub_self, zero_mul, sub_zero, Real.norm_eq_abs] at h
  rw [mul_assoc, ← pow_two, sq_abs, sub_right_comm] at h
  rw [← slope_eq, mul_div_cancel_left₀ _ (by linarith : b' ≠ 0)]
  exact h

end Quantum3SAT
