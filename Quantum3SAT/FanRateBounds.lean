/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# First-order estimate for three specified clauses

After cancellation, the two sampling laws differ only in two factors
of the denominator. Each of these lies between `n³ - 4n²` and `n³`.
Keeping the error in `n⁴ p` explicit gives a uniform bound after summing
over all choices of three rows.
-/

@[expose] public section
namespace Quantum3SAT

variable {n m : ℕ}

private theorem cast_desc_three (k : ℕ) :
    (k.descFactorial 3 : ℝ) = k * (k - 1 : ℝ) * (k - 2 : ℝ) := by
  rw [show 3 = 2 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_descFactorial_two]
  by_cases h : 2 ≤ k
  · rw [Nat.cast_sub h]
    push_cast
    ring
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> norm_num

theorem fan_six_choose_three (k : ℕ) :
    6 * (k.choose 3 : ℝ) = k * (k - 1 : ℝ) * (k - 2 : ℝ) := by
  rw [← cast_desc_three, Nat.descFactorial_eq_factorial_mul_choose]
  norm_num [Nat.factorial]

private theorem fan_numerator (hn : 1000 ≤ n) :
    (n.choose 2 : ℝ) * (n - 2).descFactorial 3 =
      3 * (n.choose 3 : ℝ) * (n - 3 : ℝ) * (n - 4 : ℝ) := by
  rw [Nat.cast_choose_two, cast_desc_three, Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  linear_combination -((n - 3 : ℝ) * (n - 4 : ℝ) / 2) * fan_six_choose_three n

private theorem fan_denom_range (hn : 1000 ≤ n) {i : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 2) :
    (n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 ≤ 6 * ((n.choose 3 : ℝ) - i) ∧
    6 * ((n.choose 3 : ℝ) - i) ≤ (n : ℝ) ^ 3 := by
  have h : 1000 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [mul_sub, fan_six_choose_three]
  constructor <;> nlinarith

private theorem fan_approx {x u v : ℝ} (hx : 1000 ≤ x)
    (hu : x ^ 3 - 4 * x ^ 2 ≤ u ∧ u ≤ x ^ 3)
    (hv : x ^ 3 - 4 * x ^ 2 ≤ v ∧ v ≤ x ^ 3) :
    |108 * (x - 3) * (x - 4) / (u * v) * x ^ 4 - 108| ≤ 4000 / x := by
  have hx' : 0 < x := by linarith
  have h₀ : 0 < x ^ 3 - 4 * x ^ 2 := by
    rw [show x ^ 3 - 4 * x ^ 2 = x ^ 2 * (x - 4) by ring]
    exact mul_pos (by positivity) (by linarith)
  have hu' := h₀.trans_le hu.1
  have hv' := h₀.trans_le hv.1
  have h₁ : x ^ 6 - 8 * x ^ 5 ≤ u * v :=
    le_trans (by nlinarith only [show 0 ≤ x ^ 4 by positivity])
      (mul_le_mul hu.1 hv.1 h₀.le hu'.le)
  have h₂ : u * v ≤ x ^ 6 := by
    rw [show x ^ 6 = x ^ 3 * x ^ 3 by ring]
    gcongr <;> first | exact hu.2 | exact hv.2
  have h₃ : x ^ 6 / 4 ≤ u * v := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ 5 by positivity)
    nlinarith only [h₁, hh, show 0 ≤ x ^ 5 by positivity]
  have herr : |(x - 3) * (x - 4) * x ^ 4 - u * v| ≤ 8 * x ^ 5 := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ 4 by positivity)
    rw [abs_le]
    constructor <;> nlinarith only [h₁, h₂, hh, show 0 ≤ x ^ 4 by positivity,
      show 0 ≤ x ^ 5 by positivity]
  have he : 108 * (x - 3) * (x - 4) / (u * v) * x ^ 4 - 108 =
      108 * ((x - 3) * (x - 4) * x ^ 4 - u * v) / (u * v) := by
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 108),
    abs_of_pos (mul_pos hu' hv'), div_le_div_iff₀ (mul_pos hu' hv') hx']
  calc
    _ ≤ 108 * (8 * x ^ 5) * x := by gcongr
    _ ≤ 4000 * (x ^ 6 / 4) := by nlinarith only [show 0 ≤ x ^ 6 by positivity]
    _ ≤ 4000 * (u * v) := by gcongr

theorem fan_iid_approx (hn : 1000 ≤ n) :
    |(n.choose 2 : ℝ) * (n - 2).descFactorial 3 / (n.choose 3 : ℝ) ^ 3 *
      (n : ℝ) ^ 4 - 108| ≤ 4000 / (n : ℝ) := by
  have hp : 0 < (n.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd := fan_denom_range hn (i := 0) le_rfl (by norm_num)
  rw [sub_zero] at hd
  rw [fan_numerator hn]
  convert! fan_approx (x := (n : ℝ)) (by exact_mod_cast hn) hd hd using 4
  field_simp
  ring

theorem fan_distinct_approx (hn : 1000 ≤ n) :
    |(n.choose 2 : ℝ) * (n - 2).descFactorial 3 / ((n.choose 3).descFactorial 3 : ℝ) *
      (n : ℝ) ^ 4 - 108| ≤ 4000 / (n : ℝ) := by
  have h₁ := fan_denom_range hn (i := 1) (by norm_num) (by norm_num)
  have h₂ := fan_denom_range hn (i := 2) (by norm_num) le_rfl
  have hp : 2 < (n.choose 3 : ℝ) := by
    have h : 1000 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [h₂.1, mul_le_mul_of_nonneg_right h (sq_nonneg (n : ℝ))]
  have hp' : 0 < (n.choose 3 : ℝ) - 1 := by linarith
  have hp'' : 0 < (n.choose 3 : ℝ) - 2 := by linarith
  have hp₀ : 0 < (n.choose 3 : ℝ) := by linarith
  rw [fan_numerator hn, cast_desc_three]
  convert! fan_approx (x := (n : ℝ)) (by exact_mod_cast hn) h₁ h₂ using 4
  field_simp
  ring

end Quantum3SAT
