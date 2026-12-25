/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorTaylorMoments

/-!
# One-sided Taylor estimate for the even-color projection

For `0 ≤ u ≤ 1`, the quadratic Taylor polynomial of `u^k` at one
is an upper bound. Its error has the right sign term by term, so
the estimate is uniform in the truncation degree.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {u z : ℝ}

theorem xor_taylor_pow (k : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u ^ k ≤ 1 - (k : ℝ) * (1 - u) + (k : ℝ) * ((k : ℝ) - 1) * ((1 - u) ^ 2 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | k
      · norm_num
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by norm_cast; omega))
    have he := mul_nonneg hk (pow_nonneg (sub_nonneg.mpr hu') 3)
    rw [pow_succ, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih hu, he]

private theorem xor_taylor_slot {D j : ℕ} (hz : 0 ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    coeffWeight D (z * u) j ≤ u ^ 2 *
      (coeffWeight D z j - ((j : ℝ) * coeffWeight D z j - 2 * coeffWeight D z j) * (1 - u) +
        ((j : ℝ) - 2) * ((j : ℝ) - 3) * coeffWeight D z j * ((1 - u) ^ 2 / 2)) := by
  by_cases hj : j ∈ Icc 2 D
  · have hj' := (mem_Icc.mp hj).1
    have ht := xor_taylor_pow (j-2) hu hu'
    rw [Nat.cast_sub hj', Nat.cast_ofNat] at ht
    have h : coeffWeight D (z*u) j = u^2 * u^(j-2) * coeffWeight D z j := by
      simp only [coeffWeight, ite_eq_left hj, mul_pow, ← pow_add, Nat.add_sub_of_le hj']
      ring
    rw [h, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_right ht (coeffWeight_nonneg hz)) (le_of_eq (by ring))
  · simp [coeffWeight, hj]

theorem xor_taylor {M N : ℕ} {z u : ℝ}
    (hM : 10 ≤ M) (hMN : 9999999 * N ≤ 10000000 * M) (hN : M ≤ N)
    (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) (ht : balancedTilt M N z) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    truncTwo (3*M+2) (z*u) / truncTwo (3*M+2) z ≤
      u^2 * (1 - (1 - 0.0000003) * (1-u) + 0.71 * (1-u)^2) := by
  have hT : 0 < truncTwo (3*M+2) z :=
    lt_of_lt_of_le (by norm_num) (truncTwo_five_le (by omega) hz)
  have h₁ := mul_le_mul_of_nonneg_right (xor_first_moment hM hMN hN hz ht)
    (sub_nonneg.mpr hu')
  have h₂ := mul_le_mul_of_nonneg_right (xor_shifted_moment hM hMN hN hz hz' ht)
    (show 0 ≤ (1-u) ^ 2 / 2 by positivity)
  rw [div_le_iff₀ hT, ← coeffWeight_sum (3*M+2) (z*u)]
  refine le_trans (sum_le_sum fun _ _ => xor_taylor_slot (by linarith : 0 ≤ z) hu hu') ?_
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
    ← mul_sum, coeffWeight_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [h₁, h₂]

end Quantum3SAT
