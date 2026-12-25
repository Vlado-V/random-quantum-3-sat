/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.RatioEstimate
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Summing the obstruction counts

The index-three term is linear in `1/n`; the remaining terms together
are bounded by a constant times `1/n²`. The bounds are uniform for
every sample size at most `5 n / 4`.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n M j : ℕ}

private theorem scalar_bound (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (j : ℕ) :
    slotBound n M j ≤
    (((5/4 : ℝ)*n)^j / j.factorial) *
      ((n:ℝ)^(j-1) / (j-1).factorial) * ((3*j).factorial * (n:ℝ)^3) /
        (6^j * (997/1000 * (n:ℝ)^3)^j) := by
  have hn0 : 0 < n := by omega
  have hm : (M:ℝ) ≤ 5/4 * n := by
    linarith only [show 4 * (M : ℝ) ≤ 5*n by exact_mod_cast (show 4*M ≤ 5*n by omega)]
  unfold slotBound
  gcongr
  · exact (Nat.choose_le_pow_div j M).trans (by gcongr)
  · exact Nat.choose_le_pow_div _ _
  · exact SlotRatio.falling_lower hn

theorem slotBound_three_le (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) :
    slotBound n M 3 ≤ 300 / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (scalar_bound hn hM 3).trans
  norm_num [Nat.factorial]
  field_simp
  norm_num

theorem slotBound_four_le (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) :
    slotBound n M 4 ≤ 7000 / (n:ℝ)^2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (scalar_bound hn hM 4).trans
  norm_num [Nat.factorial]
  field_simp
  norm_num

/-- Geometric summation, expressed as a telescoping sum to include the
vanishing terms beyond the admissible sizes. -/
theorem slotBound_geometric (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (hj : 1 ≤ j) (D : ℕ) :
    ∑ i ∈ Icc j D, slotBound n M i ≤ 25 * slotBound n M j := by
  rcases le_or_gt j D with h | h
  · calc
      _ ≤ ∑ i ∈ Icc j D, -25 * (slotBound n M (i+1) - slotBound n M i) := by
        refine sum_le_sum fun i hi => ?_
        linarith only [slotBound_step hn hM (hj.trans (mem_Icc.mp hi).1)]
      _ = -25 * (slotBound n M (D+1) - slotBound n M j) := by
        rw [← mul_sum, sum_Icc_sub h]
      _ ≤ _ := by linarith only [slotBound_nonneg n M (D+1)]
  · rw [Icc_eq_empty_of_lt h, sum_empty]
    exact mul_nonneg (by norm_num) (slotBound_nonneg ..)

/-- Uniform finite bound for the total first moment. -/
theorem slotBound_sum_le (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (D : ℕ) :
    ∑ j ∈ Icc 3 D, slotBound n M j ≤ 7500 / n := by
  refine (slotBound_geometric hn hM (by decide : 1 ≤ 3) D).trans ?_
  exact (mul_le_mul_of_nonneg_left (slotBound_three_le hn hM) (by norm_num : (0:ℝ) ≤ 25)).trans_eq
    (by ring)

/-- Excluding the three-clause events improves the order by an extra factor of `n`. -/
theorem slotBound_tail_le (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (D : ℕ) :
    ∑ j ∈ Icc 4 D, slotBound n M j ≤ 175000 / (n:ℝ)^2 := by
  refine (slotBound_geometric hn hM (by decide : 1 ≤ 4) D).trans ?_
  exact (mul_le_mul_of_nonneg_left (slotBound_four_le hn hM) (by norm_num : (0:ℝ) ≤ 25)).trans_eq
    (by ring)

end Quantum3SAT
