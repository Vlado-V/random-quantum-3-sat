/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs

/-!
# Uniform lower bounds for the tilted series

Only degrees two through eight are needed. After factoring out the cube
of the tilt, the quadratic term is bounded at the right endpoint and all
higher terms at the left endpoint.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

private theorem truncTwo_eight_le {D : ℕ} {z : ℝ} (hd : 10 ≤ D) (hz : 0 ≤ z) :
    (∑ j ∈ Icc 2 8, z ^ j / j.factorial) ≤ truncTwo D z := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
  intro j _ _
  positivity

theorem truncTwo_five_le {D : ℕ} (hD : 10 ≤ D) {z : ℝ} (hz : 2.14 ≤ z) :
    5 ≤ truncTwo D z := by
  refine le_trans ?_ (truncTwo_eight_le hD (by linarith : 0 ≤ z))
  calc
    5 ≤ ∑ j ∈ Icc 2 8, (2.14 : ℝ) ^ j / j.factorial := by
      rw [show Icc 2 8 = Ico 2 9 by decide, sum_Ico_eq_sum_range]
      norm_num [sum_range_succ, Nat.factorial]
    _ ≤ _ := sum_le_sum fun j _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hz j) (by positivity)

theorem alloc_tilt_ratio {D : ℕ} {z : ℝ} (hd : 10 ≤ D) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) :
    z ^ 3 ≤ 0.92 * (2 * truncTwo D z) := by
  have hz₀ : 0 ≤ z := by linarith
  let c : ℕ → ℝ := fun j => if j = 2 then 1 / 2.16 else 2.14 ^ (j-3)
  have hc : (1 : ℝ) ≤ 0.92 * (2 * (∑ j ∈ Icc 2 8, c j / j.factorial)) := by
    rw [show Icc 2 8 = Ico 2 9 by decide, sum_Ico_eq_sum_range]
    norm_num [c, sum_range_succ, Nat.factorial]
  have ht : z ^ 3 * (∑ j ∈ Icc 2 8, c j / j.factorial) ≤ truncTwo D z := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (truncTwo_eight_le hd hz₀)
    intro j hj
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hj' : j = 2
    · subst j
      simp only [c, ite_true]
      linarith [mul_le_mul_of_nonneg_left hz' (sq_nonneg z)]
    · simp only [c, ite_eq_right hj']
      have h3 : 3 ≤ j := by have := (mem_Icc.mp hj).1; omega
      calc
        _ ≤ z ^ 3 * z ^ (j-3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz _) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le h3]
  have hm := mul_le_mul_of_nonneg_left hc (pow_nonneg hz₀ 3)
  linarith

theorem truncTwo_cube_le {D : ℕ} (hD : 10 ≤ D) {z : ℝ} (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) :
    z ^ 3 / (2 * truncTwo D z) ≤ 0.92 := by
  have hf := truncTwo_five_le hD hz
  exact (div_le_iff₀ (by linarith : 0 < 2 * truncTwo D z)).mpr (alloc_tilt_ratio hD hz hz')

end Quantum3SAT
