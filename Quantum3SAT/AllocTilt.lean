/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocTiltBounds
public import Quantum3SAT.CoeffDefs

/-!
# Centering a truncated allocation law

We solve a polynomial equation for the tilt. At the left endpoint a finite
remainder bound controls all truncations at once. At the right endpoint
all terms after the initial evaluation are positive.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT
namespace Tilt

private noncomputable def moment (D : ℕ) (z : ℝ) :=
  ∑ j ∈ Icc 2 D, (j : ℝ) * (z ^ j / j.factorial)

private theorem moment_eq (D : ℕ) (z : ℝ) :
    ∑ j ∈ range (D+1), (j : ℝ) * coeffWeight D z j = moment D z := by
  unfold coeffWeight moment
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  congr 1
  ext j
  simp [and_comm]

private theorem centered (D : ℕ) (z y : ℝ) :
    moment D z - y * truncTwo D z =
    ∑ j ∈ Icc 2 D, ((j : ℝ) - y) * (z ^ j / j.factorial) := by
  simp only [moment, truncTwo, sub_mul, sum_sub_distrib, mul_sum]

/-- A majorant for the terms still to be added at the left endpoint. -/
private theorem left_remainder {D : ℕ} (hD : 10 ≤ D) :
    (∑ j ∈ Icc 2 D, ((j : ℝ) - 2.9997) * (2.14 ^ j / j.factorial)) +
      2 * (2.14 ^ (D+1) / D.factorial) ≤ 0 := by
  induction D, hD using Nat.le_induction with
  | base =>
    rw [show Icc 2 10 = Ico 2 11 by decide, sum_Ico_eq_sum_range]
    norm_num [sum_range_succ, Nat.factorial]
  | succ D hD ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ D+1)]
    let t : ℝ := 2.14 ^ (D+1) / (D+1).factorial
    have ht : 0 ≤ t := by unfold t; positivity
    have h₁ : (2.14 : ℝ) ^ (D+1) / D.factorial = ((D+1 : ℕ) : ℝ) * t := by
      unfold t
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    have h₂ : (2.14 : ℝ) ^ (D+1+1) / (D+1).factorial = 2.14 * t := by
      unfold t
      rw [pow_succ, mul_comm, mul_div_assoc]
    rw [h₁] at ih
    rw [h₂, show (2.14 : ℝ) ^ (D+1) / (D+1).factorial = t from rfl]
    have hD' : 10 ≤ (D : ℝ) := by exact_mod_cast hD
    have h : ((D+1 : ℕ) : ℝ) - 2.9997 + 2 * 2.14 ≤ 2 * ((D+1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith only [ih, mul_le_mul_of_nonneg_right h ht]

private theorem left {D : ℕ} (hD : 10 ≤ D) :
    moment D 2.14 ≤ 2.9997 * truncTwo D 2.14 := by
  rw [← sub_nonpos, centered]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (left_remainder hD)

private theorem right {D : ℕ} (hD : 10 ≤ D) :
    3 * truncTwo D 2.16 ≤ moment D 2.16 := by
  rw [← sub_nonneg, centered]
  induction D, hD using Nat.le_induction with
  | base =>
    rw [show Icc 2 10 = Ico 2 11 by decide, sum_Ico_eq_sum_range]
    norm_num [sum_range_succ, Nat.factorial]
  | succ D hD ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ D+1)]
    have h₁ : (3 : ℝ) ≤ ((D+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ D+1)
    exact add_nonneg ih (mul_nonneg (sub_nonneg.mpr h₁) (by positivity))

end Tilt

open Tilt in
/-- Choose the tilt so that the total expected load of the bins is exactly the
number of slots, with explicit bounds uniform over the near-critical regime. -/
theorem exists_alloc_tilt : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999*N ≤ 10000*M → M ≤ N →
    ∃ z : ℝ, 2.14 ≤ z ∧ z ≤ 2.16 ∧
      (N : ℝ) * (∑ j ∈ range (3*M+2+1), (j : ℝ) * coeffWeight (3*M+2) z j) =
        ((3*M : ℕ) : ℝ) * truncTwo (3*M+2) z := by
  filter_upwards [eventually_ge_atTop 3] with M hM
  intro N h₁ h₂
  let D := 3*M + 2
  have hd : 10 ≤ D := by unfold D; omega
  let p := fun z : ℝ => (N : ℝ) * moment D z - ((3*M : ℕ) : ℝ) * truncTwo D z
  have hc : Continuous p := by
    unfold p moment truncTwo
    fun_prop
  have hl : p 2.14 ≤ 0 := by
    have h : 9999 * (N : ℝ) ≤ 10000 * M := by exact_mod_cast h₁
    have h' : (N : ℝ) * 2.9997 ≤ ((3*M : ℕ) : ℝ) := by push_cast; linarith
    have hf : 0 ≤ truncTwo D 2.14 := le_trans (by norm_num) (truncTwo_five_le hd le_rfl)
    exact sub_nonpos.mpr (by
      exact le_trans (mul_le_mul_of_nonneg_left (left hd) (Nat.cast_nonneg N))
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h' hf))
  have hr : 0 ≤ p 2.16 := by
    have h : (M : ℝ) ≤ N := by exact_mod_cast h₂
    have h' : ((3*M : ℕ) : ℝ) ≤ (N : ℝ) * 3 := by push_cast; linarith
    have hf : 0 ≤ truncTwo D 2.16 := le_trans (by norm_num) (truncTwo_five_le hd (by norm_num))
    refine sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_right h' hf) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (right hd) (Nat.cast_nonneg N)
  obtain ⟨z, hz, hp⟩ := intermediate_value_Icc (by norm_num : (2.14 : ℝ) ≤ 2.16)
    hc.continuousOn ⟨hl, hr⟩
  refine ⟨z, hz.1, hz.2, ?_⟩
  rw [moment_eq]
  exact sub_eq_zero.mp hp

end Quantum3SAT
