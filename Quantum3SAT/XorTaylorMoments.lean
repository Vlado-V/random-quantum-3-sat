/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Quantum3SAT.AllocTiltBounds

/-!
# Factorial moments of the truncated allocation law

The first moment is fixed by the balance equation. Shifting the second
factorial moment down by one index leaves a single exceptional term
of weight `z²` at load two. The discarded upper endpoint is nonnegative.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {D M N : ℕ} {z : ℝ}

theorem xor_first_moment (hM : 10 ≤ M) (hMN : 9999999 * N ≤ 10000000 * M)
    (hN : M ≤ N) (hz : 2.14 ≤ z) (ht : balancedTilt M N z) :
    (3 - 0.0000003) * truncTwo (3*M+2) z ≤
      ∑ j ∈ range (3*M+2+1), (j : ℝ) * coeffWeight (3*M+2) z j := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h : 9999999 * (N : ℝ) ≤ 10000000 * M := by exact_mod_cast hMN
  have h' : (N : ℝ) * (3 - 0.0000003) ≤ ((3*M : ℕ) : ℝ) := by push_cast; linarith
  have hT : 0 ≤ truncTwo (3*M+2) z :=
    le_trans (by norm_num) (truncTwo_five_le (by omega) hz)
  apply le_of_mul_le_mul_left _ hpos
  unfold balancedTilt at ht
  rw [ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' hT

private theorem xor_shift_term (hD : 2 ≤ D) {j : ℕ} (hj : j < D) :
    ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * coeffWeight D z (j+1) =
      z * ((j : ℝ) * coeffWeight D z j) + if j = 1 then z^2 else 0 := by
  by_cases hj' : 2 ≤ j
  · have ha : j ∈ Icc 2 D := mem_Icc.mpr ⟨hj', hj.le⟩
    have hb : j+1 ∈ Icc 2 D := mem_Icc.mpr ⟨by omega, hj⟩
    have hc : j ≠ 1 := by omega
    simp only [coeffWeight, ite_eq_left ha, ite_eq_left hb, ite_eq_right hc, add_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> norm_num [coeffWeight, hD, Nat.factorial]
  ring

theorem xor_factorial_moment (hD : 2 ≤ D) (hz : 0 ≤ z) :
    (∑ j ∈ range (D+1), (j : ℝ) * ((j : ℝ) - 1) * coeffWeight D z j) ≤
      z^2 + z * ∑ j ∈ range (D+1), (j : ℝ) * coeffWeight D z j := by
  have he : (∑ j ∈ range D,
      ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * coeffWeight D z (j+1)) =
      z * (∑ j ∈ range D, (j : ℝ) * coeffWeight D z j) + z^2 := by
    rw [← show (∑ j ∈ range D, if j = 1 then z^2 else 0) = z^2 by
      simp [show 1 < D by omega], mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ hj => xor_shift_term hD (mem_range.mp hj)
  rw [sum_range_succ', he]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [add_comm, sum_range_succ]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (coeffWeight_nonneg hz))) hz) _

private theorem xor_shifted_bound (hD : 10 ≤ D) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16)
    (hmean : (3 - 0.0000003) * truncTwo D z ≤
      ∑ j ∈ range (D+1), (j : ℝ) * coeffWeight D z j) :
    (∑ j ∈ range (D+1), ((j : ℝ) - 2) * ((j : ℝ) - 3) * coeffWeight D z j) ≤
      1.42 * truncTwo D z := by
  have h₀ : 0 ≤ z := by linarith
  have hT := truncTwo_five_le hD hz
  have hz₂ : z ^ 2 ≤ 0.934 * truncTwo D z := by
    linarith [pow_le_pow_left₀ h₀ hz' 2]
  have hf := xor_factorial_moment (show 2 ≤ D by omega) h₀
  have hμ := mul_le_mul (show 1.84 ≤ 4 - z by linarith) hmean
    (by linarith) (by linarith)
  calc
    _ = (∑ j ∈ range (D+1), (j : ℝ) * ((j : ℝ) - 1) * coeffWeight D z j) -
        4 * (∑ j ∈ range (D+1), (j : ℝ) * coeffWeight D z j) + 6 * truncTwo D z := by
      rw [← coeffWeight_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 1.42 * truncTwo D z := by linarith

theorem xor_shifted_moment (hM : 10 ≤ M) (hMN : 9999999 * N ≤ 10000000 * M)
    (hN : M ≤ N) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) (ht : balancedTilt M N z) :
    (∑ j ∈ range (3*M+2+1),
      ((j : ℝ) - 2) * ((j : ℝ) - 3) * coeffWeight (3*M+2) z j) ≤
      1.42 * truncTwo (3*M+2) z :=
  xor_shifted_bound (by omega) hz hz' (xor_first_moment hM hMN hN hz ht)

end Quantum3SAT
