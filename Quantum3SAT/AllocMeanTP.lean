/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoeffDefs

/-!
# Log-concavity of allocation coefficients

Represent a sequence by its upper triangular Toeplitz matrix. The inequalities
for balanced pairs of indices say precisely that all ordered two-by-two minors
are nonnegative. Matrix multiplication preserves this property, and realizes
convolution of sequences.
-/

@[expose] public section

open Finset
namespace Quantum3SAT
namespace AllocationMoment

/-- The Toeplitz kernel of a sequence supported on the natural numbers. -/
noncomputable def kernel (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then a (j - i) else 0

/-- All ordered minors of order two are nonnegative. -/
def TP (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃i i' j j' : ℕ⦄, i ≤ i' → j ≤ j' → A i j' * A i' j ≤ A i j * A i' j'

private theorem cross_sum (s : Finset ℕ) (a b c d : ℕ → ℝ) :
    (∑ k ∈ s, ∑ l ∈ s, (a k * b l - b k * a l) * (c k * d l - d k * c l)) =
      2 * ((∑ k ∈ s, a k * c k) * (∑ l ∈ s, b l * d l) -
        (∑ k ∈ s, a k * d k) * (∑ l ∈ s, b l * c l)) := by
  calc
    _ = ∑ k ∈ s, ∑ l ∈ s,
        ((a k * c k) * (b l * d l) - (a k * d k) * (b l * c l) -
          (b k * c k) * (a l * d l) + (b k * d k) * (a l * c l)) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      ring

private theorem minor_sum_nonneg {A B : ℕ → ℕ → ℝ} (hA : TP A) (hB : TP B)
    (s : Finset ℕ) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    (∑ k ∈ s, A i k * B k j') * (∑ k ∈ s, A i' k * B k j) ≤
      (∑ k ∈ s, A i k * B k j) * (∑ k ∈ s, A i' k * B k j') := by
  suffices h : 0 ≤ ∑ k ∈ s, ∑ l ∈ s, (A i k * A i' l - A i' k * A i l) *
      (B k j * B l j' - B k j' * B l j) by
    rw [cross_sum s (A i) (A i') (fun k => B k j) (fun k => B k j')] at h
    linarith
  refine sum_nonneg fun k _ => sum_nonneg fun l _ => ?_
  rcases le_total k l with h | h
  · apply mul_nonneg
    · rw [mul_comm (A i' k)]
      exact sub_nonneg.mpr (hA hi h)
    · exact sub_nonneg.mpr (hB h hj)
  · apply mul_nonneg_of_nonpos_of_nonpos
    · rw [mul_comm (A i' k)]
      exact sub_nonpos.mpr (hA hi h)
    · rw [mul_comm (B k j), mul_comm (B k j')]
      exact sub_nonpos.mpr (hB h hj)

theorem kernel_product (a : ℕ → ℝ) (n i j L : ℕ) (hj : j < L) :
    kernel (coeffPower a (n+1)) i j =
      ∑ k ∈ range L, kernel a i k * kernel (coeffPower a n) k j := by
  by_cases hij : i ≤ j
  · rw [kernel, ite_eq_left hij, coeffPower]
    suffices h : ∑ k ∈ Ico i (j+1), kernel a i k * kernel (coeffPower a n) k j =
        ∑ k ∈ range L, kernel a i k * kernel (coeffPower a n) k j by
      rw [← h, sum_Ico_eq_sum_range, show j+1-i = j-i+1 by omega]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [kernel, ite_eq_left (by omega : i ≤ i+k), kernel, ite_eq_left (by omega : i+k ≤ j),
        show i+k-i = k by omega, show j-(i+k) = j-i-k by omega]
    apply sum_subset
    · intro k hk
      simp only [mem_Ico, mem_range] at *
      omega
    · intro k _ hk
      rw [mem_Ico] at hk
      by_cases hi : i ≤ k
      · simp [kernel, show ¬ k ≤ j by omega]
      · rw [kernel, ite_eq_right hi, zero_mul]
  · rw [kernel, ite_eq_right hij]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hi : i ≤ k
    · simp [kernel, show ¬ k ≤ j by omega]
    · rw [kernel, ite_eq_right hi, zero_mul]

private theorem kernel_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (i j : ℕ) :
    0 ≤ kernel a i j := by
  unfold kernel
  split
  · apply ha
  · exact le_rfl

theorem TP.coeffPower {a : ℕ → ℝ} (h : TP (kernel a)) (n : ℕ) :
    TP (kernel (Quantum3SAT.coeffPower a n)) := by
  induction n with
  | zero =>
    intro i i' j j' hi hj
    have hn : ∀ t, 0 ≤ Quantum3SAT.coeffPower a 0 t := by
      intro t
      rw [Quantum3SAT.coeffPower]
      split <;> simp
    by_cases hcross : i' ≤ j
    · by_cases he : i = j'
      · have hi' : i' = i := by omega
        have hj' : j = j' := by omega
        rw [hi', hj']
      · rw [kernel, ite_eq_left (by omega : i ≤ j'), Quantum3SAT.coeffPower,
          ite_eq_right (by omega : ¬ j'-i = 0), zero_mul]
        exact mul_nonneg (kernel_nonneg hn _ _) (kernel_nonneg hn _ _)
    · rw [show kernel (Quantum3SAT.coeffPower a 0) i' j = 0 by simp [kernel, hcross], mul_zero]
      exact mul_nonneg (kernel_nonneg hn _ _) (kernel_nonneg hn _ _)
  | succ n ih =>
    intro i i' j j' hi hj
    rw [kernel_product a n i j' (j'+1) (by omega),
      kernel_product a n i' j (j'+1) (by omega),
      kernel_product a n i j (j'+1) (by omega),
      kernel_product a n i' j' (j'+1) (by omega)]
    exact minor_sum_nonneg h ih _ hi hj


private theorem weight_product {D x y : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : x ≤ y) (d : ℕ) :
    coeffWeight D z (y+d) * coeffWeight D z x ≤
      coeffWeight D z y * coeffWeight D z (x+d) := by
  by_cases hx : x ∈ Icc 2 D
  · by_cases hyd : y+d ∈ Icc 2 D
    · have hy : y ∈ Icc 2 D := by simp only [mem_Icc] at *; omega
      have hxd : x+d ∈ Icc 2 D := by simp only [mem_Icc] at *; omega
      simp only [coeffWeight, ite_eq_left hyd, ite_eq_left hx, ite_eq_left hy,
        ite_eq_left hxd, div_mul_div_comm, ← pow_add]
      rw [show y+d+x=y+(x+d) by omega]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hm : y.factorial * (x+d).factorial ≤ (y+d).factorial * x.factorial := by
        rw [← Nat.factorial_mul_ascFactorial, ← Nat.factorial_mul_ascFactorial,
          ← mul_assoc, mul_right_comm (y.factorial)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le d (Nat.succ_le_succ h)))
      exact_mod_cast hm
    · rw [show coeffWeight D z (y+d) = 0 by simp [coeffWeight, hyd], zero_mul]
      exact mul_nonneg (coeffWeight_nonneg hz) (coeffWeight_nonneg hz)
  · rw [show coeffWeight D z x = 0 by simp [coeffWeight, hx], mul_zero]
    exact mul_nonneg (coeffWeight_nonneg hz) (coeffWeight_nonneg hz)

/-- Truncated exponential weights have nonnegative ordered two-by-two minors. -/
theorem weight_tp (D : ℕ) {z : ℝ} (hz : 0 ≤ z) : TP (kernel (coeffWeight D z)) := by
  intro i i' j j' hi hj
  by_cases h : i' ≤ j
  · simp only [kernel, ite_eq_left (show i ≤ j' by omega), ite_eq_left (show i' ≤ j' by omega),
      ite_eq_left (show i ≤ j by omega), ite_eq_left h]
    simpa only [show j-i+(j'-j) = j'-i by omega, show j-i'+(j'-j) = j'-i' by omega] using
      weight_product (D := D) (x := j-i') (y := j-i) hz (by omega) (j'-j)
  · rw [show kernel (coeffWeight D z) i' j = 0 by simp [kernel, h], mul_zero]
    exact mul_nonneg (kernel_nonneg (fun _ => coeffWeight_nonneg hz) _ _)
      (kernel_nonneg (fun _ => coeffWeight_nonneg hz) _ _)

private theorem TP.balanced {a : ℕ → ℝ} (h : TP (kernel a))
    {i j t : ℕ} (hit : i ≤ t) (htj : t ≤ j) :
    a i * a j ≤ a t * a (i+j-t) := by
  have hh := h (Nat.zero_le (t-i)) htj
  rw [mul_comm (a i)]
  simpa only [kernel, ite_eq_left (show 0 ≤ j by omega), ite_eq_left (show 0 ≤ t by omega),
    ite_eq_left (show t-i ≤ t by omega), ite_eq_left (show t-i ≤ j by omega),
    Nat.sub_zero, show t-(t-i) = i by omega, show j-(t-i) = i+j-t by omega] using hh

/-- One of the two sides of a point is bounded by its value. The argument
pairs each point on the opposite side of the mode with the mode itself. -/
theorem TP.side_bound {a : ℕ → ℝ} (h : TP (kernel a)) (hn : ∀ j, 0 ≤ a j)
    {t L : ℕ} (ht : t ≤ L) :
    (∀ j, t ≤ j → j ≤ L → a j ≤ a t) ∨ (∀ j, j ≤ t → a j ≤ a t) := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (L+1)) a ⟨0, by simp⟩
  rw [mem_range] at hm
  by_cases hp : 0 < a m
  · rcases le_total m t with hmt | htm
    · left
      intro j htj hj
      apply le_of_mul_le_mul_left _ hp
      calc
        _ ≤ a t * a (m+j-t) := h.balanced hmt htj
        _ ≤ a t * a m := mul_le_mul_of_nonneg_left (hmax _ (mem_range.mpr (by omega))) (hn t)
        _ = _ := mul_comm _ _
    · right
      intro j hjt
      apply le_of_mul_le_mul_right _ hp
      exact (h.balanced hjt htm).trans (mul_le_mul_of_nonneg_left
        (hmax _ (mem_range.mpr (by omega))) (hn t))
  · right
    intro j hjt
    exact (hmax j (mem_range.mpr (by omega))).trans ((le_of_not_gt hp).trans (hn t))

end AllocationMoment
end Quantum3SAT
