/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocMeanTP

/-!
# The atom at the mean of a tilted sum

Take a finite nonnegative distribution of total weight `W` on `0,…,L`.
If its mean is an integer `t` and its Toeplitz kernel has nonnegative
two-by-two minors, its weight at `t` is at least `W / (L+1)^2`.
We apply this estimate to powers of the truncated exponential series.
-/

@[expose] public section

open Finset
namespace Quantum3SAT
namespace AllocationMoment

private theorem power_support {a : ℕ → ℝ} {D : ℕ} (ha : ∀ k, D < k → a k = 0)
    (n j : ℕ) (hj : n * D < j) : coeffPower a n j = 0 := by
  induction n generalizing j with
  | zero =>
    rw [coeffPower, ite_eq_right (by omega : j ≠ 0)]
  | succ n ih =>
    rw [coeffPower]
    rw [Nat.succ_mul] at hj
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : D < k
    · rw [ha k hk, zero_mul]
    · rw [ih (j-k) (by omega), mul_zero]

private theorem test_convolution {a : ℕ → ℝ} {D : ℕ} (ha : ∀ k, D < k → a k = 0)
    (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range ((n+1)*D+1), f j * coeffPower a (n+1) j =
      ∑ k ∈ range (D+1), a k * ∑ i ∈ range (n*D+1), f (k+i) * coeffPower a n i := by
  let L := (n+1)*D+1
  have hL : L = n*D+D+1 := by simp [L, Nat.succ_mul]
  calc
    _ = ∑ j ∈ range L, ∑ k ∈ range L, f j * (a k * kernel (coeffPower a n) k j) := by
      refine sum_congr rfl fun j hj => ?_
      have h := kernel_product a n 0 j L (mem_range.mp hj)
      simp only [kernel, Nat.zero_le, ite_eq_left, Nat.sub_zero] at h
      rw [h, mul_sum]
      rfl
    _ = ∑ k ∈ range (D+1), ∑ j ∈ range L, f j * (a k * kernel (coeffPower a n) k j) := by
      rw [sum_comm]
      symm
      refine sum_subset (range_mono (by omega : D+1 ≤ L)) fun k _ hk => ?_
      rw [mem_range] at hk
      simp [ha k (by omega)]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have he :
          ∑ j ∈ Ico k (k+n*D+1), f j * (a k * kernel (coeffPower a n) k j) =
          ∑ j ∈ range L, f j * (a k * kernel (coeffPower a n) k j) := by
        apply sum_subset
        · intro j hj
          simp only [mem_Ico, mem_range] at *
          omega
        · intro j _ hj
          rw [mem_Ico] at hj
          by_cases h : k ≤ j
          · simp [kernel, h, power_support ha n (j-k) (by omega)]
          · simp [kernel, h]
      rw [← he, sum_Ico_eq_sum_range, show k+n*D+1-k = n*D+1 by omega, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [kernel, ite_eq_left (by omega : k ≤ k+i), show k+i-k=i by omega, mul_left_comm]

private theorem power_moments {a : ℕ → ℝ} {D : ℕ} (ha : ∀ k, D < k → a k = 0)
    {N t : ℝ} (hm : N * (∑ j ∈ range (D+1), (j : ℝ) * a j) =
      t * ∑ j ∈ range (D+1), a j) (n : ℕ) :
    ∑ j ∈ range (n*D+1), coeffPower a n j = (∑ k ∈ range (D+1), a k) ^ n ∧
    N * (∑ j ∈ range (n*D+1), (j : ℝ) * coeffPower a n j) =
      (n : ℝ) * t * (∑ k ∈ range (D+1), a k) ^ n := by
  induction n with
  | zero => simp [coeffPower]
  | succ n ih =>
    obtain ⟨hs, he⟩ := ih
    constructor
    · have h := test_convolution ha n (fun _ => 1)
      simp only [one_mul, hs, ← sum_mul] at h
      rw [h, pow_succ']
    · rw [test_convolution ha n (fun j => (j : ℝ)), mul_sum]
      let s := ∑ k ∈ range (D+1), a k
      calc
        _ = ∑ k ∈ range (D+1),
            (N * ((k : ℝ) * a k) * s ^ n + a k * ((n : ℝ) * t * s ^ n)) := by
          refine sum_congr rfl fun k _ => ?_
          simp only [Nat.cast_add, add_mul, sum_add_distrib, ← mul_sum, hs]
          dsimp [s]
          rw [← he]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum, hm, ← sum_mul, pow_succ,
            Nat.cast_succ]
          dsimp [s]
          ring


private theorem atom_via_test {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {L t : ℕ} (f : ℕ → ℝ)
    (he : ∑ j ∈ range (L+1), f j * a j = ∑ j ∈ range (L+1), a j)
    (hf : ∀ j, j ≤ L → f j ≤ (L : ℝ)+1)
    (hs : ∀ j, j ≤ L → 0 < f j → a j ≤ a t) :
    ∑ j ∈ range (L+1), a j ≤ ((L : ℝ)+1)^2 * a t := by
  rw [← he]
  calc
    _ ≤ ∑ _j ∈ range (L+1), ((L : ℝ)+1) * a t := by
      refine sum_le_sum fun j hj => ?_
      have h : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rcases le_or_gt (f j) 0 with h' | h'
      · exact (mul_nonpos_of_nonpos_of_nonneg h' (ha j)).trans
          (mul_nonneg (by positivity) (ha t))
      · exact mul_le_mul (hf j h) (hs j h h') (ha j) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      pow_two, mul_assoc]

/-- Lower bound for a coefficient at an integer mean. On one side the mode
bounds all coefficients by the central coefficient. The affine function that
is one at the mean and nonpositive on the other side retains all the mass. -/
theorem central_bound {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hp : TP (kernel a))
    {L t : ℕ} (ht : t ≤ L) (hm : ∑ j ∈ range (L+1), (j : ℝ) * a j =
      (t : ℝ) * ∑ j ∈ range (L+1), a j) :
    ∑ j ∈ range (L+1), a j ≤ ((L : ℝ)+1)^2 * a t := by
  rcases hp.side_bound ha ht with h | h
  · refine atom_via_test ha (fun j => (j : ℝ)+1-t) ?_ ?_ ?_
    · simp only [sub_mul, add_mul, one_mul, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, hm]
      ring
    · intro j hj
      have hj' : (j : ℝ) ≤ L := by exact_mod_cast hj
      linarith [Nat.cast_nonneg (α := ℝ) t]
    · intro j hj hpos
      have h' : (t : ℝ) < j+1 := by linarith
      exact h j (Nat.lt_succ_iff.mp (by exact_mod_cast h')) hj
  · refine atom_via_test ha (fun j => (t : ℝ)+1-j) ?_ ?_ ?_
    · simp only [sub_mul, add_mul, one_mul, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, hm]
      ring
    · intro j _
      have ht' : (t : ℝ) ≤ L := by exact_mod_cast ht
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · intro j _ hpos
      have h' : (j : ℝ) < t+1 := by linarith
      exact h j (Nat.lt_succ_iff.mp (by exact_mod_cast h'))

end AllocationMoment

open AllocationMoment

/-- The coefficient selected by matching the mean of the tilted distribution
costs a factor of at most `(N D + 1)²` relative to its full generating sum. -/
theorem coeffPower_mean_lower {D N t : ℕ} {z : ℝ} (hz : 0 < z) (ht : t ≤ N * D)
    (hmean : (N : ℝ) * (∑ j ∈ range (D+1), (j : ℝ) * coeffWeight D z j) =
      (t : ℝ) * truncTwo D z) :
    truncTwo D z ^ N ≤ ((N : ℝ) * D + 1)^2 * coeffPower (coeffWeight D z) N t := by
  by_cases hn : N = 0
  · subst N
    have ht' : t = 0 := by omega
    simp [ht', coeffPower]
  rw [← coeffWeight_sum] at hmean ⊢
  have ha : ∀ j, D < j → coeffWeight D z j = 0 := by
    intro j hj
    simp [coeffWeight, show j ∉ Icc 2 D by simp [not_le.mpr hj]]
  obtain ⟨hs, he⟩ := power_moments ha hmean N
  rw [← hs] at he
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← hs, ← Nat.cast_mul]
  apply central_bound (fun _ => coeffPower_nonneg (fun _ => coeffWeight_nonneg hz.le))
    ((weight_tp D hz.le).coeffPower N) ht
  apply mul_left_cancel₀ hN
  rw [he, mul_assoc]

end Quantum3SAT
