/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Summing the two-choice obstruction bound below density one half

A witness with `k` rows uses `k - 1` bins. After counting the pairs of slots
in these bins, the central binomial coefficient bounds the factorial ratio.
The resulting geometric series with a cubic weight converges for `2a < 1`.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

private lemma pair_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    ((2*k).factorial : ℝ) ≤ 2^(2*k) * k.factorial * ((k:ℝ) * (k-1).factorial) := by
  have h : (2*k).factorial ≤ 2^(2*k) * k.factorial * (k * (k-1).factorial) := by
    rw [Nat.mul_factorial_pred (by omega : k ≠ 0), two_mul,
      ← Nat.add_choose_mul_factorial_mul_factorial k k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast h

/-- For a prescribed number of rows, the union bound is at most a cubic times a geometric term. -/
theorem pair_term_le {n m k : ℕ} {a : ℝ} (hn : 0 < n) (hm : (m:ℝ) ≤ a*n)
    (hk : 1 ≤ k) :
    (m.choose k : ℝ) * n.choose (k-1) *
        (((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k))) ≤
      2 * ((k:ℝ)^3 * (2*a)^k) / n := by
  have hm' := (Nat.choose_le_pow_div (α := ℝ) k m).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hm k) (by positivity))
  have hn' := Nat.choose_le_pow_div (α := ℝ) (k-1) n
  have hk' : ((k-1:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hp (x : ℝ) : x^(2*k) = x^(k-1) * x * x^k := by
    rw [← pow_succ, Nat.sub_add_cancel hk, ← pow_add, two_mul]
  have hf : (0:ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hg : (0:ℝ) < (k-1).factorial := Nat.cast_pos.mpr (k-1).factorial_pos
  calc
    _ ≤ (a*n)^k / k.factorial * ((n:ℝ)^(k-1) / (k-1).factorial) *
        ((2^(2*k) * k.factorial * ((k:ℝ) * (k-1).factorial)) * (k:ℝ)^2 /
          (2^(k-1) * (n:ℝ)^(2*k))) := by
      have hmn := (Nat.cast_nonneg m).trans hm
      have hfac := pair_factorial_le hk
      gcongr
    _ = _ := by
      rw [hp 2, hp n, mul_pow, mul_pow]
      field_simp

private lemma pair_series_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∑' k : ℕ, 2 * ((k:ℝ)^3 * r^k) ≤ 12 / (1-r)^4 := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  have hd : 0 < 1-r := sub_pos.mpr hr₁
  calc
    _ = 2 * (r * (1+4*r+r^2)) / (1-r)^4 := by
      rw [tsum_mul_left, tsum_pow_mul_geometric_of_norm_lt_one 3 hr]
      norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial]
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs : r^2 ≤ 1 := pow_le_one₀ hr₀ hr₁.le
      have h : 1+4*r+r^2 ≤ 6 := by linarith
      calc
        _ ≤ (2:ℝ) * (1 * 6) := by gcongr
        _ = _ := by norm_num

/-- Evaluate the cubic geometric bound uniformly up to the given density. -/
theorem pairBound_explicit {a : ℝ} {n m : ℕ} (ha : 0 ≤ a) (ha' : a < 1/2)
    (hn : 0 < n) (hm : (m:ℝ) ≤ a*n) :
    ∑ k ∈ Icc 1 m, (m.choose k : ℝ) * n.choose (k-1) *
      (((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k))) ≤
      12 / (1-2*a)^4 / n := by
  let f (k : ℕ) := 2 * ((k:ℝ)^3 * (2*a)^k)
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  have hr : ‖2*a‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  have hs : Summable f := (summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 2
  calc
    _ ≤ ∑ k ∈ Icc 1 m, f k / n :=
      sum_le_sum fun _ hk => pair_term_le hn hm (mem_Icc.mp hk).1
    _ = (∑ k ∈ Icc 1 m, f k) / n := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((hs.sum_le_tsum _ (fun k _ => hf k)).trans
        (pair_series_le (by positivity) (by linarith))) (Nat.cast_nonneg n)

/-- Uniform in all positive site counts and all row counts up to `a n`. -/
theorem pairBound_sum {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ}, 0 < n → (m:ℝ) ≤ a*n →
      ∑ k ∈ Icc 1 m, (m.choose k : ℝ) * n.choose (k-1) *
        (((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k))) ≤ C / n := by
  exact ⟨12 / (1-2*a)^4, by positivity, fun hn hm => pairBound_explicit ha ha' hn hm⟩

end Quantum3SAT
