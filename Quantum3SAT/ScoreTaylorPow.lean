/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs

/-!
# Geometric powers in the thinning scores

The geometric decay dominates the polynomial factors from differentiating
the binwise scores uniformly over all loads. No cutoff on the largest bin is
needed.
-/

@[expose] public section
namespace Quantum3SAT

private theorem geom_step {b : ℝ} (hb : |b| ≤ 0.5) {k j : ℕ} (hj : k ≤ j)
    (hp : ((j : ℝ)+1)^k ≤ 2 * (j : ℝ)^k) :
    |((j+1 : ℕ) : ℝ)^k * b^(j+1-k)| ≤ |(j : ℝ)^k * b^(j-k)| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((j+1 : ℕ) : ℝ)^k),
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)^k), abs_pow, abs_pow, Nat.cast_succ,
    show j+1-k = j-k+1 by omega, pow_succ]
  calc
    _ ≤ (2 * (j : ℝ)^k) * (|b|^(j-k) * 0.5) :=
      mul_le_mul hp (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
        (by positivity)
    _ = _ := by ring

theorem geom_first_le {b : ℝ} (hb : |b| ≤ 0.5) (j : ℕ) : |(j : ℝ) * b^(j-1)| ≤ 1 := by
  by_cases hj : 1 ≤ j
  · induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h' := geom_step hb hj (by simp only [pow_one]; linarith)
      simp only [pow_one] at h'
      exact h'.trans ih
  · have he : j = 0 := by omega
    simp [he]

private theorem geom_second_le {b : ℝ} (hb : |b| ≤ 0.5) (j : ℕ) :
    |(j : ℝ)^2 * b^(j-2)| ≤ 8 := by
  by_cases hj : 3 ≤ j
  · induction j, hj using Nat.le_induction with
    | base =>
      rw [abs_mul, abs_pow b]
      norm_num
      linarith
    | succ j hj ih =>
      have h : (3 : ℝ) ≤ j := by exact_mod_cast hj
      refine (geom_step hb (k := 2) (j := j) (by omega) ?_).trans ih
      nlinarith
  · have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases he with rfl | rfl | rfl <;> norm_num

private theorem geom_third_le {b : ℝ} (hb : |b| ≤ 0.5) (j : ℕ) :
    |(j : ℝ)^3 * b^(j-3)| ≤ 64 := by
  by_cases hj : 4 ≤ j
  · induction j, hj using Nat.le_induction with
    | base =>
      rw [abs_mul, abs_pow b]
      norm_num
      linarith
    | succ j hj ih =>
      have h : (4 : ℝ) ≤ j := by exact_mod_cast hj
      refine (geom_step hb (k := 3) (j := j) (by omega) ?_).trans ih
      calc
        _ ≤ (1.25 * (j : ℝ))^3 := by gcongr; linarith
        _ ≤ 2 * (j : ℝ)^3 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl <;> norm_num

theorem score_pow_bound {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (j : ℕ) :
    |(1-b)^j| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))

theorem score_pow_one {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (j : ℕ) :
    |(j : ℝ) * (1-b)^(j-1)| ≤ 1 :=
  geom_first_le (abs_le.mpr (by constructor <;> linarith)) j

theorem score_pow_two {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (j : ℕ) :
    |(j : ℝ)^2 * (1-b)^(j-2)| ≤ 8 :=
  geom_second_le (abs_le.mpr (by constructor <;> linarith)) j

theorem score_pow_three {b : ℝ} (hb : 0.5 ≤ b) (hb' : b ≤ 1.5) (j : ℕ) :
    |(j : ℝ)^3 * (1-b)^(j-3)| ≤ 64 :=
  geom_third_le (abs_le.mpr (by constructor <;> linarith)) j

end Quantum3SAT
