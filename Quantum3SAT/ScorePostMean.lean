/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScorePostBasic

/-! # Cancellation of the parameter-shift drift at a partner draw -/

@[expose] public section
open Finset
namespace Quantum3SAT.ScorePost

/-- At one bin, the linear Taylor term cancels the mean jump. Its error
depends on the bin load only through a linear factor. -/
lemma cancellation {x r j a d T N : ℝ}
    (hn : 0 < N) (hj : 0 ≤ j) (ha : 0.5 ≤ a) (ht : 0 < T)
    (hr : |r| ≤ 5) (hd : |d| ≤ 100 / N) (he : |d - a/T| ≤ 1000 / N^2)
    (hx : |x - d * (j * (-r) / a)| ≤ 128 * d^2) :
    |x + j/T * r| ≤ (1280000 + 10000*j) / N^2 := by
  have ha' : 0 < a := by linarith
  have hy : |j * (-r) / a| ≤ 10*j := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos ha', abs_of_nonneg hj, div_le_iff₀ ha']
    nlinarith
  have hz : |(d - a/T) * (j * (-r) / a)| ≤ (1000 / N^2) * (10*j) := by
    rw [abs_mul]
    exact mul_le_mul he hy (abs_nonneg _) (by positivity)
  have hd' : d^2 ≤ (100/N)^2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  calc
    _ = |(x - d * (j * (-r) / a)) + (d - a/T) * (j * (-r) / a)| := by
      congr 1
      field_simp
      ring
    _ ≤ 128 * (100/N)^2 + (1000 / N^2) * (10*j) :=
      (abs_add_le _ _).trans (add_le_add
        (hx.trans (mul_le_mul_of_nonneg_left hd' (by norm_num))) hz)
    _ = _ := by field_simp; ring

variable {n : ℕ}

/-- The linear growth in the binwise bound is harmless because the total
load is at most three times the number of bins. -/
lemma aggregate {f j : Fin n → ℝ} (hn : 0 < n) (hj : ∑ v, j v ≤ 3 * n)
    (hb : ∀ v, |f v| ≤ (1280000 + 10000 * j v) / (n:ℝ)^2) :
    |∑ v, f v| ≤ 1310000 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ v, (1280000 + 10000 * j v) / (n:ℝ)^2 :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => hb v)
    _ ≤ 1310000 / (n:ℝ) := by
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum]
      field_simp
      linarith

/-- Once the drift is bounded, every individual increment differs from
it by the centered jump, which is bounded independently of the loads. -/
lemma bounds {p X R : Fin n → ℝ} (hn : 0 < n) (hp : ∑ v, p v = 1)
    (hp₀ : ∀ v, 0 ≤ p v) (hr : ∀ v, |R v| ≤ 5)
    (hm : |∑ v, (X v + p v * R v)| ≤ 1310000 / (n:ℝ)) :
    (∀ v, |(∑ u, X u) + R v| ≤ 10^30) ∧
      |∑ v, p v * ((∑ u, X u) + R v)| ≤ 10^30 / (n:ℝ) := by
  rw [sum_add_distrib] at hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hR : |∑ v, p v * R v| ≤ 5 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ v, p v * 5 := sum_le_sum fun v _ => by
        rw [abs_mul, abs_of_nonneg (hp₀ v)]
        exact mul_le_mul_of_nonneg_left (hr v) (hp₀ v)
      _ = _ := by rw [← sum_mul, hp, one_mul]
  refine ⟨fun v => ?_, ?_⟩
  · have h₁ : 1310000 / (n:ℝ) ≤ 1310000 := div_le_self (by norm_num) hn'
    have h₂ := abs_le.mp (hm.trans h₁)
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hR, abs_le.mp (hr v)]
  · rw [avg_add hp]
    exact hm.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Quantum3SAT.ScorePost
