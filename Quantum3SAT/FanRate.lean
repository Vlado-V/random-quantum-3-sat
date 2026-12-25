/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanRateBounds
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Expected number of three-clause fans

The expected count is `18 (m/n)³ / n` up to an absolute error of order
`n⁻²`, uniformly for all row counts up to the horizon. Rounding the
density to an integral row count also costs order `n⁻²`.
-/

@[expose] public section
namespace Quantum3SAT

variable {n m : ℕ} {p : ℝ}

private theorem horizon_real (hm : m ≤ horizon n) : (m : ℝ) ≤ 1.25 * n := by
  have h : 4 * m ≤ 5 * n := by unfold horizon at hm; omega
  linarith [show (4:ℝ) * m ≤ 5 * n by exact_mod_cast h]

private theorem fan_prob_le (hn : 1000 ≤ n)
    (hp : |p * (n : ℝ) ^ 4 - 108| ≤ 4000 / (n : ℝ)) : p ≤ 1000 / (n : ℝ) ^ 4 := by
  have h : 1000 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  have he : 4000 / (n : ℝ) ≤ 4 := (div_le_iff₀ h₀).mpr (by linarith)
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 4)]
  linarith [(abs_le.mp hp).2]

private theorem fan_rate_estimate (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hp : |p * (n : ℝ) ^ 4 - 108| ≤ 4000 / (n : ℝ)) :
    |(m.choose 3 : ℝ) * p - 18 * ((m : ℝ) / n) ^ 3 / n| ≤ 100000 / (n : ℝ) ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm' : (m : ℝ) ≤ 2 * n := by linarith [horizon_real hm]
  have hc : (m.choose 3 : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
    calc
      _ ≤ (m : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow m 3
      _ ≤ _ := by gcongr
  have he : |6 * (m.choose 3 : ℝ) - (m : ℝ) ^ 3| ≤ 3 * (2 * (n : ℝ)) ^ 2 := by
    rw [fan_six_choose_three, abs_le]
    have hs : (m : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by gcongr
    have hx : 1000 ≤ (n : ℝ) := by exact_mod_cast hn
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n : ℝ) ^ 4)
  calc
    _ = |(m.choose 3 : ℝ) * (p * (n : ℝ) ^ 4 - 108) +
            18 * (6 * (m.choose 3 : ℝ) - (m : ℝ) ^ 3)| := by
      conv_lhs => rhs; rw [← abs_of_pos (pow_pos hn' 4)]
      rw [← abs_mul]
      congr 1
      field_simp
      ring
    _ ≤ |(m.choose 3 : ℝ) * (p * (n : ℝ) ^ 4 - 108)| +
        |18 * (6 * (m.choose 3 : ℝ) - (m : ℝ) ^ 3)| := abs_add_le _ _
    _ ≤ (2 * (n : ℝ)) ^ 3 * (4000 / n) + 18 * (3 * (2 * (n : ℝ)) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m.choose 3)),
        abs_of_pos (by norm_num : (0:ℝ) < 18)]
      gcongr
    _ ≤ 100000 / (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
      field_simp
      nlinarith [sq_nonneg (n : ℝ)]

private theorem fan_mean_le (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hp : |(m.choose 3 : ℝ) * p - 18 * ((m : ℝ) / n) ^ 3 / n| ≤ 100000 / (n : ℝ) ^ 2) :
    (m.choose 3 : ℝ) * p ≤ 200 / (n : ℝ) := by
  have h : 1000 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  have he : 100000 / (n : ℝ) ^ 2 ≤ 100 / n := by
    field_simp
    linarith
  have hm' := (div_le_iff₀ h₀).mpr (horizon_real hm)
  have hc : 18 * ((m : ℝ) / n) ^ 3 / n ≤ 100 / n := by
    apply div_le_div_of_nonneg_right _ h₀.le
    calc
      _ ≤ 18 * (1.25 : ℝ) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  rw [show 200 / (n : ℝ) = 100 / n + 100 / n by ring]
  linarith [(abs_le.mp hp).2]


theorem fan_prob_iid_le (hn : 1000 ≤ n) :
    ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / (n.choose 3 : ℝ) ^ 3) ≤ 1000 / (n : ℝ) ^ 4 :=
  fan_prob_le hn (fan_iid_approx hn)

theorem fan_rate_iid (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |(m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / (n.choose 3 : ℝ) ^ 3) -
       18 * ((m : ℝ) / n) ^ 3 / n| ≤ 100000 / (n : ℝ) ^ 2 :=
  fan_rate_estimate hn hm (fan_iid_approx hn)

theorem fan_mean_iid_le (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    (m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / (n.choose 3 : ℝ) ^ 3) ≤
      200 / (n : ℝ) :=
  fan_mean_le hn hm (fan_rate_iid hn hm)

theorem fan_prob_distinct_le (hn : 1000 ≤ n) :
    ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / ((n.choose 3).descFactorial 3 : ℝ)) ≤ 1000 / (n : ℝ) ^ 4 :=
  fan_prob_le hn (fan_distinct_approx hn)

theorem fan_rate_distinct (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |(m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / ((n.choose 3).descFactorial 3 : ℝ)) -
       18 * ((m : ℝ) / n) ^ 3 / n| ≤ 100000 / (n : ℝ) ^ 2 :=
  fan_rate_estimate hn hm (fan_distinct_approx hn)

theorem fan_mean_distinct_le (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    (m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n - 2).descFactorial 3 / ((n.choose 3).descFactorial 3 : ℝ)) ≤
      200 / (n : ℝ) :=
  fan_mean_le hn hm (fan_rate_distinct hn hm)


theorem fan_rate_floor (hn : 1000 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1.25) :
    |18 * ((⌊ρ * n⌋₊ : ℝ) / n) ^ 3 / n - 18 * ρ ^ 3 / n| ≤ 1000 / (n : ℝ) ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x := (⌊ρ * n⌋₊ : ℝ) / n
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ ρ := (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  have hε : ρ - x ≤ 1 / n := by
    rw [sub_le_iff_le_add, show x = (⌊ρ * n⌋₊ : ℝ) / n from rfl, ← add_div, le_div_iff₀ hn']
    linarith [Nat.lt_floor_add_one (ρ * n)]
  have hq : ρ ^ 2 + ρ * x + x ^ 2 ≤ 5 := by
    have h₀ := hx'.trans hρ'
    calc
      _ ≤ (1.25:ℝ) ^ 2 + 1.25 * 1.25 + 1.25 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ = 18 * ((ρ - x) * (ρ ^ 2 + ρ * x + x ^ 2)) / n := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by change 18 * x ^ 3 / n ≤ _; gcongr))]
      unfold x
      ring
    _ ≤ 18 * (1 / (n : ℝ) * 5) / n := by gcongr
    _ ≤ 1000 / (n : ℝ) ^ 2 := by field_simp; norm_num

theorem fan_floor_le_horizon (n : ℕ) {ρ : ℝ} (hρ' : ρ ≤ 1.25) : ⌊ρ * n⌋₊ ≤ horizon n := by
  refine le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg n))) ?_
  unfold horizon
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have h := Nat.floor_le (by positivity : (0:ℝ) ≤ 1.25 * n)
  exact_mod_cast (show (⌊(1.25:ℝ) * n⌋₊ : ℝ) * 4 ≤ 5 * n by linarith)

end Quantum3SAT
