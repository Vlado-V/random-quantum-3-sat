/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MixtureDistinctLower
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Collision-free pair sampling at the full horizon

For an alphabet of size `B` the no-repeat probability for `m` independent
draws lies between two exponentials. The bounds have the same limit when
the alphabet has quadratic size and the number of draws grows linearly.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

namespace MixtureBound

private theorem lower_factor {x B : ℝ} (hx : 0 ≤ x) (h : x < B) :
    Real.exp (-(x / (B-x))) ≤ 1 - x / B := by
  have hB : 0 < B := hx.trans_lt h
  have hb : 0 < B-x := sub_pos.mpr h
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 = (1-x/B) * (x/(B-x)+1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sub_nonneg.mpr ((div_le_one hB).mpr h.le))

private theorem exp_sum_range (m : ℕ) (b : ℝ) :
    Real.exp (-((m.choose 2 : ℝ) / b)) =
      ∏ j ∈ range m, Real.exp (-((j:ℝ) / b)) := by
  rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, ← Nat.cast_sum,
    sum_range_id, Nat.choose_two_right]

theorem product_squeeze {m : ℕ} {B : ℝ} (hm : (m:ℝ) < B) :
    Real.exp (-((m.choose 2 : ℝ) / (B-m))) ≤ ∏ j ∈ range m, (1 - (j:ℝ) / B) ∧
    (∏ j ∈ range m, (1 - (j:ℝ) / B)) ≤ Real.exp (-((m.choose 2 : ℝ) / B)) := by
  have hB : 0 < B := (Nat.cast_nonneg _).trans_lt hm
  have h (j : ℕ) (hj : j ∈ range m) : (j:ℝ) < m := by exact_mod_cast mem_range.mp hj
  rw [exp_sum_range, exp_sum_range]
  constructor
  · refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj => ?_
    refine le_trans ?_ (lower_factor (Nat.cast_nonneg j) ((h j hj).trans hm))
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (Nat.cast_nonneg j) (sub_pos.mpr hm) (sub_le_sub_left (h j hj).le B)))
  · refine prod_le_prod₀ (fun j hj => sub_nonneg.mpr ((div_le_one hB).mpr
        ((h j hj).trans hm).le)) fun j _ => ?_
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((j:ℝ) / B))

private theorem horizon_density :
    Tendsto (fun n : ℕ => (horizon n : ℝ) / n) atTop (𝓝 (5/4)) := by
  have hlo : Tendsto (fun n : ℕ => (5/4:ℝ) - 1/n) atTop (𝓝 (5/4)) :=
    by simpa only [sub_zero] using
      (tendsto_const_nhds (x := (5/4:ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h : 5 * (n:ℝ) ≤ 4 * horizon n + 4 := by
      exact_mod_cast (show 5*n ≤ 4*horizon n + 4 by unfold horizon; omega)
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h : 4 * (horizon n:ℝ) ≤ 5 * n := by
      exact_mod_cast (show 4*horizon n ≤ 5*n by unfold horizon; omega)
    rw [div_le_iff₀ hn']
    linarith

private theorem choose_two_real (m : ℕ) : (m.choose 2 : ℝ) = (m:ℝ) * (m-1:ℝ) / 2 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · norm_num
  have h : 2 * (m.choose 2 : ℝ) = (m:ℝ) * ((m-1:ℕ):ℝ) := by exact_mod_cast pairs_twice m
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  linarith

private theorem choose_two_density {u : ℕ → ℕ} {x : ℝ}
    (hu : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => ((u n).choose 2 : ℝ) / (n:ℝ)^2) atTop (𝓝 (x * x / 2)) := by
  have h := (hu.mul (hu.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))).div_const 2
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [choose_two_real]
  field_simp

private theorem exp_limit {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ => b n / (n:ℝ)^2) atTop (𝓝 (1/2))) :
    Tendsto (fun n : ℕ => Real.exp (-(((horizon n).choose 2 : ℝ) / b n)))
      atTop (𝓝 (Real.exp (-(25/16)))) := by
  have h := ((choose_two_density horizon_density).div hb (by norm_num)).neg.rexp
  rw [show ((5:ℝ)/4 * (5/4)/2)/(1/2) = 25/16 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero 2 hn'.ne')]

theorem pair_density :
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / (n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℝ) ≠ 0)).symm
  simpa only [one_mul] using choose_two_density (u := fun n => n) h

theorem pair_remaining_density :
    Tendsto (fun n : ℕ => ((n.choose 2 : ℝ) - horizon n) / (n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have h := pair_density.sub (horizon_density.mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [sub_div, div_mul_div_comm, mul_one, sq]

end MixtureBound

open MixtureBound

/-- The lower bound for the chance of no repeats at the full horizon
converges to `exp (-25/16)`. -/
theorem mixture_product_limit :
    Tendsto (fun n : ℕ => ∏ j ∈ range (horizon n), (1 - (j:ℝ) / n.choose 2))
      atTop (𝓝 (Real.exp (-(25/16)))) := by
  have h : ∀ᶠ n : ℕ in atTop, (horizon n:ℝ) < n.choose 2 := by
    filter_upwards [eventually_ge_atTop 1000] with n hn
    have hm : 0 < horizon n := by unfold horizon; omega
    have := (size_bounds (m := horizon n) hn le_rfl).1
    exact_mod_cast (show horizon n < n.choose 2 by omega)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (exp_limit (b := fun n => (n.choose 2 : ℝ) - horizon n) pair_remaining_density)
    (exp_limit (b := fun n => (n.choose 2 : ℝ)) pair_density)
    (h.mono fun _ hn => (product_squeeze hn).1) (h.mono fun _ hn => (product_squeeze hn).2)

end Quantum3SAT
