/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsFloor
public import Quantum3SAT.Model

/-! # Integer error allowances for the core and the repair coupling -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

/-- A number of clauses tending to infinity but negligible on the CLT scale. -/
noncomputable def fourthCut (n : ℕ) := ⌈Real.sqrt (Real.sqrt n)⌉₊

theorem fourthCut_tendsto_atTop : Tendsto fourthCut atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp sqrt_nat_atTop)

theorem le_fourthCut_pow (n : ℕ) : n ≤ fourthCut n ^ 4 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt (Real.sqrt n))) 4
  have hsq : Real.sqrt (Real.sqrt n) ^ 4 = n := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsq] at h
  unfold fourthCut
  exact_mod_cast h

theorem fourthCut_div_sqrt :
    Tendsto (fun n : ℕ => (fourthCut n:ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp sqrt_nat_atTop).inv_tendsto_atTop.add
    sqrt_nat_atTop.inv_tendsto_atTop
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < Real.sqrt n := by positivity
  have hs' : 0 < Real.sqrt (Real.sqrt n) := by positivity
  change (fourthCut n:ℝ) / Real.sqrt n ≤ (Real.sqrt (Real.sqrt n))⁻¹ + (Real.sqrt n)⁻¹
  have he : (Real.sqrt (Real.sqrt n))⁻¹ * Real.sqrt n = Real.sqrt (Real.sqrt n) := by
    rw [inv_mul_eq_div, div_eq_iff hs'.ne', Real.mul_self_sqrt hs.le]
  rw [div_le_iff₀ hs, add_mul, he, inv_mul_cancel₀ hs.ne']
  exact (Nat.ceil_lt_add_one hs'.le).le

theorem eventually_le_horizon_of_centeredCount {α x : ℝ} {m : ℕ → ℕ}
    (ha : α < 5/4) (hx : Tendsto (fun n => centeredCount α n (m n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, m n ≤ horizon n := by
  filter_upwards [(tendsto_density_of_centeredCount hx).eventually (gt_mem_nhds ha),
    eventually_gt_atTop 0] with n hn hpos
  have hs : 0 < (n : ℝ) := by positivity
  rw [div_lt_div_iff₀ hs (by norm_num)] at hn
  unfold horizon
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  exact_mod_cast hn.le

end Quantum3SAT
