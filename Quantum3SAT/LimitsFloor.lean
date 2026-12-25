/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsDefs

/-! # Integer prefixes at the square-root scale -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

/-- Last integer prefix in the closed half-line with endpoint `x` in window coordinates.
At a negative unscaled endpoint the convention is to use zero. -/
noncomputable def windowFloor (α : ℝ) (n : ℕ) (x : ℝ) :=
  ⌊α*n + x * Real.sqrt n⌋₊

theorem monotone_windowFloor (α : ℝ) (n : ℕ) : Monotone (windowFloor α n) :=
  fun _ _ h => Nat.floor_mono (by gcongr)

theorem windowFloor_centeredCount (α : ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    windowFloor α n (centeredCount α n m) = m := by
  have hs : 0 < Real.sqrt n := by positivity
  unfold windowFloor centeredCount
  rw [div_mul_cancel₀ _ hs.ne', add_sub_cancel, Nat.floor_natCast]

theorem centeredCount_le_iff {α x : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : 0 ≤ α*n + x * Real.sqrt n) (m : ℕ) :
    centeredCount α n m ≤ x ↔ m ≤ windowFloor α n x := by
  have hs : 0 < Real.sqrt n := by positivity
  unfold windowFloor centeredCount
  rw [div_le_iff₀ hs, Nat.le_floor_iff hx, sub_le_iff_le_add, add_comm]

theorem sqrt_nat_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_below_window {a α : ℝ} (ha : a < α) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, a*n ≤ α*n + x * Real.sqrt n := by
  filter_upwards [(sqrt_nat_atTop.const_mul_atTop (sub_pos.mpr ha)).eventually
    (eventually_ge_atTop (-x))] with n hn
  have h := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg n)
  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h
  linarith

theorem eventually_above_window {a α : ℝ} (ha : α < a) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, α*n + x * Real.sqrt n ≤ a*n := by
  filter_upwards [(sqrt_nat_atTop.const_mul_atTop (sub_pos.mpr ha)).eventually
    (eventually_ge_atTop x)] with n hn
  have h := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg n)
  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h
  linarith

theorem eventually_window_nonneg {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ α*n + x * Real.sqrt n := by
  simpa only [zero_mul] using eventually_below_window hα x

theorem eventually_windowFloor_le {α : ℝ} (hα : α < 1) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, windowFloor α n x ≤ n := by
  filter_upwards [eventually_above_window hα x] with n hn
  simpa only [windowFloor, one_mul, Nat.floor_natCast] using Nat.floor_mono hn

theorem tendsto_centeredCount_floor {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Tendsto (fun n => centeredCount α n (windowFloor α n x)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => x - (Real.sqrt n)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero, Function.comp_apply] using
      tendsto_const_nhds (x := x) |>.sub (tendsto_inv_atTop_zero.comp sqrt_nat_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < Real.sqrt n := by positivity
    unfold centeredCount windowFloor
    rw [le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne']
    linarith only [Nat.lt_floor_add_one (α*n + x*Real.sqrt n)]
  · filter_upwards [eventually_gt_atTop 0, eventually_window_nonneg hα x] with n hn hx
    exact (centeredCount_le_iff hn hx _).mpr le_rfl

/-- A sequence in the critical window also has the expected limiting density. -/
theorem tendsto_density_of_centeredCount {α x : ℝ} {m : ℕ → ℕ}
    (hx : Tendsto (fun n => centeredCount α n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 α) := by
  have ht := (hx.div_atTop sqrt_nat_atTop).add (tendsto_const_nhds (x := α))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change centeredCount α n (m n) / Real.sqrt n + α = (m n : ℝ)/n
  unfold centeredCount
  rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hl : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Quantum3SAT
