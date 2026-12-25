/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorChooseDefs
public import Mathlib.Tactic.LinearCombination

/-! # Comparing the parity tilt to the binomial envelope

Set `u = 1 - 2θ` and `r = 2 √θ √(1-θ)`. Then `u² + r² = 1`. Multiplying
the comparison by `1 + r` gives a polynomial inequality valid also
at the symmetric tilt, where dividing by `u²` would lose information.
-/

@[expose] public section
namespace Quantum3SAT.XorScalar

variable {θ u r b : ℝ}

noncomputable def rad (θ : ℝ) : ℝ := 2 * Real.sqrt θ * Real.sqrt (1-θ)

theorem rad_nonneg (θ : ℝ) : 0 ≤ rad θ := by
  unfold rad
  positivity

theorem rad_square (ht : 0 ≤ θ) (ht' : θ ≤ 1) : rad θ ^ 2 = 4 * θ * (1-θ) := by
  rw [rad, mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]
  ring

theorem rad_le_one (ht : 0 ≤ θ) (ht' : θ ≤ 1) : rad θ ≤ 1 := by
  linarith only [rad_square ht ht', sq_nonneg (1-2*θ), sq_nonneg (1-rad θ)]

theorem xorR_eq (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    xorR θ = 1 - (3 - rad θ) * θ * (1-θ) := by
  rw [xorR, add_sq, mul_pow, mul_pow, Real.sq_sqrt ht,
    Real.sq_sqrt (sub_nonneg.mpr ht'), rad]
  ring

theorem xorR_scaled (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    (2 * xorR θ - 1) * (1 + rad θ) = (1-2*θ)^2 * (1 + rad θ - rad θ^2 / 2) := by
  rw [xorR_eq ht ht']
  linear_combination (rad_square ht ht') / 2

theorem le_xorR (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hb : b * (1 + rad θ) ≤ (1-2*θ)^2 * (1 + rad θ - rad θ^2 / 2)) :
    (1 + b) / 2 ≤ xorR θ := by
  rw [← xorR_scaled ht ht'] at hb
  have hh := le_of_mul_le_mul_right hb (by linarith only [rad_nonneg θ])
  linarith only [hh]

/-- The envelope itself gives uniform saving on the lower half of the tilt interval. -/
theorem xorR_le (ht : 0 ≤ θ) (hu : 0 ≤ 1 - 2*θ) : xorR θ ≤ 1 - θ := by
  have ht' : θ ≤ 1 := by linarith only [hu]
  rw [xorR_eq ht ht']
  have hr : 2 ≤ 3 - rad θ := by linarith only [rad_le_one ht ht']
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr ht)
    (sub_nonneg.mpr ht')
  linarith only [hl, mul_nonneg ht hu]

/-- The alternating-series bound suffices when the bias is nonpositive. -/
theorem of_negative (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hb : b ≤ 0.47 * (1-2*θ)^2) :
    (1 + b) / 2 ≤ xorR θ ∧ (1 + b) / 2 ≤ 1 - 1 / 1000000000 := by
  have hr := rad_nonneg θ
  have hr' := rad_le_one ht ht'
  constructor
  · apply le_xorR ht ht'
    calc
      _ ≤ 0.47 * (1-2*θ)^2 * (1 + rad θ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (1-2*θ)^2 * (0.47 * (1 + rad θ)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith only [hr, mul_nonneg hr (sub_nonneg.mpr hr')]
  · linarith only [hb, mul_nonneg ht (sub_nonneg.mpr ht')]

/-- The second-order Taylor bound fits under the envelope once the tilt
is separated from zero. -/
theorem taylor_scaled (hu : 0 ≤ u) (hu' : 1 / 100000000 ≤ 1-u)
    (hr : 0 ≤ r) (hr' : r^2 = 1-u^2) :
    (1 - (1-0.0000003) * (1-u) + 0.71 * (1-u)^2) * (1+r) ≤ 1+r-r^2/2 := by
  let s := Real.sqrt (1-u)
  have hu₁ : 0 ≤ 1-u := le_trans (by norm_num) hu'
  have hs : s^2 = 1-u := Real.sq_sqrt hu₁
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by linarith only [hs, hu, sq_nonneg (1-s)]
  have hs₂ : 0.0001 ≤ s := by
    apply (sq_le_sq₀ (by norm_num) hs₀).mp
    linarith only [hs, hu']
  have hsr : s ≤ r := by
    apply (sq_le_sq₀ hs₀ hr).mp
    linarith only [hs, hr', mul_nonneg hu hu₁]
  have hs' := mul_nonneg hs₀ (sub_nonneg.mpr hs₁)
  have hh : 0.71*(1-u) + 0.0000003 ≤ 0.75*s := by
    linarith only [hs, hs', hs₂]
  have ha : 1 + u ≤ 2 * (1-0.75*s) * (1+r) := by
    calc
      _ ≤ 2 * (1-0.75*s) * (1+s) := by linarith only [hs, hs']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hsr _) (by linarith only [hs₁])
  calc
    _ ≤ (1 - (1-u) * (1-0.75*s)) * (1+r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hh hu₁]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ha hu₁, hr']

theorem of_positive (ht : 1 / 100000000 ≤ θ) (hu : 0 ≤ 1-2*θ)
    (hb : b ≤ (1-2*θ)^2 * (1 - (1-0.0000003) * (1-(1-2*θ)) + 0.71 * (1-(1-2*θ))^2)) :
    (1 + b) / 2 ≤ xorR θ ∧ (1 + b) / 2 ≤ 1 - 1 / 1000000000 := by
  have ht₀ : 0 ≤ θ := le_trans (by norm_num) ht
  have ht₁ : θ ≤ 1 := by linarith only [hu]
  have hsq : rad θ ^ 2 = 1 - (1-2*θ)^2 := by rw [rad_square ht₀ ht₁]; ring
  have hbound := taylor_scaled hu (by linarith only [ht]) (rad_nonneg θ) hsq
  have hR : (1 + b) / 2 ≤ xorR θ := by
    apply le_xorR ht₀ ht₁
    have hr : 0 ≤ 1 + rad θ := by linarith only [rad_nonneg θ]
    refine (mul_le_mul_of_nonneg_right hb hr).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
  exact ⟨hR, hR.trans ((xorR_le ht₀ hu).trans (by linarith only [ht]))⟩

end Quantum3SAT.XorScalar
