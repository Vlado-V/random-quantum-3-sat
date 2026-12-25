/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Critical
public import Quantum3SAT.RadiusDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Exact identities for the thinning radius -/

@[expose] public section
open Set
namespace Quantum3SAT

variable {a u ξ : ℝ}

theorem radius_zero (a : ℝ) : radius a 0 = 1 := by simp [radius]

theorem radius_pos (ha : 0 < a) (hu : u < a) : 0 < radius a u :=
  Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one ha).mpr hu)) _

theorem radius_cube (ha : 0 < a) (hu : u ≤ a) : radius a u ^ 3 = 1 - u / a := by
  have hn : 0 ≤ 1 - u / a := sub_nonneg.mpr ((div_le_one ha).mpr hu)
  simpa [radius, one_div] using Real.rpow_inv_natCast_pow hn (by decide : (3:ℕ) ≠ 0)

theorem radius_remaining (ha : 0 < a) (hu : u ≤ a) : a - u = a * radius a u ^ 3 := by
  rw [radius_cube ha hu, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']

theorem radius_le_one (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ a) : radius a u ≤ 1 :=
  Real.rpow_le_one (sub_nonneg.mpr ((div_le_one ha).mpr hu'))
    (sub_le_self _ (div_nonneg hu ha.le)) (by norm_num)

theorem hasDerivAt_radius (ha : 0 < a) (hu : u < a) :
    HasDerivAt (radius a) (-1 / (3 * a * radius a u ^ 2)) u := by
  have hn : 0 < 1 - u / a := sub_pos.mpr ((div_lt_one ha).mpr hu)
  have hr := radius_pos ha hu
  have hd := ((hasDerivAt_id' u).div_const a).const_sub 1
  convert! hd.rpow_const (p := 1 / 3) (Or.inl hn.ne') using 1
  rw [Real.rpow_sub_one hn.ne']
  change _ = -(1 / a) * (1 / 3) * (radius a u / (1 - u / a))
  rw [← radius_cube ha hu.le]
  field_simp

theorem continuousAt_radius (ha : 0 < a) (hu : u < a) : ContinuousAt (radius a) u :=
  (hasDerivAt_radius ha hu).continuousAt

theorem Critical.radius_stop (h : Critical ξ) : radius (alpha ξ) (stopFrac ξ) = rho ξ := by
  have he : 1 - stopFrac ξ / alpha ξ = rho ξ ^ 3 := by
    rw [stopFrac, mul_div_cancel_left₀ _ h.alpha_pos.ne', sub_sub_cancel]
  rw [radius, he]
  simpa [one_div] using Real.pow_rpow_inv_natCast h.rho_pos.le (by decide : (3:ℕ) ≠ 0)

end Quantum3SAT
