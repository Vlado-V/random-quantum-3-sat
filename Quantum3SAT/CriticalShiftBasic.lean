/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalRadius
public import Quantum3SAT.ScoreDefs
public import Mathlib.Tactic.LinearCombination

/-!
# Identities near the critical stopping point

Writing `R` for the thinning radius and `r` for its value at the
transition, the cubic relation factors the shift in stopping time.
The critical mean identity cancels the linear part of the surplus in
`R - r`.
-/

@[expose] public section
namespace Quantum3SAT

variable {a u ξ : ℝ}

theorem shift_identity (ξ : ℝ) (ha : 0 < a) (hu : u < a) :
    3 * (a - u) * (ξ / lam a u) = ξ * radius a u := by
  have hR := radius_pos ha hu
  rw [radius_remaining ha hu.le, lam]
  field_simp

namespace Critical

theorem stopFrac_bounds (h : Critical ξ) : 0.28 ≤ stopFrac ξ ∧ stopFrac ξ ≤ 0.29 := by
  have hρ := h.rho_pos
  have hα := h.alpha_pos
  have hc : 0 < 1 - rho ξ ^ 3 :=
    sub_pos.mpr (pow_lt_one₀ hρ.le h.rho_lt_one (by decide))
  rw [stopFrac]
  constructor
  · grw [← h.alpha_bounds.1, h.rho_bounds.2]
    norm_num
  · grw [h.alpha_bounds.2, ← h.rho_bounds.1]
    norm_num

theorem radius_factor (_h : Critical ξ) (ha : 0 < a) (hu' : u < a) :
    a * (radius a u ^ 2 + radius a u * rho ξ + rho ξ ^ 2) * (radius a u - rho ξ) =
    stopFrac ξ - u + (a - alpha ξ) * (1 - rho ξ ^ 3) := by
  rw [stopFrac]
  linear_combination -(radius_remaining ha hu'.le)

theorem lam_bound (h : Critical ξ) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u < a) :
    |lam a u - ξ| ≤ 3 * |a - alpha ξ| + 6 * |radius a u - rho ξ| := by
  have hr := radius_pos ha hu'
  have hr' := radius_le_one ha hu hu'.le
  have hρ := h.rho_pos
  have hα := h.alpha_pos
  have hsq : radius a u ^ 2 ≤ 1 := pow_le_one₀ hr.le hr'
  have hs : radius a u + rho ξ ≤ 2 := by linarith [h.rho_lt_one]
  calc
    _ = |3 * ((a - alpha ξ) * radius a u ^ 2 +
        alpha ξ * (radius a u - rho ξ) * (radius a u + rho ξ))| := by
      congr 1
      rw [lam]
      linear_combination h.alpha_mul
    _ ≤ 3 * (|a - alpha ξ| * 1 + 1 * |radius a u - rho ξ| * 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg (sq_nonneg (radius a u)),
        abs_of_pos (add_pos hr hρ)]
      gcongr
      exact h.alpha_lt_one.le
    _ = _ := by ring

theorem target_false (h : Critical ξ) :
    target false ξ = ξ * rho ξ - alpha ξ * rho ξ ^ 3 := by
  have he : Real.exp (-ξ) = 1 - rho ξ := by rw [rho, sub_sub_cancel]
  simp only [target, Bool.false_eq_true, ↓reduceIte, he]
  linear_combination h.xi_mul / 3 + (rho ξ / 3) * h.alpha_mul

theorem shift_factor (h : Critical ξ) (ha : 0 < a) (hu : u < a) :
    ξ * radius a u - (a - u) - target false ξ + (a - alpha ξ) * rho ξ ^ 3 =
      -(alpha ξ * (radius a u - rho ξ) ^ 2 * (radius a u + 2 * rho ξ)) -
        (a - alpha ξ) * (radius a u ^ 3 - rho ξ ^ 3) := by
  rw [h.target_false, radius_remaining ha hu.le]
  linear_combination (rho ξ - radius a u) * h.alpha_mul

end Critical
end Quantum3SAT
