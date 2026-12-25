/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalShiftBasic

/-!
# Quadratic error in the centering of the stopped score

The bounds here are deterministic. They apply to the observed density
and stopping time on the event that both are within their specified
tolerances.
-/

@[expose] public section
namespace Quantum3SAT.Critical

variable {a u ξ δ : ℝ}

private theorem near_bounds (h : Critical ξ) (hd : δ ≤ 0.00001)
    (ha : |a - alpha ξ| ≤ δ) (hu : |u - stopFrac ξ| ≤ 2000 * δ) :
    0.91 ≤ a ∧ 0 ≤ u ∧ u ≤ 0.31 := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hs₁, hs₂⟩ := h.stopFrac_bounds
  exact ⟨by linarith [h.alpha_bounds.1, (abs_le.mp ha).1], by linarith, by linarith⟩

theorem radius_cube_near (h : Critical ξ) (hd : δ ≤ 0.00001)
    (ha : |a - alpha ξ| ≤ δ) (hu : |u - stopFrac ξ| ≤ 2000 * δ) :
    |radius a u ^ 3 - rho ξ ^ 3| ≤ 2200 * δ := by
  obtain ⟨ha₀, _, hu₁⟩ := h.near_bounds hd ha hu
  have ha' : 0 < a := by linarith
  have hδ := (abs_nonneg _).trans ha
  have hc : |1 - rho ξ ^ 3| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h.rho_pos.le h.rho_lt_one.le))]
    exact sub_le_self _ (pow_pos h.rho_pos _).le
  have he : a * (radius a u ^ 3 - rho ξ ^ 3) =
      stopFrac ξ - u + (a - alpha ξ) * (1 - rho ξ ^ 3) := by
    rw [← h.radius_factor ha' (show u < a by linarith)]
    ring
  apply le_of_mul_le_mul_left _ ha'
  calc
    _ = |stopFrac ξ - u + (a - alpha ξ) * (1 - rho ξ ^ 3)| := by
      rw [← he, abs_mul, abs_of_pos ha']
    _ ≤ |stopFrac ξ - u| + |(a - alpha ξ) * (1 - rho ξ ^ 3)| := abs_add_le _ _
    _ ≤ 2000 * δ + δ * 1 := by
      rw [abs_sub_comm, abs_mul]
      gcongr
    _ ≤ a * (2200 * δ) := by nlinarith

theorem radius_near (h : Critical ξ) (hd : δ ≤ 0.00001)
    (ha : |a - alpha ξ| ≤ δ) (hu : |u - stopFrac ξ| ≤ 2000 * δ) :
    |radius a u - rho ξ| ≤ 4000 * δ := by
  obtain ⟨ha₀, _, hu₁⟩ := h.near_bounds hd ha hu
  have hR := radius_pos (show 0 < a by linarith) (show u < a by linarith)
  have hρ := h.rho_pos
  have hsum : 0.75 ≤ radius a u ^ 2 + radius a u * rho ξ + rho ξ ^ 2 := by
    nlinarith [h.rho_bounds.1, mul_pos hR hρ]
  have hδ := (abs_nonneg _).trans ha
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 0.75)
  calc
    _ ≤ (radius a u ^ 2 + radius a u * rho ξ + rho ξ ^ 2) * |radius a u - rho ξ| :=
      mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ = |radius a u ^ 3 - rho ξ ^ 3| := by
      rw [show radius a u ^ 3 - rho ξ ^ 3 =
        (radius a u ^ 2 + radius a u * rho ξ + rho ξ ^ 2) * (radius a u - rho ξ) by ring,
        abs_mul, abs_of_nonneg (le_trans (by norm_num) hsum)]
    _ ≤ 2200 * δ := h.radius_cube_near hd ha hu
    _ ≤ 0.75 * (4000 * δ) := by linarith

theorem par_near (h : Critical ξ) (hd : δ ≤ 0.00001)
    (ha : |a - alpha ξ| ≤ δ) (hu : |u - stopFrac ξ| ≤ 2000 * δ) :
    |1 - ξ / lam a u| ≤ 20000 * δ := by
  obtain ⟨ha₀, hu₀, hu₁⟩ := h.near_bounds hd ha hu
  have hδ := (abs_nonneg _).trans ha
  have ha' : 0 < a := by linarith
  have hu' : u < a := by linarith
  have hR := h.radius_near hd ha hu
  have hR' : 0.84 ≤ radius a u := by linarith [(abs_le.mp hR).1, h.rho_bounds.1]
  have hl : 1.9 ≤ lam a u := by
    calc
      _ ≤ 3 * (0.91 : ℝ) * 0.84 ^ 2 := by norm_num
      _ ≤ lam a u := by rw [lam]; gcongr
  have hl' : 0 < lam a u := by linarith
  rw [one_sub_div hl'.ne', abs_div, abs_of_pos hl', div_le_iff₀ hl']
  exact le_trans (h.lam_bound ha' hu₀ hu') (by nlinarith)

theorem shift_near (h : Critical ξ) (hd : δ ≤ 0.00001)
    (ha : |a - alpha ξ| ≤ δ) (hu : |u - stopFrac ξ| ≤ 2000 * δ) :
    |ξ * radius a u - (a - u) - target false ξ + (a - alpha ξ) * rho ξ ^ 3| ≤
      100000000 * δ ^ 2 := by
  obtain ⟨ha₀, hu₀, hu₁⟩ := h.near_bounds hd ha hu
  have ha' : 0 < a := by linarith
  have hu' : u < a := by linarith
  have hR := radius_pos ha' hu'
  have hρ := h.rho_pos
  have hδ := (abs_nonneg _).trans ha
  have hs : radius a u + 2 * rho ξ ≤ 3 := by
    linarith [radius_le_one ha' hu₀ hu'.le, h.rho_lt_one]
  rw [h.shift_factor ha' hu']
  refine le_trans (abs_sub _ _) ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos h.alpha_pos,
    abs_of_pos (show 0 < radius a u + 2 * rho ξ by positivity)]
  calc
    _ ≤ 1 * (4000 * δ) ^ 2 * 3 + δ * (2200 * δ) := by
      gcongr
      · exact h.alpha_lt_one.le
      · exact h.radius_near hd ha hu
      · exact h.radius_cube_near hd ha hu
    _ ≤ 100000000 * δ ^ 2 := by nlinarith [sq_nonneg δ]

end Quantum3SAT.Critical
