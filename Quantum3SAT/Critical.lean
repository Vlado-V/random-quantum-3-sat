/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalRoot

/-!
# The threshold, stopping fraction and width of the Gaussian transition

The identity for the truncated Poisson mean eliminates the exponential
from the survival probability. This gives certified decimal enclosures
of the two constants in the limit law by rational interval arithmetic.
-/

@[expose] public section
namespace Quantum3SAT.Critical

variable {ξ : ℝ}

theorem rho_eq (h : Critical ξ) : rho ξ = 3 * ξ / (3 + 2 * ξ) := by
  have hξ := h.pos
  have hexp := Real.exp_pos ξ
  rw [rho, Real.exp_neg]
  field_simp
  linarith [h.exp_mul]

theorem rho_decimal (h : Critical ξ) :
    0.883413967241879 < rho ξ ∧ rho ξ < 0.883413967241880 := by
  have hξ := h.pos
  have hd : 0 < 3 + 2 * ξ := by positivity
  rw [h.rho_eq, lt_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨by linarith [h.xi_decimal.1], by linarith [h.xi_decimal.2]⟩

theorem rho_bounds (h : Critical ξ) : 0.88341396 < rho ξ ∧ rho ξ < 0.88341398 :=
  ⟨lt_trans (by norm_num) h.rho_decimal.1, lt_trans h.rho_decimal.2 (by norm_num)⟩

theorem rho_pos (h : Critical ξ) : 0 < rho ξ := lt_trans (by norm_num) h.rho_bounds.1

theorem rho_lt_one (h : Critical ξ) : rho ξ < 1 := lt_trans h.rho_bounds.2 (by norm_num)

theorem rho_den_pos (h : Critical ξ) : 0 < 3 - 2 * rho ξ := by linarith [h.rho_lt_one]

theorem rho_poly_pos (h : Critical ξ) : 0 < rho ξ ^ 2 + rho ξ - 1 := by
  nlinarith [h.rho_bounds.1]

theorem xi_mul (h : Critical ξ) : ξ * (3 - 2 * rho ξ) = 3 * rho ξ := by
  have hξ := h.pos
  linarith [(eq_div_iff (by positivity : 3 + 2 * ξ ≠ 0)).mp h.rho_eq]

theorem xi_eq (h : Critical ξ) : ξ = 3 * rho ξ / (3 - 2 * rho ξ) :=
  (eq_div_iff h.rho_den_pos.ne').mpr h.xi_mul

theorem transversality (h : Critical ξ) : 2 * ξ < Real.exp ξ - 1 := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h.lt_three).le
  nlinarith [h.exp_mul, h.two_lt]

theorem alpha_mul (h : Critical ξ) : 3 * alpha ξ * rho ξ ^ 2 = ξ := by
  have hρ := h.rho_pos
  rw [alpha]
  field_simp

theorem alpha_decimal (h : Critical ξ) :
    0.917935276658 < alpha ξ ∧ alpha ξ < 0.917935276659 := by
  obtain ⟨hl, hu⟩ := h.rho_decimal
  have hρ := h.rho_pos
  have hd : 0 < 3 * rho ξ ^ 2 := by positivity
  rw [alpha, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · refine lt_trans ?_ h.xi_decimal.1
    grw [hu]
    norm_num
  · refine lt_trans h.xi_decimal.2 ?_
    grw [← hl]
    norm_num

theorem alpha_bounds (h : Critical ξ) : 0.917935 < alpha ξ ∧ alpha ξ < 0.917936 :=
  ⟨lt_trans (by norm_num) h.alpha_decimal.1, lt_trans h.alpha_decimal.2 (by norm_num)⟩

theorem alpha_pos (h : Critical ξ) : 0 < alpha ξ := lt_trans (by norm_num) h.alpha_bounds.1

theorem alpha_lt_one (h : Critical ξ) : alpha ξ < 1 := lt_trans h.alpha_bounds.2 (by norm_num)

theorem alpha_sub_stopFrac (_h : Critical ξ) : alpha ξ - stopFrac ξ = alpha ξ * rho ξ ^ 3 := by
  rw [stopFrac]
  ring

theorem stopFrac_pos (h : Critical ξ) : 0 < stopFrac ξ :=
  mul_pos h.alpha_pos (sub_pos.mpr (pow_lt_one₀ h.rho_pos.le h.rho_lt_one (by decide)))

theorem stopFrac_lt (h : Critical ξ) : stopFrac ξ < alpha ξ :=
  sub_pos.mp (by rw [h.alpha_sub_stopFrac]; exact mul_pos h.alpha_pos (pow_pos h.rho_pos 3))

theorem variance_pos (h : Critical ξ) : 0 < variance ξ :=
  div_pos (mul_pos (mul_pos (pow_pos h.rho_pos 2) (sub_pos.mpr h.rho_lt_one)) h.rho_poly_pos)
    h.rho_den_pos

theorem sigma_eq (h : Critical ξ) : sigma ξ = Real.sqrt (variance ξ) / rho ξ ^ 3 := by
  have hρ := h.rho_pos
  have hv : variance ξ =
      rho ξ ^ 2 * ((1 - rho ξ) * (rho ξ ^ 2 + rho ξ - 1) / (3 - 2 * rho ξ)) := by
    rw [variance]
    ring
  rw [sigma, hv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]
  field_simp

theorem sigma_pos (h : Critical ξ) : 0 < sigma ξ := by
  rw [h.sigma_eq]
  exact div_pos (Real.sqrt_pos.mpr h.variance_pos) (pow_pos h.rho_pos _)

theorem variance_eq (h : Critical ξ) : variance ξ = sigma ξ ^ 2 * rho ξ ^ 6 := by
  have hρ := h.rho_pos
  rw [h.sigma_eq, div_pow, Real.sq_sqrt h.variance_pos.le, ← pow_mul]
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem variance_decimal (h : Critical ξ) :
    0.048979121902537 < variance ξ ∧ variance ξ < 0.048979121902539 := by
  obtain ⟨hl, hu⟩ := h.rho_decimal
  have hρ := h.rho_pos
  have hq := h.rho_poly_pos
  have hc := sub_pos.mpr h.rho_lt_one
  rw [variance, lt_div_iff₀ h.rho_den_pos, div_lt_iff₀ h.rho_den_pos]
  constructor
  · grw [← hl, hu, ← hl]
    norm_num
  · grw [hu, ← hl, hu, hu]
    norm_num

theorem sigma_decimal (h : Critical ξ) :
    0.321005677161 < sigma ξ ∧ sigma ξ < 0.321005677162 := by
  have hρ := h.rho_pos
  have hd : 0 < rho ξ ^ 3 := pow_pos hρ _
  rw [h.sigma_eq, lt_div_iff₀ hd, div_lt_iff₀ hd,
    Real.lt_sqrt (by positivity), Real.sqrt_lt' (by positivity)]
  constructor
  · refine lt_trans ?_ h.variance_decimal.1
    grw [h.rho_decimal.2]
    norm_num
  · refine lt_trans h.variance_decimal.2 ?_
    grw [← h.rho_decimal.1]
    norm_num

theorem sigma_bounds (h : Critical ξ) : 0.321005 < sigma ξ ∧ sigma ξ < 0.321006 :=
  ⟨lt_trans (by norm_num) h.sigma_decimal.1, lt_trans h.sigma_decimal.2 (by norm_num)⟩

end Quantum3SAT.Critical
