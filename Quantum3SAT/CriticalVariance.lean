/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Critical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

/-!
# The two contributions to the core variance

The first integral is indexed by initial throws per site. In the second,
`R` decreases from one to the survival probability, and the number of
partner draws per site has differential `-6 α R² dR`.
-/

@[expose] public section
open Set MeasureTheory
open scoped Interval
namespace Quantum3SAT

/-- Limiting conditional variance for a single initial throw at scaled index `z`. -/
noncomputable def initVarIntegrand (ξ z : ℝ) :=
  rho ξ ^ 4 * Real.exp (-2 * ξ) * (Real.exp (rho ξ ^ 4 * z) - 1)

/-- Limiting conditional variance for one partner draw, parametrized by the cube root
of the remaining fraction of triples. -/
noncomputable def partnerVarIntegrand (ξ R : ℝ) :=
  rho ξ ^ 4 / R ^ 5 *
    (1 - 2 * Real.exp (-ξ) + Real.exp (-ξ) ^ 2 * Real.exp (ξ * rho ξ ^ 2 / R ^ 2)) -
  (rho ξ ^ 3 / R ^ 3) ^ 2

/-- Initial throws' contribution to the variance per site. -/
noncomputable def initVar (ξ : ℝ) :=
  Real.exp (-ξ) ^ 2 * (Real.exp (ξ * rho ξ ^ 2) - 1 - ξ * rho ξ ^ 2)

/-- Partner draws' contribution to the variance per site. -/
noncomputable def partnerVar (ξ : ℝ) :=
  ξ * (1 - 2 * Real.exp (-ξ)) * (1 - rho ξ ^ 2) +
    Real.exp (-ξ) ^ 2 * (Real.exp ξ - Real.exp (ξ * rho ξ ^ 2)) -
    2 * alpha ξ * rho ξ ^ 3 * (1 - rho ξ ^ 3)

variable {ξ : ℝ}

theorem continuous_initVarIntegrand (ξ : ℝ) : Continuous (initVarIntegrand ξ) := by
  unfold initVarIntegrand
  fun_prop

theorem continuousAt_partnerVarIntegrand (ξ : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (partnerVarIntegrand ξ) R := by
  unfold partnerVarIntegrand
  fun_prop (disch := positivity)

namespace Critical

theorem exp_neg (ξ : ℝ) : Real.exp (-ξ) = 1 - rho ξ := by
  rw [rho, sub_sub_cancel]

theorem variance_split (h : Critical ξ) : initVar ξ + partnerVar ξ = variance ξ := by
  have he : (1 - rho ξ) ^ 2 * Real.exp ξ = 1 - rho ξ := by
    rw [← exp_neg, sq, mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos ξ).ne', mul_one]
  calc
    _ = rho ξ * (1 - rho ξ) + ξ / 3 * (4 * rho ξ - 3 - rho ξ ^ 4) := by
      rw [initVar, partnerVar, exp_neg]
      linear_combination he - (2 * rho ξ / 3 * (1 - rho ξ ^ 3)) * h.alpha_mul
    _ = variance ξ := by
      apply (eq_div_iff h.rho_den_pos.ne').mpr
      linear_combination ((4 * rho ξ - 3 - rho ξ ^ 4) / 3) * h.xi_mul

private noncomputable def initPrimitive (ξ z : ℝ) :=
  Real.exp (-2 * ξ) * (Real.exp (rho ξ ^ 4 * z) - 1 - rho ξ ^ 4 * z)

private theorem initPrimitive_deriv (ξ z : ℝ) :
    HasDerivAt (initPrimitive ξ) (initVarIntegrand ξ z) z := by
  have hd := (hasDerivAt_id' z).const_mul (rho ξ ^ 4)
  convert! (((hd.exp.sub_const 1).sub hd).const_mul (Real.exp (-2 * ξ))) using 1
  rw [initVarIntegrand]
  ring

theorem integral_initVar (h : Critical ξ) :
    (∫ z in (0:ℝ)..3 * alpha ξ, initVarIntegrand ξ z) = initVar ξ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => initPrimitive_deriv ξ z) ((continuous_initVarIntegrand ξ).intervalIntegrable _ _)]
  have ht : rho ξ ^ 4 * (3 * alpha ξ) = ξ * rho ξ ^ 2 := by
    linear_combination rho ξ ^ 2 * h.alpha_mul
  have hw : Real.exp (-2 * ξ) = Real.exp (-ξ) ^ 2 := by
    rw [show -2 * ξ = -ξ + -ξ by ring, Real.exp_add, sq]
  rw [initPrimitive, initPrimitive, hw, ht]
  simp [initVar]

private noncomputable def partnerPrimitive (ξ R : ℝ) :=
  (-ξ * rho ξ ^ 2 * (1 - 2 * Real.exp (-ξ))) / R ^ 2 -
  Real.exp (-ξ) ^ 2 * Real.exp (ξ * rho ξ ^ 2 / R ^ 2) +
  (2 * alpha ξ * rho ξ ^ 6) / R ^ 3

private theorem const_div_square (a : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun t => a / t ^ 2) (-2 * a / R ^ 3) R := by
  convert! (hasDerivAt_const R a).div ((hasDerivAt_id' R).pow 2)
    (show R ^ 2 ≠ 0 by positivity) using 1
  norm_num
  field_simp

private theorem const_div_cube (a : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun t => a / t ^ 3) (-3 * a / R ^ 4) R := by
  convert! (hasDerivAt_const R a).div ((hasDerivAt_id' R).pow 3)
    (show R ^ 3 ≠ 0 by positivity) using 1
  norm_num
  field_simp

private theorem partnerPrimitive_deriv (h : Critical ξ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (partnerPrimitive ξ) (6 * alpha ξ * (R ^ 2 * partnerVarIntegrand ξ R)) R := by
  have h₁ := const_div_square (-ξ * rho ξ ^ 2 * (1 - 2 * Real.exp (-ξ))) hR
  have h₂ := (const_div_square (ξ * rho ξ ^ 2) hR).exp.const_mul (Real.exp (-ξ) ^ 2)
  have h₃ := const_div_cube (2 * alpha ξ * rho ξ ^ 6) hR
  convert! (h₁.sub h₂).add h₃ using 1
  rw [partnerVarIntegrand]
  have ha := h.alpha_mul
  set r := rho ξ
  set a := alpha ξ
  set w := Real.exp (-ξ)
  set e := Real.exp (ξ * r ^ 2 / R ^ 2)
  rw [← ha]
  field_simp
  ring

private theorem partnerPrimitive_diff (h : Critical ξ) :
    partnerPrimitive ξ 1 - partnerPrimitive ξ (rho ξ) = partnerVar ξ := by
  have hρ := h.rho_pos
  have he : ξ * rho ξ ^ 2 / rho ξ ^ 2 = ξ := mul_div_cancel_right₀ _ (by positivity)
  rw [partnerPrimitive, partnerPrimitive, he, partnerVar]
  simp only [one_pow, div_one]
  field_simp
  ring

theorem integral_partnerVar (h : Critical ξ) :
    6 * alpha ξ * (∫ R in rho ξ..(1:ℝ), R ^ 2 * partnerVarIntegrand ξ R) = partnerVar ξ := by
  have hpos : ∀ R ∈ [[rho ξ, (1:ℝ)]], 0 < R := by
    rw [uIcc_of_le h.rho_lt_one.le]
    exact fun _ hR => lt_of_lt_of_le h.rho_pos hR.1
  have hc : ContinuousOn (fun R => 6 * alpha ξ * (R ^ 2 * partnerVarIntegrand ξ R))
      [[rho ξ, 1]] := by
    intro R hR
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).mul
      (continuousAt_partnerVarIntegrand ξ (hpos R hR)))).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun R hR => h.partnerPrimitive_deriv (hpos R hR))
    (hc.intervalIntegrable)).trans h.partnerPrimitive_diff

/-- The same variance in physical peeling time. The factor `2` counts the two
successive selections of partner positions in each step. -/
theorem integral_partnerVar_time (h : Critical ξ) {R : ℝ → ℝ}
    (hzero : R 0 = 1) (hstop : R (stopFrac ξ) = rho ξ)
    (hpos : ∀ t ∈ Icc 0 (stopFrac ξ), 0 < R t)
    (hd : ∀ t ∈ Icc 0 (stopFrac ξ), HasDerivAt R (-1 / (3 * alpha ξ * R t ^ 2)) t) :
    2 * (∫ t in (0:ℝ)..stopFrac ξ, partnerVarIntegrand ξ (R t)) = partnerVar ξ := by
  have hp : ∀ t ∈ [[0, stopFrac ξ]], 0 < R t := by
    rwa [uIcc_of_le h.stopFrac_pos.le]
  have hd' : ∀ t ∈ [[0, stopFrac ξ]], HasDerivAt R (-1 / (3 * alpha ξ * R t ^ 2)) t := by
    rwa [uIcc_of_le h.stopFrac_pos.le]
  have hc : ContinuousOn (fun t => 2 * partnerVarIntegrand ξ (R t)) [[0, stopFrac ξ]] := by
    intro t ht
    exact (continuousAt_const.mul ((continuousAt_partnerVarIntegrand ξ (hp t ht)).comp
      (hd' t ht).continuousAt)).continuousWithinAt
  have hderiv : ∀ t ∈ [[0, stopFrac ξ]],
      HasDerivAt (fun u => -partnerPrimitive ξ (R u)) (2 * partnerVarIntegrand ξ (R t)) t := by
    intro t ht
    have hr := hp t ht
    have ha := h.alpha_pos
    convert! ((h.partnerPrimitive_deriv hr).comp t (hd' t ht)).neg using 1
    field_simp
    ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable, hzero, hstop,
    neg_sub_neg, h.partnerPrimitive_diff]

/-- The integral indexed by the number of partner draws per site. -/
theorem integral_partnerVar_draw (h : Critical ξ) {R : ℝ → ℝ}
    (hzero : R 0 = 1) (hstop : R (stopFrac ξ) = rho ξ)
    (hpos : ∀ t ∈ Icc 0 (stopFrac ξ), 0 < R t)
    (hd : ∀ t ∈ Icc 0 (stopFrac ξ), HasDerivAt R (-1 / (3 * alpha ξ * R t ^ 2)) t) :
    (∫ z in (0:ℝ)..2 * stopFrac ξ, partnerVarIntegrand ξ (R (z / 2))) = partnerVar ξ := by
  rw [intervalIntegral.integral_comp_div (fun u => partnerVarIntegrand ξ (R u))
    (by norm_num : (2:ℝ) ≠ 0), zero_div, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    smul_eq_mul]
  exact h.integral_partnerVar_time hzero hstop hpos hd

/-- The variance obtained from the first and second occupancy moments at a throw. -/
theorem initVar_of_moments (h : Critical ξ) (z : ℝ) :
    (rho ξ ^ 2 * Real.exp (-(rho ξ ^ 2) * (3 * alpha ξ - z))) ^ 2 *
      (Real.exp (-(2 * rho ξ ^ 2 - (rho ξ ^ 2) ^ 2) * z) -
        Real.exp (-(rho ξ ^ 2) * z) ^ 2) = initVarIntegrand ξ z := by
  let b := rho ξ ^ 2
  let t := 3 * alpha ξ
  have hx : t * b = ξ := h.alpha_mul
  have h₁ : Real.exp (-b * (t - z)) ^ 2 * Real.exp (-(2 * b - b ^ 2) * z) =
      Real.exp (-2 * ξ) * Real.exp (b ^ 2 * z) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp]
    linear_combination -2 * hx
  have h₂ : Real.exp (-b * (t - z)) ^ 2 * Real.exp (-b * z) ^ 2 = Real.exp (-2 * ξ) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp]
    linear_combination -2 * hx
  rw [initVarIntegrand, show rho ξ ^ 4 = b ^ 2 by unfold b; ring,
    mul_pow, mul_assoc, mul_sub, h₁, h₂]
  ring

variable {R t b μ : ℝ}

theorem partner_product (h : Critical ξ) (hr : 0 < R) (hb : b = rho ξ ^ 2 / R ^ 2)
    (hμ : μ = 3 * alpha ξ * R ^ 2) : μ * b = ξ := by
  rw [hμ, hb, ← mul_div_assoc, mul_assoc, mul_comm (R ^ 2), ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity : R ^ 2 ≠ 0)]
  exact h.alpha_mul

/-- The limiting first moment of the decrement at one partner draw. -/
theorem partner_first (h : Critical ξ) (hr : 0 < R) (ht : alpha ξ - t = alpha ξ * R ^ 3)
    (hb : b = rho ξ ^ 2 / R ^ 2) (hμ : μ = 3 * alpha ξ * R ^ 2) :
    μ / (3 * (alpha ξ - t)) * b * (1 - Real.exp (-(μ * b))) = rho ξ ^ 3 / R ^ 3 := by
  have ha := h.alpha_pos
  have hm := h.partner_product hr hb hμ
  rw [hm, exp_neg, sub_sub_cancel, hμ, ht, hb]
  field_simp

/-- The limiting second moment of the decrement at one partner draw. -/
theorem partner_second (h : Critical ξ) (hr : 0 < R) (ht : alpha ξ - t = alpha ξ * R ^ 3)
    (hb : b = rho ξ ^ 2 / R ^ 2) (hμ : μ = 3 * alpha ξ * R ^ 2) :
    μ / (3 * (alpha ξ - t)) * b ^ 2 *
      (1 - 2 * Real.exp (-(μ * b)) + Real.exp (-(μ * (2 * b - b ^ 2)))) =
    rho ξ ^ 4 / R ^ 5 *
      (1 - 2 * Real.exp (-ξ) + Real.exp (-ξ) ^ 2 * Real.exp (ξ * rho ξ ^ 2 / R ^ 2)) := by
  have ha := h.alpha_pos
  have hm := h.partner_product hr hb hμ
  have he : Real.exp (-(μ * (2 * b - b ^ 2))) =
      Real.exp (-ξ) ^ 2 * Real.exp (ξ * rho ξ ^ 2 / R ^ 2) := by
    rw [sq (Real.exp (-ξ)), ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp,
      mul_div_assoc, ← hb]
    linear_combination (b - 2) * hm
  rw [he, hm, hμ, ht, hb]
  congr 1
  field_simp

theorem partnerVar_of_moments (h : Critical ξ) (hr : 0 < R)
    (ht : alpha ξ - t = alpha ξ * R ^ 3)
    (hb : b = rho ξ ^ 2 / R ^ 2) (hμ : μ = 3 * alpha ξ * R ^ 2) :
    μ / (3 * (alpha ξ - t)) * b ^ 2 *
      (1 - 2 * Real.exp (-(μ * b)) + Real.exp (-(μ * (2 * b - b ^ 2)))) -
    (μ / (3 * (alpha ξ - t)) * b * (1 - Real.exp (-(μ * b)))) ^ 2 =
    partnerVarIntegrand ξ R := by
  rw [h.partner_first hr ht hb hμ, h.partner_second hr ht hb hμ]
  rfl

end Critical
end Quantum3SAT
