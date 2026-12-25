/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalShiftBasic
public import Quantum3SAT.ScoreTimeBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic crossing of the light-load curve

On the peeling interval the exponential is Lipschitz with constant 0.15
as a function of the load parameter. Its variation with the radius
therefore has coefficient at most 0.9. The linear radius term controls
the sign even after the density perturbation.
-/

@[expose] public section
namespace Quantum3SAT
variable {ξ a u δ : ℝ}

private theorem stop_exp_sub {x y : ℝ} (hx : 2 ≤ x) :
    Real.exp (-x) - Real.exp (-y) ≤ 0.15 * |x-y| := by
  have hb : Real.exp (-x) ≤ 0.15 := by
    have h₁ : Real.exp (-1) ≤ 0.38 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    calc
      _ ≤ Real.exp (-1 + -1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1) * Real.exp (-1) := Real.exp_add _ _
      _ ≤ (0.38:ℝ) * 0.38 := by gcongr
      _ ≤ _ := by norm_num
  have hep : Real.exp (-x) * (x-y+1) ≤ Real.exp (-y) := by
    calc
      _ ≤ Real.exp (-x) * Real.exp (x-y) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show -x+(x-y) = -y by ring]
  calc
    _ ≤ Real.exp (-x) * (-(x-y)) := by linarith
    _ ≤ Real.exp (-x) * |x-y| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)

private theorem stop_exp_abs {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ 0.15 * |x-y| := by
  have hr := stop_exp_sub (y := x) hy
  rw [abs_sub_comm] at hr
  exact abs_le.mpr ⟨by linarith, stop_exp_sub hx⟩

private theorem stop_scalar {p d e t L : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hp' : p ≤ 3)
    (hd : |p*d-t| ≤ δ) (he : |e| ≤ 0.45*δ + 0.9*|d|) (hl : 2 ≤ L)
    (ht : 1000*δ < t) : δ < L*(d+e) := by
  have h : 300*δ < d := by
    by_contra! hneg
    linarith [(abs_le.mp hd).1, mul_le_mul_of_nonneg_left hneg hp,
      mul_le_mul_of_nonneg_right hp' hδ.le]
  rw [abs_of_pos (by linarith : 0 < d)] at he
  have hg : δ < d + e := by linarith [(abs_le.mp he).1]
  linarith [mul_le_mul_of_nonneg_right hl (hδ.trans hg).le]

private theorem stop_factor (ξ : ℝ) (ha : 0 < a) (hu : u < a) :
    3*(a-u) - target true (lam a u) =
      lam a u * ((radius a u - rho ξ) + (Real.exp (-lam a u) - Real.exp (-ξ))) := by
  rw [radius_remaining ha hu.le]
  simp only [target, ite_true, lam, rho]
  ring

private theorem stop_bounds (hc : Critical ξ) (ha : 0.91 ≤ a) (ha' : a ≤ 0.93)
    (hu : 0 ≤ u) (hu' : u ≤ 0.31) (hclose : |a - alpha ξ| ≤ δ) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 3 ∧
      |p * (radius a u - rho ξ) - (stopFrac ξ - u)| ≤ δ ∧
      |Real.exp (-lam a u) - Real.exp (-ξ)| ≤ 0.45*δ + 0.9*|radius a u - rho ξ| ∧
      2 ≤ lam a u := by
  have ha₀ : 0 < a := by linarith
  have hua : u < a := by linarith
  have hρ := hc.rho_pos
  have hρ' := hc.rho_lt_one.le
  have hr := radius_pos ha₀ hua
  have hr' := radius_le_one ha₀ hu hua.le
  have hl := (lam_window_bounds ha ha' hu hu').1
  refine ⟨a * (radius a u ^ 2 + radius a u * rho ξ + rho ξ ^ 2), by positivity, ?_, ?_, ?_, hl⟩
  · refine le_trans ?_ (by norm_num : (1:ℝ) * (1^2 + 1*1 + 1^2) ≤ 3)
    gcongr
    linarith
  · rw [hc.radius_factor ha₀ hua, add_sub_cancel_left, abs_mul]
    have ht : 0 ≤ 1 - rho ξ ^ 3 := sub_nonneg.mpr (pow_le_one₀ hρ.le hρ')
    rw [abs_of_nonneg ht]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (by positivity))).trans hclose
  · linarith [stop_exp_abs hl hc.two_lt.le, hc.lam_bound ha₀ hu hua]

/-- Before the buffered stopping interval the predicted light load is
strictly larger than the concentration error. -/
theorem Critical.stop_early (hc : Critical ξ) (ha : 0.91 ≤ a) (ha' : a ≤ 0.93)
    (hu : 0 ≤ u) (hu' : u ≤ 0.31) (hδ : 0 < δ) (hclose : |a - alpha ξ| ≤ δ)
    (ht : u < stopFrac ξ - 1000*δ) :
    δ < 3*(a-u) - target true (lam a u) := by
  obtain ⟨p, hp, hp', hd, he, hl⟩ := stop_bounds hc ha ha' hu hu' hclose
  rw [stop_factor ξ (by linarith : 0 < a) (by linarith : u < a)]
  exact stop_scalar hδ hp hp' hd he hl (by linarith)

/-- After the buffered stopping interval the predicted light load is
negative by more than the concentration error. -/
theorem Critical.stop_late (hc : Critical ξ) (ha : 0.91 ≤ a) (ha' : a ≤ 0.93)
    (hu : 0 ≤ u) (hu' : u ≤ 0.31) (hδ : 0 < δ) (hclose : |a - alpha ξ| ≤ δ)
    (ht : stopFrac ξ + 1000*δ < u) :
    3*(a-u) - target true (lam a u) < -δ := by
  obtain ⟨p, hp, hp', hd, he, hl⟩ := stop_bounds hc ha ha' hu hu' hclose
  rw [stop_factor ξ (by linarith : 0 < a) (by linarith : u < a), ← neg_lt_neg_iff,
    neg_neg, ← mul_neg, neg_add]
  apply stop_scalar (t := -(stopFrac ξ - u)) hδ hp hp' _ _ hl (by linarith)
  · rw [mul_neg, neg_sub_neg, abs_sub_comm]
    exact hd
  · simpa only [abs_neg] using he

end Quantum3SAT
