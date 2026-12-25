/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CLTCDF
import Mathlib.Analysis.Complex.Exponential

/-! # Characteristic-function error at a single transition -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.Chain

variable {V : Type} [Fintype V]

@[simp] theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase, Complex.norm_exp]

@[simp] theorem phase_zero (t : ℝ) : phase t 0 = 1 := by simp [phase]

theorem phase_add (t x y : ℝ) : phase t (x + y) = phase t x * phase t y := by
  simp [phase, mul_add, add_mul, Complex.exp_add]

theorem damp_norm_le {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : ‖damp t x‖ ≤ 1 := by
  rw [damp, Complex.norm_exp, Real.exp_le_one_iff, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx

@[simp] theorem damp_zero (t : ℝ) : damp t 0 = 1 := by simp [damp]

theorem damp_add (t x y : ℝ) : damp t (x + y) = damp t x * damp t y := by
  simp [damp, mul_add, Complex.exp_add]

private noncomputable def quad (t x : ℝ) : ℂ :=
  1 + (t : ℂ) * Complex.I * x - Complex.ofReal (t ^ 2 / 2) * Complex.ofReal (x ^ 2)

private lemma phase_taylor {t x C : ℝ} (hx : |x| ≤ C) (ht : |t| * C ≤ 1) :
    ‖phase t x - quad t x‖ ≤ (|t| * C) ^ 3 := by
  let z : ℂ := (t : ℂ) * x * Complex.I
  have hz : ‖z‖ ≤ |t| * C := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have he : quad t x = ∑ j ∈ range 3, z ^ j / j.factorial := by
    norm_num [sum_range_succ, Nat.factorial, z, quad, mul_pow, Complex.I_sq]
    ring
  rw [he, phase, Complex.ofReal_mul]
  refine (Complex.exp_bound (hz.trans ht) (n := 3) (by decide)).trans ?_
  calc
    _ ≤ ‖z‖ ^ 3 := by
      apply mul_le_of_le_one_right (by positivity)
      norm_num [Nat.factorial]
    _ ≤ _ := by gcongr

private lemma damp_taylor {t v C : ℝ} (hv : 0 ≤ v) (hb : v ≤ C)
    (ht : t ^ 2 / 2 * C ≤ 1) :
    ‖damp t v - (1 - Complex.ofReal (t ^ 2 / 2) * v)‖ ≤ (t ^ 2 / 2 * C) ^ 2 := by
  let z := Complex.ofReal (-(t ^ 2 / 2) * v)
  have hz : ‖z‖ ≤ t ^ 2 / 2 * C := by
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2), abs_of_nonneg hv]
    gcongr
  have he : damp t v - (1 - Complex.ofReal (t ^ 2 / 2) * v) =
      Complex.exp z - 1 - z := by
    unfold damp z
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [he]
  exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans ht)).trans (by gcongr)

private lemma weighted_quad (t : ℝ) {p : V → ℝ} (hp : ∑ a, p a = 1) (x : V → ℝ) :
    (∑ a, (p a : ℂ) * quad t (x a)) =
      1 + (t : ℂ) * Complex.I * Complex.ofReal (∑ a, p a * x a)
        - Complex.ofReal (t ^ 2 / 2) * Complex.ofReal (∑ a, p a * (x a) ^ 2) := by
  have h : (1 : ℂ) = ∑ a, (p a : ℂ) := by rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]
  rw [h, Complex.ofReal_sum, Complex.ofReal_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  unfold quad
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private lemma weighted_taylor {t C : ℝ} {p x : V → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (hx : ∀ a, 0 < p a → |x a| ≤ C) (ht : |t| * C ≤ 1) :
    ‖(∑ a, (p a : ℂ) * phase t (x a)) - ∑ a, (p a : ℂ) * quad t (x a)‖ ≤
      (|t| * C) ^ 3 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, p a * (|t| * C) ^ 3 := by
      refine sum_le_sum ?_
      intro a _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp a)]
      rcases (hp a).eq_or_lt with he | ha
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (phase_taylor (hx a ha) ht) ha.le
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-- Uniform one-step remainder with increment bound `C` and drift bound `B`. -/
noncomputable def oneError (t C B : ℝ) : ℝ :=
  (|t| * C) ^ 3 + |t| * B + (t ^ 2 / 2 * C) ^ 2

private lemma quad_diff_le {t b m v B : ℝ} (hb : |b| ≤ B) (hm : 0 ≤ m) :
    ‖(1 + (t : ℂ) * Complex.I * b - Complex.ofReal (t ^ 2 / 2) * m) -
      (1 - Complex.ofReal (t ^ 2 / 2) * (max v 0 : ℝ))‖ ≤
      |t| * B + t ^ 2 / 2 * |m - v| := by
  have h : |m - max v 0| ≤ |m - v| := by
    simpa only [max_eq_left hm] using abs_max_sub_max_le_abs m v 0
  have he : (1 + (t : ℂ) * Complex.I * b - Complex.ofReal (t ^ 2 / 2) * m) -
      (1 - Complex.ofReal (t ^ 2 / 2) * (max v 0 : ℝ)) =
      (t : ℂ) * Complex.I * b - Complex.ofReal (t ^ 2 / 2) * Complex.ofReal (m - max v 0) := by
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
  gcongr

/-- The second raw moment may vary with the state. Any deterministic real
template `v` gives a contractive comparison factor after projection onto the
nonnegative reals. The cost is controlled by the original moment error. -/
theorem local_characteristic_bound {p x : V → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) {t C B v : ℝ}
    (hx : ∀ a, 0 < p a → |x a| ≤ C) (hd : |∑ a, p a * x a| ≤ B)
    (hv : |v| ≤ C) (ht : |t| * C ≤ 1) (ht' : t ^ 2 / 2 * C ≤ 1) :
    ‖(∑ a, (p a : ℂ) * phase t (x a)) - damp t (max v 0)‖ ≤
      oneError t C B + t ^ 2 / 2 * |(∑ a, p a * (x a) ^ 2) - v| := by
  have hb : max v 0 ≤ C := (max_le (le_abs_self _) (abs_nonneg _)).trans hv
  have hm : 0 ≤ ∑ a, p a * (x a) ^ 2 :=
    sum_nonneg (fun a _ => mul_nonneg (hp a) (sq_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ a, (p a : ℂ) * quad t (x a)) _).trans ?_
  apply le_trans (add_le_add (weighted_taylor hp h1 hx ht) le_rfl)
  rw [weighted_quad _ h1]
  have h₂ := norm_sub_le_norm_sub_add_norm_sub
    (1 + (t : ℂ) * Complex.I * Complex.ofReal (∑ a, p a * x a)
        - Complex.ofReal (t ^ 2 / 2) * Complex.ofReal (∑ a, p a * (x a) ^ 2))
    (1 - Complex.ofReal (t ^ 2 / 2) * (max v 0 : ℝ)) (damp t (max v 0))
  have h₃ := damp_taylor (le_max_right v 0) hb ht'
  rw [norm_sub_rev] at h₃
  refine (add_le_add le_rfl (h₂.trans (add_le_add (quad_diff_le hd hm) h₃))).trans ?_
  unfold oneError
  exact le_of_eq (by ring)

end Quantum3SAT.Chain
