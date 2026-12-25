/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Chain
public import Quantum3SAT.CLTTaylor

/-! # Finite-row characteristic-function comparison -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.Chain

variable {Ω S V : Type} [Fintype Ω] [Fintype V] {K i : ℕ}
  {X : ℕ → Ω → S} {p : ℕ → S → V → ℝ} {step : ℕ → S → V → S}
  {F : ℕ → S → ℝ} {d : ℝ}

lemma complex_transition (h : Chain K X p step) (hi : i < K) (f : S → ℂ) :
    ∑ w, f (X (i+1) w) = ∑ w, ∑ a, (p i (X i w) a : ℂ) * f (step i (X i w) a) := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h.transition i hi (fun s => (f s).re)
  · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using h.transition i hi (fun s => (f s).im)

/-- Mean absolute error of the deterministic model of the second moment. -/
noncomputable def meanError (X : ℕ → Ω → S) (p : ℕ → S → V → ℝ)
    (step : ℕ → S → V → S) (F : ℕ → S → ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  (∑ w, |secondMoment p step F i (X i w) - v|) / Fintype.card Ω

private lemma one_transition (h : Chain K X p step) (hi : i < K)
    {t C B v : ℝ} (w : Ω)
    (hx : ∀ a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hd : |drift p step F i (X i w)| ≤ B)
    (hv : |v| ≤ C) (ht : |t| * C ≤ 1) (ht' : t ^ 2 / 2 * C ≤ 1) :
    ‖(∑ a, (p i (X i w) a : ℂ) * phase t (F (i+1) (step i (X i w) a) - d)) -
      phase t (F i (X i w) - d) * damp t (max v 0)‖ ≤
      oneError t C B + t ^ 2 / 2 * |secondMoment p step F i (X i w) - v| := by
  have he (a : V) :
      phase t (F (i+1) (step i (X i w) a) - d) =
        phase t (F i (X i w) - d) * phase t (change step F i (X i w) a) := by
    rw [← phase_add, change]
    congr 1
    ring
  simp_rw [he, mul_left_comm (↑(p i (X i w) _) : ℂ) (phase t (F i (X i w) - d))]
  rw [← mul_sum, ← mul_sub, norm_mul, norm_phase, one_mul]
  exact local_characteristic_bound (h.nonneg i hi w) (h.total i hi w) hx hd hv ht ht'

lemma empirical_step [Nonempty Ω] (h : Chain K X p step) (hi : i < K)
    {t C B v : ℝ}
    (hx : ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hd : ∀ w, |drift p step F i (X i w)| ≤ B)
    (hv : |v| ≤ C) (ht : |t| * C ≤ 1) (ht' : t ^ 2 / 2 * C ≤ 1) :
    ‖empirical (fun w => F (i+1) (X (i+1) w) - d) t -
      empirical (fun w => F i (X i w) - d) t * damp t (max v 0)‖ ≤
      oneError t C B + t ^ 2 / 2 * meanError X p step F i v := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold empirical
  rw [div_mul_eq_mul_div, ← sub_div, norm_div, Complex.norm_natCast,
    h.complex_transition hi (fun s => phase t (F (i+1) s - d)), sum_mul, ← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum (fun w _ => one_transition (d := d) h hi w (hx w) (hd w) hv ht ht')))
    (by positivity : 0 ≤ (Fintype.card Ω : ℝ))).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, meanError]
  exact le_of_eq (by field_simp)

private lemma contractive_telescope {φ : ℕ → ℂ} {v e : ℕ → ℝ} {t : ℝ}
    (h0 : φ 0 = 1) (h : ∀ i < K, ‖φ (i+1) - φ i * damp t (max (v i) 0)‖ ≤ e i) :
    ‖φ K - damp t (∑ i ∈ range K, max (v i) 0)‖ ≤ ∑ i ∈ range K, e i := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
    rw [sum_range_succ, damp_add, sum_range_succ, add_comm _ (e K)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (φ K * damp t (max (v K) 0)) _).trans ?_
    refine add_le_add (h K (Nat.lt_succ_self K)) ?_
    rw [← sub_mul, norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (damp_norm_le (le_max_right _ _) _))
    exact ih (fun i hi => h i (by omega))

/-- Non-asymptotic bound. The deterministic factors telescope, and errors
from previous times do not grow because those factors have norm at most one. -/
theorem empirical_bound [Nonempty Ω] (h : Chain K X p step)
    {t C B : ℝ} {v : ℕ → ℝ}
    (h0 : ∀ w, F 0 (X 0 w) = d)
    (hx : ∀ i < K, ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hd : ∀ i < K, ∀ w, |drift p step F i (X i w)| ≤ B)
    (hv : ∀ i < K, |v i| ≤ C) (ht : |t| * C ≤ 1) (ht' : t ^ 2 / 2 * C ≤ 1) :
    ‖empirical (fun w => F K (X K w) - d) t - damp t (∑ i ∈ range K, max (v i) 0)‖ ≤
      K * oneError t C B + t ^ 2 / 2 * ∑ i ∈ range K, meanError X p step F i (v i) := by
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let φ : ℕ → ℂ := fun i => empirical (fun w => F i (X i w) - d) t
  have hφ : φ 0 = 1 := by simp [φ, empirical, h0, hc]
  have hb := contractive_telescope (K := K) hφ (fun i hi =>
    h.empirical_step (d := d) hi (hx i hi) (hd i hi) (hv i hi) ht ht')
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hb
  exact hb

/-- Clipping a signed template cannot increase the discrepancy by more than
the mean absolute error, since second moments are nonnegative. -/
lemma clip_le [Nonempty Ω] (h : Chain K X p step) (F : ℕ → S → ℝ) (v : ℕ → ℝ) :
    ∑ i ∈ range K, max (v i) 0 ≤
      (∑ i ∈ range K, v i) + ∑ i ∈ range K, meanError X p step F i (v i) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [add_comm, ← sub_le_iff_le_add, meanError, le_div_iff₀ (by positivity)]
  rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro w _
  have hm : 0 ≤ secondMoment p step F i (X i w) :=
    sum_nonneg (fun a _ => mul_nonneg (h.nonneg i (mem_range.mp hi) w a) (sq_nonneg _))
  rw [← max_sub_sub_right, sub_self]
  exact max_le (abs_nonneg _) ((sub_le_sub_right hm _).trans (le_abs_self _))

end Quantum3SAT.Chain
