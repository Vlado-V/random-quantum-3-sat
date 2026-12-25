/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CLTFinite

/-! # Variance and remainders at the central-limit scale -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.Chain

variable {Ω S V : Type} [Fintype Ω] [Fintype V] {K : ℕ}
  {X : ℕ → Ω → S} {p : ℕ → S → V → ℝ} {step : ℕ → S → V → S}
  {F : ℕ → S → ℝ} {d : ℝ}

theorem scaled_bound [Nonempty Ω] (h : Chain K X p step)
    {n : ℕ} {t C : ℝ} {v : ℕ → ℝ} (hC : 0 < C)
    (h0 : ∀ w, F 0 (X 0 w) = d) (hK : (K : ℝ) ≤ C * n)
    (hx : ∀ i < K, ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hd : ∀ i < K, ∀ w, |drift p step F i (X i w)| ≤ C / n)
    (hv : ∀ i < K, |v i| ≤ C)
    (ht : |t / Real.sqrt n| * C ≤ 1) (ht' : (t / Real.sqrt n) ^ 2 / 2 * C ≤ 1) :
    ‖empirical (fun w => (F K (X K w) - d) / Real.sqrt n) t -
      damp t ((∑ i ∈ range K, max (v i) 0) / n)‖ ≤
      C * (n * oneError (t / Real.sqrt n) C (C / n)) +
        t ^ 2 / 2 * ((∑ i ∈ range K, meanError X p step F i (v i)) / n) := by
  have he : empirical (fun w => (F K (X K w) - d) / Real.sqrt n) t =
      empirical (fun w => F K (X K w) - d) (t / Real.sqrt n) := by
    simp only [empirical, phase, div_mul_eq_mul_div, mul_div_assoc]
  have he' (b : ℝ) : damp t (b / n) = damp (t / Real.sqrt n) b := by
    unfold damp
    rw [div_pow, Real.sq_sqrt (by positivity)]
    congr 2
    ring
  rw [he, he']
  refine (h.empirical_bound h0 hx hd hv ht ht').trans ?_
  rw [div_pow, Real.sq_sqrt (by positivity), ← mul_assoc C]
  refine add_le_add (mul_le_mul_of_nonneg_right hK ?_) (le_of_eq (by ring))
  unfold oneError
  positivity

private lemma oneError_scale (t C s : ℝ) (hs : 0 < s) :
    s ^ 2 * oneError (t / s) C (C / s ^ 2) =
      ((|t| * C) ^ 3 + |t| * C) / s + (t ^ 2 / 2 * C) ^ 2 / s ^ 2 := by
  unfold oneError
  rw [abs_div, abs_of_pos hs]
  field_simp

lemma oneError_tendsto (t C : ℝ) :
    Tendsto (fun n : ℕ => n * oneError (t / Real.sqrt n) C (C / n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := tendsto_const_nhds (x := (|t| * C) ^ 3 + |t| * C) |>.div_atTop hs
  have h₂ := tendsto_const_nhds (x := (t ^ 2 / 2 * C) ^ 2) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [← add_zero (0 : ℝ)]
  refine (h₁.add h₂).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := oneError_scale t C (Real.sqrt n) (by positivity)
  rw [Real.sq_sqrt (by positivity)] at he
  exact he.symm

lemma eventually_small_frequency (t C : ℝ) : ∀ᶠ n : ℕ in atTop,
    |t / Real.sqrt n| * C ≤ 1 ∧ (t / Real.sqrt n) ^ 2 / 2 * C ≤ 1 := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := t) |>.div_atTop hs
  exact ((h.abs.mul_const C).eventually (ge_mem_nhds (by simp))).and
    ((((h.pow 2).div_const 2).mul_const C).eventually (ge_mem_nhds (by norm_num)))

end Quantum3SAT.Chain
