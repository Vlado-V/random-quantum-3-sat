/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Chain
public import Quantum3SAT.ProbBasic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential bounds from a chain of finite marginals -/
@[expose] public section
open Finset Real Filter Topology
open scoped BigOperators
namespace Quantum3SAT
namespace Chain

variable {Ω S V : Type} [Fintype Ω] [Fintype V] {K : ℕ} {X : ℕ → Ω → S}
  {p : ℕ → S → V → ℝ} {step : ℕ → S → V → S} {F : ℕ → S → ℝ} {d C m r t : ℝ}

/-- Quadratic upper estimate for one tilted jump, with either sign of the tilt. -/
theorem tilt_jump {z : ℝ} (hr : r * C ≤ 1) (ht : |t| ≤ r) (hz : |z| ≤ C) :
    exp (t * z) ≤ 1 + (r * C)^2 + t * z := by
  have h : |t * z| ≤ r * C := by
    rw [abs_mul]
    exact mul_le_mul ht hz (abs_nonneg _) ((abs_nonneg _).trans ht)
  have hh : (t * z)^2 ≤ (r * C)^2 := by
    rw [← sq_abs (t * z)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have H := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h.trans hr))
  linarith

/-- The tilted increment has a uniform exponential moment on every state in
the support of the current marginal. -/
theorem tilt_step (h : Chain K X p step)
    (hr : r * C ≤ 1) (ht : |t| ≤ r) (i : ℕ) (hi : i < K) (w : Ω)
    (hb : ∀ a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hd : |drift p step F i (X i w)| ≤ m) :
    ∑ a, p i (X i w) a * exp (t * change step F i (X i w) a) ≤
      exp (r * m + (r * C)^2) := by
  have htd : t * drift p step F i (X i w) ≤ r * m := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ht hd (abs_nonneg _) ((abs_nonneg _).trans ht)
  calc
    _ ≤ ∑ a, (p i (X i w) a * (1 + (r * C)^2) +
        t * (p i (X i w) a * change step F i (X i w) a)) := by
      apply sum_le_sum
      intro a _
      rcases (h.nonneg i hi w a).eq_or_lt with ha | ha
      · simp [← ha]
      · rw [mul_left_comm t, ← mul_add]
        exact mul_le_mul_of_nonneg_left (tilt_jump hr ht (hb a ha)) ha.le
    _ = 1 + (r * C)^2 + t * drift p step F i (X i w) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, h.total i hi w, one_mul]
      rfl
    _ ≤ r * m + (r * C)^2 + 1 := by linarith
    _ ≤ _ := add_one_le_exp _

/-- Iterating against the marginal identities needs neither a filtration nor
any independence beyond the one-step kernel. -/
theorem tilt_sum (h : Chain K X p step) (hstart : ∀ w, F 0 (X 0 w) = d)
    (hstep : ∀ i < K, ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hmean : ∀ i < K, ∀ w, |drift p step F i (X i w)| ≤ m)
    (hr : r * C ≤ 1) (ht : |t| ≤ r) (j : ℕ) (hj : j ≤ K) :
    ∑ w, exp (t * (F j (X j w) - d)) ≤
      Fintype.card Ω * exp (j * (r * m + (r * C)^2)) := by
  let B := r * m + (r * C)^2
  induction j with
  | zero => simp [hstart]
  | succ i ih =>
    have hi : i < K := hj
    have htr := h.transition i hi (fun s => exp (t * (F (i+1) s - d)))
    refine htr.le.trans ?_
    calc
      _ ≤ ∑ w, exp (t * (F i (X i w) - d)) * exp B := by
        apply sum_le_sum
        intro w _
        have hstep' := h.tilt_step hr ht i hi w (hstep i hi w) (hmean i hi w)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hstep' (exp_pos _).le)
        rw [mul_sum]
        apply sum_le_sum
        intro a _
        rw [mul_left_comm (exp _), ← exp_add]
        apply le_of_eq
        congr 2
        unfold change
        ring
      _ ≤ Fintype.card Ω * exp (i * B) * exp B := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ih hi.le) (exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← exp_add, Nat.cast_succ, add_mul, one_mul]

/-- Either sign of the exponential handles the corresponding tail. -/
theorem tilt_indicator (A y : ℝ) (hr : 0 ≤ r) :
    (if A < |y| then (1 : ℝ) else 0) ≤
      exp (-(r * A)) * (exp (r * y) + exp (-r * y)) := by
  split_ifs with ha
  · have hh : 1 ≤ exp (-(r * A)) * exp (r * |y|) := by
      rw [← exp_add, one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left ha.le hr]
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hy, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  · positivity

/-- Two-sided Azuma bound with a possible deterministic error in the drift. -/
theorem azuma_exp [Nonempty Ω] (h : Chain K X p step) (hstart : ∀ w, F 0 (X 0 w) = d)
    (hstep : ∀ i < K, ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C)
    (hmean : ∀ i < K, ∀ w, |drift p step F i (X i w)| ≤ m)
    (hr : 0 ≤ r) (hsmall : r * C ≤ 1) (A : ℝ) :
    pr (fun w => A < |F K (X K w) - d|) ≤
      2 * exp (K * (r * m + (r * C)^2) - r * A) := by
  have hp := h.tilt_sum hstart hstep hmean hsmall (abs_of_nonneg hr).le K le_rfl
  have hn := h.tilt_sum hstart hstep hmean hsmall
    (show |-r| ≤ r by rw [abs_neg, abs_of_nonneg hr]) K le_rfl
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [pr_eq_sum, div_le_iff₀ hΩ]
  calc
    _ ≤ ∑ w, exp (-(r * A)) *
        (exp (r * (F K (X K w) - d)) + exp (-r * (F K (X K w) - d))) :=
      sum_le_sum fun _ _ => tilt_indicator _ _ hr
    _ ≤ exp (-(r * A)) * (Fintype.card Ω * exp (K * (r * m + (r * C)^2)) +
        Fintype.card Ω * exp (K * (r * m + (r * C)^2))) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hp hn) (exp_pos _).le
    _ = _ := by
      rw [sub_eq_add_neg, exp_add]
      ring

end Chain
end Quantum3SAT
