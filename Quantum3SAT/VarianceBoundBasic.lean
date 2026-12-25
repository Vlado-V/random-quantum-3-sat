/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Quantum3SAT.ProbBasic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Averaging errors along the stopped exploration

Only active steps need a sharp estimate for their second moments.
For trajectories that stop near the deterministic horizon, the remaining
inactive steps contribute at most a bounded error times the clock mismatch.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT
namespace StoppedError

variable {n K H J : ℕ} {δ τ C : ℝ} {Ω : Type} [Fintype Ω]

private theorem path_le {e : ℕ → ℝ} (h : ∀ i < K, e i ≤ C) :
    ∑ i ∈ range K, e i ≤ (K:ℝ) * C := by
  simpa only [card_range, nsmul_eq_mul] using
    sum_le_card_nsmul (range K) e C (fun i hi => h i (mem_range.mp hi))

private theorem stopped_path_le {e : ℕ → ℝ} (hd : 0 ≤ δ) (h : ∀ i < K, e i ≤ C)
    (hg : ∀ i < K, i < J → e i ≤ δ) :
    ∑ i ∈ range K, e i ≤ (K:ℝ) * δ + (↑(K-J:ℕ):ℝ) * C := by
  rcases le_total K J with hj | hj
  · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_mul, add_zero]
    exact path_le (fun i hi => hg i hi (hi.trans_le hj))
  rw [← sum_range_add_sum_Ico e hj]
  refine add_le_add ((path_le (K := J) (fun i hi => hg i (hi.trans_le hj) hi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd)) ?_
  simpa only [Nat.card_Ico, nsmul_eq_mul] using
    sum_le_card_nsmul (Ico J K) e C (fun i hi => h i (mem_Ico.mp hi).2)

private theorem clock_gap_le (hn : 0 < n) (hd : 0 < δ)
    (hh : |timeAt n H - τ| < δ) (hj : |timeAt n J - τ| < δ) :
    (↑(H-J:ℕ):ℝ) ≤ 4 * n * δ := by
  rcases le_total H J with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    positivity
  have hdif : timeAt n H - timeAt n J ≤ 2 * δ := by
    linarith [(abs_lt.mp hh).2, (abs_lt.mp hj).1]
  rw [timeAt, timeAt, ← sub_div, div_le_iff₀ (by positivity)] at hdif
  rw [Nat.cast_sub h]
  exact hdif.trans_eq (by ring)

private theorem bounded_mean_le [Nonempty Ω] {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : Ω → ℝ} {P : Ω → Prop} (hp : pr P ≤ δ)
    (h : ∀ w, f w ≤ A) (hg : ∀ w, ¬P w → f w ≤ B) :
    (∑ w, f w) / Fintype.card Ω ≤ B + A * δ := by
  classical
  have hc : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hle (w : Ω) : f w ≤ B + A * (if P w then (1:ℝ) else 0) := by
    split
    · rw [mul_one]
      exact (h w).trans (le_add_of_nonneg_left hB)
    · rename_i hw
      simpa only [mul_zero, add_zero] using hg w hw
  calc
    _ ≤ (∑ w, (B + A * (if P w then (1:ℝ) else 0))) / Fintype.card Ω :=
      div_le_div_of_nonneg_right (sum_le_sum fun w _ => hle w) hc.le
    _ = B + A * pr P := by
      rw [pr_eq_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        add_div, mul_div_cancel_left₀ _ hc.ne', mul_div_assoc]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hp hA) _

private theorem pr_any_le (hn : 0 < n) (hK : (K:ℝ) ≤ 5 * n)
    (P : ℕ → Ω → Prop) (h : ∀ i < K, pr (P i) ≤ 2 / (n:ℝ)^3) :
    pr (fun w => ∃ i ∈ range K, P i w) ≤ 10 / (n:ℝ)^2 := by
  calc
    _ ≤ ∑ i ∈ range K, pr (P i) := pr_exists_mem_le _ _
    _ ≤ (K:ℝ) * (2 / (n:ℝ)^3) := path_le h
    _ ≤ (5 * n) * (2 / (n:ℝ)^3) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by
      field_simp
      ring

/-- Simultaneous control on the active segment and a bound on the length of the
remaining segment give an averaged estimate over all deterministic steps. -/
theorem mean_le [Nonempty Ω] {r : ℕ} {J : Ω → ℕ} {e : ℕ → Ω → ℝ}
    (hn : 0 < n) (hK : ((r + H : ℕ):ℝ) ≤ 5 * n) (hd : 0 < δ) (hC : 0 ≤ C)
    (hH : |timeAt n H - τ| < δ)
    (hj : pr (fun w => ¬ |timeAt n (J w) - τ| < δ) ≤ δ)
    (hn' : 10 / (n:ℝ)^2 ≤ δ) (h : ∀ i < r + H, ∀ w, e i w ≤ C)
    (hstep : ∀ i < r + H, pr (fun w => i < r + J w ∧ δ < e i w) ≤ 2 / (n:ℝ)^3) :
    (∑ i ∈ range (r + H), (∑ w, e i w) / Fintype.card Ω) / (n:ℝ) ≤
      (5 + 14*C) * δ := by
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let P (w : Ω) := (¬ |timeAt n (J w) - τ| < δ) ∨
    ∃ i ∈ range (r + H), i < r + J w ∧ δ < e i w
  have hP : pr P ≤ 2 * δ := by
    have hp := pr_any_le hn hK (fun i w => i < r + J w ∧ δ < e i w) hstep
    exact (pr_or_le _ _).trans ((add_le_add hj (hp.trans hn')).trans_eq (two_mul δ).symm)
  let f (w : Ω) := (∑ i ∈ range (r + H), e i w) / (n:ℝ)
  have hmax (w : Ω) : f w ≤ 5 * C := by
    refine (div_le_iff₀ hn₀).mpr ((path_le (fun i hi => h i hi w)).trans ?_)
    exact (mul_le_mul_of_nonneg_right hK hC).trans_eq (by ring)
  have hgood (w : Ω) (hw : ¬ P w) : f w ≤ (5 + 4*C) * δ := by
    have ht : |timeAt n (J w) - τ| < δ := not_not.mp (fun h => hw (.inl h))
    have ha : ∀ i < r + H, i < r + J w → e i w ≤ δ := by
      intro i hi hij
      exact le_of_not_gt fun he => hw (.inr ⟨i, mem_range.mpr hi, hij, he⟩)
    apply (div_le_iff₀ hn₀).mpr
    refine (stopped_path_le hd.le (fun i hi => h i hi w) ha).trans ?_
    rw [Nat.add_sub_add_left]
    exact (add_le_add (mul_le_mul_of_nonneg_right hK hd.le)
      (mul_le_mul_of_nonneg_right (clock_gap_le hn hd hH ht) hC)).trans_eq (by ring)
  rw [← sum_div, sum_comm, div_right_comm, sum_div]
  exact (bounded_mean_le (by positivity) (by positivity) hP hmax hgood).trans_eq (by ring)

section Limits

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {r H : ℕ → ℕ}
    {J : ∀ n, Ω n → ℕ} {e : ∀ n, ℕ → Ω n → ℝ}

/-- One-step error control up to a random stopping time gives convergence of
the normalized error on any horizon asymptotic to that stopping time. -/
theorem tendsto_zero (hC : 0 ≤ C)
    (hne : ∀ᶠ n : ℕ in atTop, Nonempty (Ω n))
    (hK : ∀ᶠ n : ℕ in atTop, ((r n + H n : ℕ):ℝ) ≤ 5 * n)
    (hH : Tendsto (fun n => timeAt n (H n)) atTop (𝓝 τ))
    (hj : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => pr (fun w => |timeAt n (J n w) - τ| < δ)) atTop (𝓝 1))
    (h : ∀ᶠ n : ℕ in atTop, ∀ i < r n + H n, ∀ w, 0 ≤ e n i w ∧ e n i w ≤ C)
    (hstep : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i < r n + H n,
      pr (fun w => i < r n + J n w ∧ δ < e n i w) ≤ 2 / (n:ℝ)^3) :
    Tendsto (fun n => (∑ i ∈ range (r n + H n),
      (∑ w, e n i w) / Fintype.card (Ω n)) / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (6 + 14*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (5 + 14*C) * δ < ε := by
    have : (6 + 14*C) * δ = ε := mul_div_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_right (by linarith : 5 + 14*C < 6 + 14*C) hd).trans_eq this
  have hsmall : Tendsto (fun n : ℕ => 10 / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hne, hK, Metric.tendsto_nhds.mp hH δ hd,
    (hj δ hd).eventually_const_le (by linarith : 1-δ < 1), hsmall.eventually_le_const hd,
    h, hstep δ hd] with n hn hΩ hk hh hstop hn' hb hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · rw [Real.dist_eq] at hh
    have hbad : pr (fun w => ¬ |timeAt n (J n w) - τ| < δ) ≤ δ := by
      rw [pr_not]
      exact sub_le_comm.mp hstop
    exact (mean_le hn hk hd hC hh hbad hn' (fun i hi w => (hb i hi w).2) hp).trans_lt hδ
  exact div_nonneg (sum_nonneg (fun i hi => div_nonneg
    (sum_nonneg fun w _ => (hb i (mem_range.mp hi) w).1) (by positivity))) (by positivity)

end Limits

end StoppedError
end Quantum3SAT
