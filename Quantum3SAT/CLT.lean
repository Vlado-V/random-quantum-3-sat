/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CLTScale

/-! # A central limit theorem from finite transition identities

The transition identity specifies the one-time marginals of each row. There
is no independence assumption on the successive values of `X`. We propagate
a characteristic function by replacing each conditional second moment by a
deterministic template. The replacement errors need only tend to zero in
mean after summing and dividing by the row parameter.
-/

@[expose] public section
open Finset ProbabilityTheory MeasureTheory Filter Topology
namespace Quantum3SAT

/-- Gaussian fluctuations of a bounded-increment observable with small drift.
A single constant `C` bounds the row length per site, the increments, the
drift multiplied by `n`, and the deterministic second-moment template.
The limit `A` is a variance. -/
theorem Chain.normal_limit
    {Ω S V : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (V n)]
    {K : ℕ → ℕ} {X : ∀ n, ℕ → Ω n → S n}
    {p : ∀ n, ℕ → S n → V n → ℝ} {step : ∀ n, ℕ → S n → V n → S n}
    {F : ∀ n, ℕ → S n → ℝ} {d : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    {C A : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hchain : ∀ᶠ n : ℕ in atTop, Nonempty (Ω n) ∧ Chain (K n) (X n) (p n) (step n))
    (hstart : ∀ᶠ n : ℕ in atTop, ∀ w, F n 0 (X n 0 w) = d n)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ C * n)
    (hstep : ∀ᶠ n : ℕ in atTop, ∀ i < K n, ∀ w a, 0 < p n i (X n i w) a →
      |change (step n) (F n) i (X n i w) a| ≤ C)
    (hmean : ∀ᶠ n : ℕ in atTop, ∀ i < K n, ∀ w,
      |drift (p n) (step n) (F n) i (X n i w)| ≤ C / n)
    (hbdd : ∀ᶠ n : ℕ in atTop, ∀ i < K n, |v n i| ≤ C)
    (hvar : Tendsto (fun n => (∑ i ∈ range (K n), v n i) / (n : ℝ)) atTop (𝓝 A))
    (herr : Tendsto (fun n => (∑ i ∈ range (K n),
      (∑ w, |secondMoment (p n) (step n) (F n) i (X n i w) - v n i|) /
        Fintype.card (Ω n)) / (n : ℝ)) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => pr (fun w => (F n (K n) (X n (K n) w) - d n) / Real.sqrt n ≤ y))
      atTop (𝓝 (cdf (gaussianReal 0 A.toNNReal) y)) := by
  let e : ℕ → ℝ := fun n =>
    (∑ i ∈ range (K n), Chain.meanError (X n) (p n) (step n) (F n) i (v n i)) / n
  let a : ℕ → ℝ := fun n => (∑ i ∈ range (K n), max (v n i) 0) / (n : ℝ)
  have he : Tendsto e atTop (𝓝 0) := herr
  have ha : Tendsto a atTop (𝓝 A) := by
    have hu := hvar.add he
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hvar hu ?_ ?_
    · exact .of_forall fun _ => div_le_div_of_nonneg_right
        (sum_le_sum fun _ _ => le_max_left _ _) (by positivity)
    · filter_upwards [hchain] with n h
      obtain ⟨hne, h⟩ := h
      unfold a e
      rw [← add_div]
      exact div_le_div_of_nonneg_right (h.clip_le (F n) (v n)) (by positivity)
  let Y : ∀ n, Ω n → ℝ := fun n w => (F n (K n) (X n (K n) w) - d n) / Real.sqrt n
  refine Chain.normal_limit_of_empirical Y (hchain.mono fun _ h => h.1) hA ?_ y
  intro t
  have hcomp : Tendsto (fun n => Chain.damp t (a n)) atTop (𝓝 (Chain.damp t A)) := by
    exact (show Continuous (Chain.damp t) by unfold Chain.damp; fun_prop).continuousAt.tendsto.comp ha
  have hdiff : Tendsto (fun n => Chain.empirical (Y n) t - Chain.damp t (a n)) atTop (𝓝 0) := by
    have hbound := ((Chain.oneError_tendsto t C).const_mul C).add (he.const_mul (t ^ 2 / 2))
    rw [mul_zero, mul_zero, add_zero] at hbound
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hchain, hstart, hK, hstep, hmean, hbdd, Chain.eventually_small_frequency t C]
      with n h h₀ h₁ h₂ h₃ h₄ ht
    obtain ⟨hne, h⟩ := h
    exact h.scaled_bound hC h₀ h₁ h₂ h₃ h₄ ht.1 ht.2
  simpa only [sub_add_cancel, zero_add] using hdiff.add hcomp

end Quantum3SAT
