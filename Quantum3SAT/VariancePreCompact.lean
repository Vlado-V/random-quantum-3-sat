/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniformity in the observation time

To control every good state at every time it suffices to consider sequences
of such states along which the rescaled times converge. The index family may
depend on the sample size and may be empty.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

theorem eventually_forall_of_compact {ι : ℕ → Type} (P : (n : ℕ) → ι n → Prop)
    (x : (n : ℕ) → ι n → ℝ) {a b : ℝ}
    (hx : ∀ᶠ n in atTop, ∀ i, x n i ∈ Set.Icc a b)
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ i : (n : ℕ) → ι (k n),
      ∀ z ∈ Set.Icc a b, Tendsto (fun n => x (k n) (i n)) atTop (𝓝 z) →
      ∀ᶠ n in atTop, P (k n) (i n)) :
    ∀ᶠ n in atTop, ∀ i, P n i := by
  by_contra hbad
  have hf := frequently_atTop.mp ((not_eventually.mp hbad).and_eventually hx)
  choose k hk hp hx' using hf
  choose i hi using fun n => not_forall.mp (hp n)
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨z, hz, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => x (k n) (i n)) (fun n => hx' n (i n))
  obtain ⟨n, hn⟩ := (h (k ∘ φ) (hkt.comp hφ.tendsto_atTop) (fun n => i (φ n)) z hz hlim).exists
  exact hi (φ n) hn

theorem tendsto_gap_zero_pre : Tendsto gap atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

/-- A bound `|score - n * target| ≤ n * gap n` gives convergence of normalized
scores whenever the targets converge. -/
theorem tendsto_of_score_gap {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {F t : ℕ → ℝ} {u : ℝ} (ht : Tendsto t atTop (𝓝 u))
    (h : ∀ᶠ n in atTop, |F n - k n * t n| ≤ k n * gap (k n)) :
    Tendsto (fun n => F n / k n) atTop (𝓝 u) := by
  apply ht.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_gap_zero_pre.comp hk)
  filter_upwards [hk.eventually (eventually_gt_atTop 0), h] with n hn hF
  have hk' : 0 < (k n : ℝ) := by positivity
  rw [dist_comm, Real.dist_eq, div_sub' hk'.ne', abs_div, abs_of_pos hk',
    div_le_iff₀ hk', Function.comp_apply, mul_comm (gap _)]
  exact hF

/-- A drift bounded by `C/n` is negligible in a one-step variance. -/
theorem tendsto_of_drift_bound {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {D : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, |D n| ≤ C / k n) :
    Tendsto D atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    ((tendsto_const_div_atTop_nhds_zero_nat C).comp hk)

end Quantum3SAT
