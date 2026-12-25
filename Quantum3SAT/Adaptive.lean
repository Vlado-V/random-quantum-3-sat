/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AdaptiveCompare
public import Quantum3SAT.Main

/-! # Gaussian limits for support-dependent product choices

The choice of transverse factors can depend on every support in the list.
The satisfiability limit is uniform in both that choice and the list length.
For first failure one can even vary the observation length and use arbitrary
rows after the first `n+1` transverse products.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology
namespace Quantum3SAT

/-- Transfer a limit along arbitrary clause counts without assuming monotonicity
of the adaptive success probabilities. -/
theorem tendsto_adaptiveRate (s : Sampling) {f : ProductChoice} (hf : TransverseChoice f)
    {m : ℕ → ℕ} {p : ℝ} (h : Tendsto (fun n => rate s .matching n (m n)) atTop (𝓝 p)) :
    Tendsto (fun n => adaptiveRate s f n (m n)) atTop (𝓝 p) := by
  refine h.congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (7548:ℝ)) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1000] with n hn
  rw [dist_comm, Real.dist_eq]
  exact adaptive_rate_diff_le s hn _ hf

variable {ξ : ℝ} (hc : Critical ξ)
include hc

/-- The same Gaussian transition for every transverse choice of product factors. -/
theorem Critical.adaptive_window (s : Sampling) {f : ProductChoice} (hf : TransverseChoice f) :
    GaussianWindow (adaptiveRate s f) (alpha ξ) (sigma ξ) :=
  fun m x hm => tendsto_adaptiveRate s hf (hc.window s .matching m x hm)

/-- The approximation is uniform over all choices and all counts simultaneously. -/
theorem Critical.adaptive_all_counts (s : Sampling) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ m : ℕ,
      |adaptiveRate s f n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1000,
    (tendsto_const_div_atTop_nhds_zero_nat (7548:ℝ)).eventually (gt_mem_nhds (half_pos hε)),
    hc.all_counts s .matching _ (half_pos hε)] with n hn he hw
  intro f hf m
  refine (abs_sub_le _ (rate s .matching n m) _).trans_lt ?_
  exact (add_lt_add ((adaptive_rate_diff_le s hn m hf).trans_lt he) (hw m)).trans_eq
    (add_halves ε)

/-- First failure has a single limiting CDF, uniformly in the observation
length, choice of rows and threshold. The first `n+1` rows must be transverse
products, while later rows are unrestricted. -/
theorem Critical.uniform_rowFailure (s : Sampling) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ hm : n+1 ≤ m,
      (s = .distinct → m ≤ Fintype.card (Triple n)) →
      ∀ r : (Fin m → Triple n) → Fin m → Vec (Fin n), InitiallyTransverse hm r → ∀ x : ℝ,
        dist (cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x)
          (sampleProb s (fun w => centeredCount (alpha ξ) n (rowFailure w (r w)) ≤ x)) < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1000,
    (tendsto_const_div_atTop_nhds_zero_nat (7548:ℝ)).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformly_iff.mp (hc.first_failure s .matching) _ (half_pos hε)] with n hn he hw
  intro m hm hb r hr x
  let P := fun t => centeredCount (alpha ξ) n t ≤ x
  refine (dist_triangle _ (stoppingProb s .matching n P) _).trans_lt ?_
  refine (add_lt_add (hw x) ?_).trans_eq (add_halves ε)
  rw [dist_comm, Real.dist_eq]
  exact (rowFailure_stopping_diff_le s hn hm hb hr P).trans_lt he

/-- Joint uniformity in transverse product choices and real CDF arguments. -/
theorem Critical.adaptive_uniform_cdf (s : Sampling) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ x : ℝ,
      dist (cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x)
        (adaptiveStoppingProb s f n (fun t => centeredCount (alpha ξ) n t ≤ x)) < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 100, hc.uniform_rowFailure s ε hε] with n hn hu
  intro f hf
  exact hu (6*n) (by omega) (fun _ => six_le_triples hn) _ (hf.initially _)

/-- Convergence of the first failure of the selected rows, uniformly on ℝ. -/
theorem Critical.adaptive_first_failure (s : Sampling) {f : ProductChoice}
    (hf : TransverseChoice f) :
    TendstoUniformly
      (fun n x => adaptiveStoppingProb s f n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε =>
    (hc.adaptive_uniform_cdf s ε hε).mono fun _ hu => hu f hf

/-- The critical success probability is one half, with limits one and zero
strictly below and above the transition. -/
theorem Critical.adaptive_threshold (s : Sampling) {f : ProductChoice} (hf : TransverseChoice f) :
    (∀ a : ℝ, 0 ≤ a → a < alpha ξ →
      Tendsto (fun n : ℕ => adaptiveRate s f n ⌊a * n⌋₊) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => adaptiveRate s f n ⌊alpha ξ * n⌋₊) atTop (𝓝 (1/2)) ∧
    (∀ a : ℝ, alpha ξ < a →
      Tendsto (fun n : ℕ => adaptiveRate s f n ⌊a * n⌋₊) atTop (𝓝 0)) := by
  obtain ⟨hl, hm, hr⟩ := hc.threshold s .matching
  exact ⟨fun a ha hb => tendsto_adaptiveRate s hf (hl a ha hb), tendsto_adaptiveRate s hf hm,
    fun a ha => tendsto_adaptiveRate s hf (hr a ha)⟩

end Quantum3SAT
