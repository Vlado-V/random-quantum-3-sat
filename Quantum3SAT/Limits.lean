/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsWindow
public import Quantum3SAT.Critical
public import Quantum3SAT.TransferLaws

/-! # First failure, uniformity and fixed densities for every sampling scheme

At each fixed window coordinate, the integer cutoff is eventually between zero and
the sample horizon. We use this fact before passing to uniform convergence, so that
censoring at the horizon does not affect the limiting law.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

variable {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test)

include hc

/-- Translate the core surplus at zero into the survival function of the prefix limit. -/
theorem cdf_core_surplus (x : ℝ) :
    cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal) 0 =
      normalCDF (-x / sigma ξ) := by
  rw [cdf_gaussianReal_of_pos _ _ hc.variance_pos, hc.sigma_eq, div_div_eq_mul_div,
    zero_sub, neg_mul]

theorem uniform_window (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ)) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |rate s d n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε :=
  h.uniform hc.alpha_pos hc.sigma_pos (prefixLaw_rate s d)

theorem first_failure_window (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ)) :
    TendstoUniformly (fun n x => firstProb s d n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop := by
  simp only [cdf_gaussianReal_scaled _ _ hc.sigma_pos, sub_zero]
  apply tendstoUniformly_normalCDF hc.sigma_pos
  · filter_upwards [firstProb_mono s d, firstProb_law s d] with n hm hp
    refine ⟨?_, fun _ => (hp _).2⟩
    intro x y hxy
    exact hm _ _ (fun _ ht => ht.trans hxy)
  intro x
  apply (h.floor_compl hc.alpha_pos x).congr'
  filter_upwards [eventually_ge_atTop 100, eventually_window_nonneg hc.alpha_pos x,
    eventually_windowFloor_le hc.alpha_lt_one x, firstProb_law s d] with n hn hx hle hp
  have hm : windowFloor (alpha ξ) n x ≤ horizon n := hle.trans (by unfold horizon; omega)
  rw [rate_eq_firstProb s d hn hm, ← (hp _).1]
  congr 1
  funext t
  rw [centeredCount_le_iff (by omega) hx, not_lt]

theorem below_threshold (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ))
    {a : ℝ} (ha : a < alpha ξ) :
    Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 1) :=
  h.below hc.alpha_pos hc.sigma_pos (prefixLaw_rate s d) ha

theorem at_threshold (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ)) :
    Tendsto (fun n : ℕ => rate s d n ⌊alpha ξ * n⌋₊) atTop (𝓝 (1/2)) :=
  h.at_threshold hc.alpha_pos

theorem above_threshold (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ))
    {a : ℝ} (ha : alpha ξ < a) :
    Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 0) :=
  h.above hc.alpha_pos hc.sigma_pos (prefixLaw_rate s d) ha

end Quantum3SAT
