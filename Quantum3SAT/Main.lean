/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferKernel
public import Quantum3SAT.TransferStopping
public import Quantum3SAT.CLTScore
public import Quantum3SAT.TossSDR
public import Quantum3SAT.ProbRepair
public import Quantum3SAT.MinorsRate

/-!
# The full Gaussian transition

The ordered allocation model gives lower and upper comparisons via two
matching events. Completing repeated endpoints to triples transfers both
bounds to the uniform triple model. A single comparison theorem then covers
the three tests and both sampling laws. Generic dimensions and the actual
sphere laws give equal success probabilities at each finite size.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology
namespace Quantum3SAT
variable {ξ : ℝ} (hc : Critical ξ)
include hc

/-- Matching when rows are independent and the three sites of a row are distinct. -/
theorem Critical.matching_window :
    GaussianWindow (rate .iid .matching) (alpha ξ) (sigma ξ) :=
  gaussianWindow_repair (gaussianWindow_rawSDR hc hc.coreLimits)
    (gaussianWindow_rawNearSDR hc hc.coreLimits)

/-- One window for both quantum clause laws and for matching. -/
theorem Critical.window (s : Sampling) (d : Test) :
    GaussianWindow (rate s d) (alpha ξ) (sigma ξ) :=
  matching_to_quantum_window hc.matching_window s d

/-- The same limit for independent random local covectors or one-site factors
drawn uniformly from the corresponding complex unit spheres. -/
theorem Critical.haar_window (s : Sampling) :
    GaussianWindow (localHaarRate s) (alpha ξ) (sigma ξ) ∧
    GaussianWindow (factorHaarRate s) (alpha ξ) (sigma ξ) := by
  rw [localHaarRate_eq, factorHaarRate_eq]
  exact ⟨hc.window s .general, hc.window s .product⟩

/-- The survival curve is approximated uniformly over all clause counts. -/
theorem Critical.all_counts (s : Sampling) (d : Test) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |rate s d n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε :=
  uniform_window hc s d (hc.window s d)

/-- Convergence of the distribution of the first failing prefix, uniformly on ℝ. -/
theorem Critical.first_failure (s : Sampling) (d : Test) :
    TendstoUniformly
      (fun n x => stoppingProb s d n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop :=
  stopping_window hc s d (hc.window s d)

/-- The success probability tends to one below the critical density, one half
at the critical density and zero above it. -/
theorem Critical.threshold (s : Sampling) (d : Test) :
    (∀ a : ℝ, 0 ≤ a → a < alpha ξ →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => rate s d n ⌊alpha ξ * n⌋₊) atTop (𝓝 (1/2)) ∧
    (∀ a : ℝ, alpha ξ < a →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 0)) :=
  ⟨fun _ _ ha => below_threshold hc s d (hc.window s d) ha,
    at_threshold hc s d (hc.window s d),
    fun _ ha => above_threshold hc s d (hc.window s d) ha⟩

end Quantum3SAT
