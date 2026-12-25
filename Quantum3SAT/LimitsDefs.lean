/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # The scaling limit in the critical window -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology
namespace Quantum3SAT

/-- Standard normal distribution function. -/
noncomputable def normalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Center a clause count at load `α` and divide by the square root of the number of sites. -/
noncomputable def centeredCount (α : ℝ) (n m : ℕ) : ℝ :=
  ((m : ℝ) - α * n) / Real.sqrt n

/-- Limiting survival probabilities along sequences in the critical window. -/
def GaussianWindow (P : ℕ → ℕ → ℝ) (α σ : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (x : ℝ), Tendsto (fun n => centeredCount α n (m n)) atTop (𝓝 x) →
    Tendsto (fun n => P n (m n)) atTop (𝓝 (normalCDF (-x / σ)))

/-- The probability of surviving all clauses of a prefix decreases with its length. -/
def PrefixLaw (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Antitone (P n) ∧ (∀ m, P n m ∈ Set.Icc (0:ℝ) 1)

end Quantum3SAT
