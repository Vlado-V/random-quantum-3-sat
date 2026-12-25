/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoreDefs
public import Quantum3SAT.CriticalDefs
public import Quantum3SAT.LimitsDefs

/-! # The core size and surplus limits used in the matching step -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

/-- The macroscopic row count and the Gaussian surplus law, both for the model
with ordered endpoints sampled with replacement. -/
def CoreLimits (ξ : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (x : ℝ), Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x) →
    (∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w : Toss n (m n) =>
        |(coreM w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε)) atTop (𝓝 1)) ∧
    (∀ y : ℝ, Tendsto (fun n => pr (fun w : Toss n (m n) =>
        ((coreM w:ℝ) - coreN w) / Real.sqrt n ≤ y)) atTop
      (𝓝 (cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal) y)))

end Quantum3SAT
