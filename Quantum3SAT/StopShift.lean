/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopShiftLimit
public import Quantum3SAT.Stop

/-! # From the score CLT to the core limit theorem -/

@[expose] public section
open Filter Topology Finset ProbabilityTheory
open scoped BigOperators
namespace Quantum3SAT

theorem coreLimits_of_scoreCLT {ξ : ℝ} (hc : Critical ξ)
    (hclt : ∀ (m : ℕ → ℕ) (x : ℝ),
      Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x) →
      ∀ y : ℝ, Tendsto (fun n => pr (fun w : Toss n (m n) =>
        (postScore false ξ n (m n) (peel (stopH ξ n) w) - n * target false ξ) /
          Real.sqrt n ≤ y)) atTop (𝓝 (cdf (gaussianReal 0 (variance ξ).toNNReal) y))) :
    CoreLimits ξ := by
  intro m x hx
  have hstop := hc.tendsto_goodStop hx
  exact ⟨hc.pr_core_density hx hstop, hc.pr_core_surplus hx hstop (hclt m x hx)⟩

end Quantum3SAT
