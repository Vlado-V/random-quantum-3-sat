/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-! # Parameters of the matching transition for random triples -/

@[expose] public section
namespace Quantum3SAT

/-- At the transition, the mean under the Poisson law conditioned on at least two is three. -/
def Critical (ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ * (Real.exp ξ - 1) / (Real.exp ξ - 1 - ξ) = 3

/-- The survival probability in the peeling equations. -/
noncomputable def rho (ξ : ℝ) := 1 - Real.exp (-ξ)

/-- The critical clause density. -/
noncomputable def alpha (ξ : ℝ) := ξ / (3 * rho ξ ^ 2)

/-- The asymptotic variance of the centered core surplus divided by the number of sites. -/
noncomputable def variance (ξ : ℝ) :=
  (rho ξ)^2 * (1-rho ξ) * (rho ξ ^ 2 + rho ξ - 1) / (3 - 2 * rho ξ)

/-- The standard deviation in the normalized clause index. -/
noncomputable def sigma (ξ : ℝ) :=
  1 / (rho ξ)^2 * Real.sqrt ((1-rho ξ)*(rho ξ ^ 2 + rho ξ - 1)/(3-2*rho ξ))

/-- The critical number of peeling steps per site. -/
noncomputable def stopFrac (ξ : ℝ) := alpha ξ * (1 - rho ξ ^ 3)

end Quantum3SAT
