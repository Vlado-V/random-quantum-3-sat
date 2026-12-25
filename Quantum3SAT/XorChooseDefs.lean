/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Mathlib.Analysis.Real.Sqrt

/-! # The scalar envelope for the binomial tilt -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-- Square of the sum of the two weights to the power three halves. -/
noncomputable def xorR (θ : ℝ) : ℝ :=
  (θ * Real.sqrt θ + (1-θ) * Real.sqrt (1-θ))^2

end Quantum3SAT
