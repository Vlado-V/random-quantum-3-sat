/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The cube root of the fraction of triples remaining -/

@[expose] public section
namespace Quantum3SAT

/-- Thinning radius when the initial density is `a` and the peeling time per site is `u`. -/
noncomputable def radius (a u : ℝ) : ℝ := (1 - u / a) ^ (1 / 3 : ℝ)

end Quantum3SAT
