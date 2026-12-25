/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalRadius
public import Quantum3SAT.CriticalVariance

/-! # The deterministic sequence of variances in the two stages -/

@[expose] public section
namespace Quantum3SAT

/-- First `3m` initial throws, then successive partner draws at twice the peeling rate. -/
noncomputable def varTemplate (ξ : ℝ) (n m i : ℕ) : ℝ :=
  if i < 3 * m then initVarIntegrand ξ ((i : ℝ) / n)
  else partnerVarIntegrand ξ (radius (alpha ξ) (((i - 3 * m : ℕ) : ℝ) / (2 * n)))

theorem varTemplate_init {i m : ℕ} (hi : i < 3 * m) (ξ : ℝ) (n : ℕ) :
    varTemplate ξ n m i = initVarIntegrand ξ ((i : ℝ) / n) :=
  ite_eq_left hi

theorem varTemplate_partner (ξ : ℝ) (n m i : ℕ) :
    varTemplate ξ n m (3 * m + i) =
      partnerVarIntegrand ξ (radius (alpha ξ) ((i : ℝ) / (2 * n))) := by
  simp [varTemplate]

end Quantum3SAT
