/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TossSDRBounds
public import Quantum3SAT.CoreLaw
public import Quantum3SAT.Alloc

/-! # The matching window for ordered endpoints with replacement -/

@[expose] public section
open Filter
namespace Quantum3SAT

theorem gaussianWindow_rawSDR {ξ : ℝ} (hc : Critical ξ) (hcore : CoreLimits ξ) :
    GaussianWindow rawSDR (alpha ξ) (sigma ξ) := by
  apply gaussianWindow_rawSDR_of_bound hc hcore
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.1 (alloc_Hall hε)
  refine ⟨L, fun n m => core_bad_prob_le n m (coreHallRange L) hε.le ?_⟩
  rintro M N ⟨⟨hM, hratio⟩, hle, hgap⟩
  exact hL M hM N hratio hle hgap

theorem gaussianWindow_rawNearSDR {ξ : ℝ} (hc : Critical ξ) (hcore : CoreLimits ξ) :
    GaussianWindow rawNearSDR (alpha ξ) (sigma ξ) :=
  gaussianWindow_rawNearSDR_of_rawSDR hc hcore (gaussianWindow_rawSDR hc hcore)

end Quantum3SAT
