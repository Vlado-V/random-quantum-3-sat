/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoupleLimit
public import Quantum3SAT.XorWindow
public import Quantum3SAT.CLTScore
public import Quantum3SAT.ProbRepair
public import Quantum3SAT.TossSDR
public import Quantum3SAT.LimitsWindow

/-! # Agreement and Gaussian limits in the critical window -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

theorem Critical.xor_disagreement {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ) (s : Sampling)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => coupledProb s
      (fun w b => ¬ XorAgreement (n := n) (m := m n) w b)) atTop (𝓝 0) :=
  xor_disagreement_of_raw s
    (eventually_le_horizon_of_centeredCount (hc.alpha_lt_one.trans (by norm_num)) hx)
    (hc.xor_window hx)

/-- With high probability both generic quantum tests, full row rank over
the binary field, consistency of the random binary system and matching all
give the same answer on one sample. -/
theorem Critical.xor_coupling {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ) (s : Sampling)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => coupledProb s (XorAgreement (n := n) (m := m n))) atTop (𝓝 1) :=
  xor_agreement_of_disagreement s
    (eventually_le_horizon_of_centeredCount (hc.alpha_lt_one.trans (by norm_num)) hx)
    (hc.xor_disagreement s hx)

theorem Critical.xor_matching_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    GaussianWindow (rate s .matching) (alpha ξ) (sigma ξ) :=
  matching_to_quantum_window
    (gaussianWindow_repair (gaussianWindow_rawSDR hc hc.coreLimits)
      (gaussianWindow_rawNearSDR hc hc.coreLimits)) s .matching

/-- The binary incidence matrix has full row rank and the binary system
is consistent with the same limiting probability as quantum satisfiability. -/
theorem Critical.xor_window_laws {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    GaussianWindow (fun n m => sampleProb s (FullBinaryRank (n := n) (m := m)))
        (alpha ξ) (sigma ξ) ∧
    GaussianWindow (fun n m => coupledProb s (XorConsistent (n := n) (m := m)))
        (alpha ξ) (sigma ξ) := by
  constructor
  · intro m x hx
    have ht := xor_tendsto_of_agreement s (hc.xor_matching_window s m x hx)
      (hc.xor_disagreement s hx)
      (fun _ w _ => FullBinaryRank w) (fun _ _ _ ha => ha.2.2.1)
    simpa only [coupledProb_support] using ht
  · intro m x hx
    exact xor_tendsto_of_agreement s (hc.xor_matching_window s m x hx)
      (hc.xor_disagreement s hx) (fun _ => XorConsistent) (fun _ _ _ ha => ha.2.2.2)

end Quantum3SAT
