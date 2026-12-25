/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CLT
public import Quantum3SAT.CLTCore
public import Quantum3SAT.CriticalRiemann
public import Quantum3SAT.FullChain
public import Quantum3SAT.FullChainStart
public import Quantum3SAT.ScoreBounds
public import Quantum3SAT.StopShift
public import Quantum3SAT.VarianceBound

/-! # Gaussian law for the two-core surplus -/

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace Quantum3SAT

/-- The centered surplus score is asymptotically Gaussian at every
deterministic partner-draw horizon converging to the critical stopping time. -/
theorem Critical.score_normal_limit {ξ x : ℝ} {m H : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x))
    (hH : Tendsto (fun n => timeAt n (H n)) atTop (𝓝 (stopFrac ξ))) (y : ℝ) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      (postScore false ξ n (m n) (peel (H n) w) - n * target false ξ) / Real.sqrt n ≤ y))
      atTop (𝓝 (cdf (gaussianReal 0 (variance ξ).toNNReal) y)) := by
  have hm : Tendsto (fun n => density n (m n)) atTop (𝓝 (alpha ξ)) :=
    tendsto_density_of_centeredCount hx
  have hs := hc.eventually_safe hm hH
  have herr := hc.secondMoment_error hm hH (fun _ hε => hc.tendsto_stop hx hε)
  obtain ⟨B, hB, hb⟩ := hc.varTemplate_bounded (m := m) (H := H) hm hH
  let C : ℝ := max B (10 ^ 30)
  have hC : 0 < C := hB.trans_le (le_max_left ..)
  have hC' : (10 : ℝ) ^ 30 ≤ C := le_max_right ..
  refine (Chain.normal_limit
    (Ω := fun n => Toss n (m n)) (S := PeelState) (V := Fin)
    (K := fun n => 3*m n + H n) (X := fun n => @fullState n (m n))
    (p := fun n => fullProb n (m n)) (step := fun n => fullStep n (m n))
    (F := fun n => fullScore false ξ n (m n)) (d := fun n => n * target false ξ)
    (v := fun n => varTemplate ξ n (m n))
    hc.variance_pos hC ?_ ?_ ?_ ?_ ?_ ?_
    (hc.varTemplate_tendsto (m := m) (H := H) hm hH) herr y).congr' ?_
  · filter_upwards [hs, eventually_gt_atTop 0] with n hn hn'
    exact ⟨⟨fun _ _ => ⟨0, hn'⟩⟩, full_chain hn' (Nat.add_le_add_left hn.h_le_two_mul _)⟩
  · filter_upwards [hs, eventually_gt_atTop 0] with n hn hn'
    exact fullScore_zero hn' hn.m_pos false ξ
  · filter_upwards [hs] with n hn
    exact hn.chain_le.trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num) hC') (by positivity))
  · filter_upwards [hs] with n hn i hi w a ha
    exact ((score_bounds hn hc.param hi false w).1 a ha).trans hC'
  · filter_upwards [hs] with n hn i hi w
    exact (score_bounds hn hc.param hi false w).2.trans
      (div_le_div_of_nonneg_right hC' (by positivity))
  · filter_upwards [hb] with n hn i hi
    exact (hn i hi).trans (le_max_left ..)
  · exact .of_forall fun n => by simp [fullState_peel, fullScore]

/-- The Gaussian surplus law and law of large numbers for core row counts.
The observable is evaluated at a deterministic horizon slightly after the
critical stopping time. Freezing the exploration and the score together
makes the final comparison valid on the high-probability stopping event. -/
theorem Critical.coreLimits {ξ : ℝ} (hc : Critical ξ) : CoreLimits ξ :=
  coreLimits_of_scoreCLT hc fun _ _ hx => hc.score_normal_limit hx hc.tendsto_stopH

/-- Joint convergence of both core densities and uniform convergence of
the distribution of the core surplus across the whole real line. -/
theorem Critical.core_asymptotics {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    (∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |(coreM w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε ∧
      |(coreN w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε)) atTop (𝓝 1)) ∧
    TendstoUniformly (fun n y => pr (fun w : Toss n (m n) =>
      ((coreM w:ℝ) - coreN w) / Real.sqrt n ≤ y))
      (cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal)) atTop := hc.coreLimits.asymptotics hc hx

end Quantum3SAT
