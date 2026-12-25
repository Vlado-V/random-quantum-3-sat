/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopScale
public import Quantum3SAT.CriticalShiftBasic

/-! # Admissible parameters and time horizons in the critical window -/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

variable {ξ : ℝ} {m H : ℕ → ℕ}

theorem Critical.param (hc : Critical ξ) : Param ξ := by
  unfold Param
  constructor <;> linarith only [hc.xi_bounds.1, hc.xi_bounds.2]

theorem Critical.eventually_safe (hc : Critical ξ)
    (hm : Tendsto (fun n => density n (m n)) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => timeAt n (H n)) atTop (𝓝 (stopFrac ξ))) :
    ∀ᶠ n : ℕ in atTop, Safe n (m n) (H n) := by
  have h₁ : 0.91 < alpha ξ := by linarith only [hc.alpha_bounds.1]
  have h₂ : alpha ξ < 0.93 := by linarith only [hc.alpha_bounds.2]
  have h₃ : stopFrac ξ < 0.31 := by linarith only [hc.stopFrac_bounds.2]
  filter_upwards [eventually_ge_atTop 10, hm.eventually (lt_mem_nhds h₁),
    hm.eventually (gt_mem_nhds h₂), hH.eventually (gt_mem_nhds h₃)] with n hn h₁ h₂ h₃
  exact ⟨hn, h₁.le, h₂.le, h₃.le⟩

theorem Critical.eventually_safe_stopH (hc : Critical ξ)
    (hm : Tendsto (fun n => density n (m n)) atTop (𝓝 (alpha ξ))) :
    ∀ᶠ n : ℕ in atTop, Safe n (m n) (stopH ξ n) :=
  hc.eventually_safe hm hc.tendsto_stopH

end Quantum3SAT
