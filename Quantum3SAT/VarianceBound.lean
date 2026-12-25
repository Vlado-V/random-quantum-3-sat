/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VarianceBoundBasic
public import Quantum3SAT.StopBounds
public import Quantum3SAT.CriticalRiemann
public import Quantum3SAT.ScoreConcentration
public import Quantum3SAT.VariancePre
public import Quantum3SAT.VariancePost

/-! # The conditional variance estimate for the surplus score -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {ξ : ℝ} {m H : ℕ → ℕ}

/-- The expected sum of absolute errors in the deterministic variance
template, divided by the number of bins, vanishes in the critical window. -/
theorem Critical.secondMoment_error (hc : Critical ξ)
    (hm : Tendsto (fun n => density n (m n)) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => timeAt n (H n)) atTop (𝓝 (stopFrac ξ)))
    (hstop : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => pr (fun w : Toss n (m n) =>
        |timeAt n (2 * (m n - coreM w)) - stopFrac ξ| < ε)) atTop (𝓝 1)) :
    Tendsto (fun n => (∑ i ∈ range (3*m n+H n), (∑ w : Toss n (m n),
      |secondMoment (fullProb n (m n)) (fullStep n (m n)) (fullScore false ξ n (m n))
        i (fullState i w) - varTemplate ξ n (m n) i|) / Fintype.card (Toss n (m n))) /
          (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨A, hA, hbounded⟩ := hc.varTemplate_bounded hm hH
  have hs := hc.eventually_safe hm hH
  refine StoppedError.tendsto_zero (Ω := fun n => Toss n (m n)) (r := fun n => 3*m n)
    (J := fun n w => 2 * (m n - coreM w)) (C := (10:ℝ)^60 + A)
    (by positivity) ?_ ?_ hH hstop ?_ ?_
  · filter_upwards [hs] with n hn
    exact ⟨fun _ _ => ⟨0, hn.n_pos⟩⟩
  · filter_upwards [hs] with n hn using hn.chain_le
  · filter_upwards [hs, hbounded] with n hn hb i hi w
    exact ⟨abs_nonneg _, (abs_sub _ _).trans
      (add_le_add (score_secondMoment_le hn hc.param hi false w) (hb i hi))⟩
  intro ε he
  filter_upwards [hc.variance_pre hm he, hc.variance_post hm hH he] with n hpre hpost i hi
  rcases lt_or_ge i (3*m n) with h | h
  · exact le_trans (pr_mono fun w hw => hw.2) (hpre i h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_trans (pr_mono ?_) (hpost k (by omega))
  intro w hw
  refine ⟨(peel_active k w).mpr (Nat.lt_of_add_lt_add_left hw.1), ?_⟩
  simpa only [fullState_peel] using hw.2

end Quantum3SAT
