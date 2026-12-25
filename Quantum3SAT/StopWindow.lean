/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopLoads

/-! # Locating the stop from simultaneous heavy-load estimates -/

@[expose] public section
namespace Quantum3SAT

variable {ξ : ℝ} {n m H t : ℕ} {w : Toss n m}

/-- Uniform deviation bound up to a deterministic horizon, with a distinct
backwards observable for each observation time. -/
def StopControl (H : ℕ) (w : Toss n m) : Prop :=
  ∀ h ≤ H, |postScore true (stopParam n m h) n m (peel h w) -
    n * target true (stopParam n m h)| ≤ (n : ℝ) * gap n

/-- The predicted light load cannot be significantly negative at an attained clock. -/
private theorem reached_time_le (hc : Critical ξ) (hs : Safe n m H)
    (ha : |density n m - alpha ξ| ≤ gap n) (hw : StopControl H w)
    (hh : 2*t ≤ H) (ht : 2*t ≤ 2*(m - coreM w)) :
    timeAt n (2*t) ≤ stopFrac ξ + 1000 * gap n := by
  by_contra! hlate
  have h := hs.mono hh
  have hneg := hc.stop_late h.density_bounds.1 h.density_bounds.2
    h.time_bounds.1 h.time_bounds.2 (gap_pos h.n_pos) ha hlate
  have hmul := mul_lt_mul_of_pos_left hneg (Nat.cast_pos (α := ℝ) |>.mpr h.n_pos)
  have hd := (abs_le.mp (hw _ hh)).1
  have hb := (peel_heavy_load w h ht).1
  unfold stopParam at hd hb
  linarith only [hmul, hd, hb]

/-- At the stop the light load is zero, ruling out an early stop. -/
private theorem le_time_stopped (hc : Critical ξ) (hs : Safe n m H)
    (ha : |density n m - alpha ξ| ≤ gap n) (hw : StopControl H w)
    (hstop : 2*(m - coreM w) ≤ H) :
    stopFrac ξ - 1000 * gap n ≤ timeAt n (2*(m - coreM w)) := by
  by_contra! hearly
  have h := hs.mono hstop
  have hpos := hc.stop_early h.density_bounds.1 h.density_bounds.2
    h.time_bounds.1 h.time_bounds.2 (gap_pos h.n_pos) ha hearly
  have hmul := mul_lt_mul_of_pos_left hpos (Nat.cast_pos (α := ℝ) |>.mpr h.n_pos)
  have hd := (abs_le.mp (hw _ hstop)).2
  have hb := (peel_heavy_load w h le_rfl).2 le_rfl
  unfold stopParam at hd hb
  linarith only [hmul, hd, hb]

/-- If all the heavy-load bounds hold then the exploration freezes inside
the critical window. The even horizon itself cannot be reached. -/
theorem Critical.goodStop_of_control (hc : Critical ξ) (hs : Safe n m (stopH ξ n))
    (ha : |density n m - alpha ξ| ≤ gap n) (hw : StopControl (stopH ξ n) w) :
    GoodStop ξ w := by
  have hδ := gap_pos hs.n_pos
  have hstop : 2*(m - coreM w) < stopH ξ n := by
    by_contra! hreach
    have hle : timeAt n (stopH ξ n) ≤ stopFrac ξ + 1000 * gap n :=
      reached_time_le hc hs ha hw le_rfl hreach
    linarith only [hle, timeAt_stopH_ge ξ hs.n_pos, hδ]
  have hlo := le_time_stopped hc hs ha hw hstop.le
  have hhi := reached_time_le hc hs ha hw hstop.le le_rfl
  exact ⟨abs_le.mpr ⟨by linarith only [hlo, hδ], by linarith only [hhi, hδ]⟩, hstop.le⟩

end Quantum3SAT
