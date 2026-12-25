/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Quantum3SAT.CriticalRadius

/-!
# Uniform bounds in the peeling window

The safe time interval stays away from exhaustion of the pool. In particular
the thinning parameter stays within a fixed distance of one, uniformly in
the terminal parameter and in the number of sites.
-/

@[expose] public section
namespace Quantum3SAT

variable {n m H h : ℕ} {B : ℝ}

theorem Safe.mono (hs : Safe n m H) (hh : h ≤ H) : Safe n m h := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, le_trans ?_ hs.2.2.2⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)

theorem Safe.n_pos (hs : Safe n m h) : 0 < n := lt_of_lt_of_le (by decide) hs.1

theorem Safe.density_bounds (hs : Safe n m h) : 0.91 ≤ density n m ∧ density n m ≤ 0.93 :=
  ⟨hs.2.1, hs.2.2.1⟩

theorem Safe.time_bounds (hs : Safe n m h) : 0 ≤ timeAt n h ∧ timeAt n h ≤ 0.31 :=
  ⟨by unfold timeAt; positivity, hs.2.2.2⟩

theorem Safe.integer_bounds (hs : Safe n m h) :
    91*n ≤ 100*m ∧ 100*m ≤ 93*n ∧ 100*h ≤ 62*n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hs.n_pos
  have h₁ := (le_div_iff₀ hn).mp hs.density_bounds.1
  have h₂ := (div_le_iff₀ hn).mp hs.density_bounds.2
  have h₃ := (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp hs.time_bounds.2
  exact ⟨by exact_mod_cast (by linarith : 91 * (n:ℝ) ≤ 100 * m),
    by exact_mod_cast (by linarith : 100 * (m:ℝ) ≤ 93 * n),
    by exact_mod_cast (by linarith : 100 * (h:ℝ) ≤ 62 * n)⟩

theorem radius_window_bounds {a u : ℝ}
    (ha : 0.91 ≤ a) (_hb : a ≤ 0.93) (hu : 0 ≤ u) (ht : u ≤ 0.31) :
    0.86 ≤ radius a u ∧ radius a u ≤ 1 := by
  have ha₀ : 0 < a := by linarith
  have hta : u < a := by linarith
  refine ⟨?_, radius_le_one ha₀ hu hta.le⟩
  apply (pow_le_pow_iff_left₀ (by norm_num) (radius_pos ha₀ hta).le (by decide : 3 ≠ 0)).mp
  rw [radius_cube ha₀ hta.le]
  have hratio : u / a ≤ 0.35 := (div_le_iff₀ ha₀).mpr (by linarith)
  linarith

theorem lam_window_bounds {a u : ℝ}
    (ha : 0.91 ≤ a) (hb : a ≤ 0.93) (hu : 0 ≤ u) (ht : u ≤ 0.31) :
    2 ≤ lam a u ∧ lam a u ≤ 2.8 := by
  obtain ⟨hr, hs'⟩ := radius_window_bounds ha hb hu ht
  have ha₀ : 0 ≤ a := by linarith
  have hr₀ : 0 ≤ radius a u := by linarith
  unfold lam
  constructor
  · refine le_trans (by norm_num : (2 : ℝ) ≤ 3 * 0.91 * 0.86 ^ 2) ?_
    gcongr
  · refine le_trans ?_ (by norm_num : (3 : ℝ) * 0.93 * 1 ^ 2 ≤ 2.8)
    gcongr

theorem Safe.radius_bounds (hs : Safe n m h) :
    0.86 ≤ radius (density n m) (timeAt n h) ∧ radius (density n m) (timeAt n h) ≤ 1 :=
  radius_window_bounds hs.density_bounds.1 hs.density_bounds.2 hs.time_bounds.1 hs.time_bounds.2

theorem Safe.lam_bounds (hs : Safe n m h) :
    2 ≤ lam (density n m) (timeAt n h) ∧ lam (density n m) (timeAt n h) ≤ 2.8 :=
  lam_window_bounds hs.density_bounds.1 hs.density_bounds.2 hs.time_bounds.1 hs.time_bounds.2

theorem Safe.par_bounds (hs : Safe n m h) (hb : Param B) :
    0.5 ≤ par B n m h ∧ par B n m h ≤ 1.5 := by
  obtain ⟨hl, hu⟩ := hs.lam_bounds
  have hpos : 0 < lam (density n m) (timeAt n h) := by linarith
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hb.1]), (div_le_iff₀ hpos).mpr (by linarith [hb.2])⟩

theorem Safe.pool_bounds (hs : Safe n m h) :
    n ≤ 3 * (m - h / 2) - 1 - h % 2 ∧ 3 * (m - h / 2) - 1 - h % 2 ≤ 3 * n := by
  have hn := hs.1
  obtain ⟨h₁, h₂, h₃⟩ := hs.integer_bounds
  omega

end Quantum3SAT
