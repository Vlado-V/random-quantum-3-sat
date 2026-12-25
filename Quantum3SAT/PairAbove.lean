/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairFluctuation
public import Quantum3SAT.PairGain
public import Quantum3SAT.PairPartMax
public import Quantum3SAT.ProbTendsto

/-! # Failure of two-choice matching above one half -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-- Any representative system forces the tree count to equal the number of
unused sites. Above density one half this lies a linear distance below its mean. -/
theorem pairDraw_above {c : ℝ} (hc : 1/2 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => pr (fun w : PairDraw n ⌊c * n⌋₊ => SDR (pairEnds w))) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hgain⟩ := partCount_gain hc hc1
  refine pr_tendsto_zero (f := fun n => 1 / (n : ℝ) / δ ^ 2 / 4) ?_ ?_
  · filter_upwards [hgain, eventually_gt_atTop 0] with n hmean hn
    have hgap : 0 < δ * (n : ℝ) := by positivity
    have hm : ⌊c * n⌋₊ ≤ n := by
      simpa only [one_mul, Nat.floor_natCast] using
        Nat.floor_mono (mul_le_mul_of_nonneg_right hc1.le (Nat.cast_nonneg n))
    refine le_trans (pr_mono ?_) ((pr_partCount_fluctuation (m := ⌊c * n⌋₊) hn hgap).trans ?_)
    · intro w hw
      have h := hw.card_add_treeParts (card_pairEnds_le w)
      rw [Fintype.card_fin, Fintype.card_fin] at h
      have hcount : (⌊c * n⌋₊ : ℝ) + partCount w = n := by
        unfold partCount
        exact_mod_cast h
      exact le_trans (by linarith only [hcount, hmean]) (neg_le_abs _)
    · calc
        _ ≤ (n : ℝ) / 4 / (δ * n) ^ 2 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num)) (sq_nonneg _)
        _ = _ := by field_simp
  · simpa only [zero_div] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (δ ^ 2)).div_const 4

end Quantum3SAT
