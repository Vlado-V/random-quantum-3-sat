/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairBelow
public import Quantum3SAT.PairCondition
public import Quantum3SAT.PairTransitionCompare

/-! # Quantitative two-choice bounds below density one half

Keeping the dependence on the density in the cubic geometric sum
allows the density to approach one half from below. The same estimate
applies after conditioning and comparison with the two quantum tests.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

/-- Evaluate the subcritical bound at the actual density. -/
theorem pairDraw_not_SDR_explicit {n m : ℕ} (hm : 2*m < n) :
    pr (fun w : PairDraw n m => ¬ SDR (pairEnds w)) ≤
      12 * (n : ℝ)^3 / ((n : ℝ) - 2*m)^4 := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 2 * (m : ℝ) < n := by exact_mod_cast hm
  have ha : (m : ℝ) / n < 1/2 := (div_lt_iff₀ hn').mpr (by linarith only [hm'])
  have hb : (m : ℝ) ≤ (m : ℝ) / n * n := (div_mul_cancel₀ _ hn'.ne').symm.le
  refine ((pair_obstruction_le hn).trans
    (pairBound_explicit (by positivity) ha hn hb)).trans_eq ?_
  rw [show 1 - 2 * ((m : ℝ) / n) = ((n : ℝ) - 2*m) / n by field_simp]
  have hd := sub_pos.mpr hm'
  field_simp

/-- The two sampling conventions and all three success tests satisfy
the same finite-size bound. -/
theorem pairRate_below_explicit (s : Sampling) (d : Test) {n m : ℕ}
    (hn : 1000 ≤ n) (hm : 2*m < n) :
    1 - pairRate s d n m ≤ 750000 / n + 12000 * (n : ℝ)^3 / ((n : ℝ) - 2*m)^4 := by
  have : NeZero n := ⟨by omega⟩
  have h := pairDraw_not_SDR_explicit hm
  rw [pr_not (fun w : PairDraw n m => SDR (pairEnds w))] at h
  have hmatch : 1 - 1000 * (1 - pr (fun w : PairDraw n m => SDR (pairEnds w))) ≤
      pairRate s .matching n m :=
    pr_pair_condition_compl s hn (by omega : m ≤ n) SDR
  have hdiff := (abs_le.mp (pairRate_uniform_diff s d hn m)).1
  rw [show 12000 * (n : ℝ)^3 / ((n : ℝ) - 2*m)^4 =
      1000 * (12 * (n : ℝ)^3 / ((n : ℝ) - 2*m)^4) by ring]
  linarith only [h, hmatch, hdiff]

/-- Subcritical convergence still holds if the distance in row count from
the transition grows faster than the three-quarter power of the site count. -/
theorem pairRate_below_of_gap (s : Sampling) (d : Test) {m : ℕ → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, 2 * m n < n)
    (hg : Tendsto (fun n : ℕ => ((n : ℝ) - 2*m n)^4 / (n : ℝ)^3) atTop atTop) :
    Tendsto (fun n => pairRate s d n (m n)) atTop (𝓝 1) := by
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (750000 : ℝ)).add
    (tendsto_const_nhds (x := (12000 : ℝ)) |>.div_atTop hg)
  have hl := hb.const_sub 1
  rw [add_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => pairRate_le_one _ _ _ _)
  filter_upwards [eventually_ge_atTop 1000, hm] with n hn h
  rw [div_div_eq_mul_div]
  linarith only [pairRate_below_explicit s d hn h]

end Quantum3SAT
