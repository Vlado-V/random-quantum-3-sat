/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairTransitionPrefix

/-!
# Comparison of quantum and classical two-choice tests

Sparsity controls the discrepancy between the two quantum events and
the matching event up to the horizon. Since there are more rows than
sites at that horizon, monotonicity gives the same bound thereafter.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
namespace Quantum3SAT

variable {n m : ℕ}

/-- On sparse indexed supports all tests are equivalent, regardless
of whether some supports repeat. -/
theorem Sparse.holds_iff {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] {e : I → Finset V}
    (hs : Sparse e) (d : Test) : d.holds e ↔ SDR e := by
  cases d with
  | general => exact hs.sdr_iff.1
  | product => exact hs.sdr_iff.2
  | matching => rfl

theorem pairRate_diff_le (s : Sampling) (d : Test) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |pairRate s d n m - pairRate s .matching n m| ≤ 750000 / n := by
  let B := fun w : Mixture n (fun _ : Fin m => 2) => ¬ Sparse (mixSupports w)
  have hB : pr B ≤ 7500 / n := pr_mixture_not_sparse_le hn hm (fun _ => by decide)
  have he (w : Mixture n (fun _ : Fin m => 2)) (hw : ¬ B w) :
      d.holds (mixSupports w) ↔ Test.matching.holds (mixSupports w) :=
    (not_not.mp hw).holds_iff d
  cases s with
  | iid =>
    refine (pr_diff_le B he).trans (hB.trans ?_)
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  | distinct =>
    let D := {w : Mixture n (fun _ : Fin m => 2) // Function.Injective (mixSupports w)}
    refine (pr_diff_le (fun w : D => B w.val) (fun w => he w.val)).trans ?_
    have hh := pr_conditional_distinct_le (d := fun _ : Fin m => 2) hn hm (fun _ => by decide) B
    rw [show (750000:ℝ) = 100 * 7500 by norm_num, mul_div_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hB (by norm_num))

/-- A bound uniform in the number of clauses, including densities
strictly larger than the range of the sparsity estimate. -/
theorem pairRate_uniform_diff (s : Sampling) (d : Test) (hn : 1000 ≤ n) (m : ℕ) :
    |pairRate s d n m - pairRate s .matching n m| ≤ 750000 / n := by
  rcases le_or_gt m (horizon n) with hm | hm
  · exact pairRate_diff_le s d hn hm
  have hh : n < horizon n := by unfold horizon; omega
  have hb := pairRate_diff_le s d hn (m := horizon n) le_rfl
  rw [pairRate_matching_zero s hh, sub_zero, abs_of_nonneg (pairRate_nonneg _ _ _ _)] at hb
  rw [pairRate_matching_zero s (hh.trans hm), sub_zero, abs_of_nonneg (pairRate_nonneg _ _ _ _)]
  exact (pairRate_antitone s d (by omega : 2 ≤ n) hm.le).trans hb

/-- Any limiting probability for the matching test transfers to both
quantum tests on the same sequence of support counts. -/
theorem pairRate_of_matching (s : Sampling) (d : Test) {M : ℕ → ℕ} {p : ℝ}
    (h : Tendsto (fun n => pairRate s .matching n (M n)) atTop (𝓝 p)) :
    Tendsto (fun n => pairRate s d n (M n)) atTop (𝓝 p) := by
  refine h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (750000:ℝ))
    (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [eventually_ge_atTop 1000] with n hn
  rw [dist_comm, Real.dist_eq]
  exact pairRate_uniform_diff s d hn (M n)

end Quantum3SAT
