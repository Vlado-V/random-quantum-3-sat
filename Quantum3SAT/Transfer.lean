/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferCompare
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Transfer of limiting laws from the matching problem

The finite-size comparison is uniform in the number of clauses, including
those beyond the sparsity horizon. It thus applies to every sequence of
clause counts without additional growth assumptions.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

/-- Extending the observation period beyond the horizon changes the first-failure
law by at most the probability of the exceptional event. -/
theorem firstFailure_censor_diff_le (hc : SparseCriterion) (s : Sampling) (d : Test)
    (hn : 1000 ≤ n) (hm : horizon n ≤ m) (hb : s = .distinct → m ≤ Fintype.card (Triple n))
    (P : ℕ → Prop) :
    |sampleProb s (fun w : Fin m → Triple n => P (firstFailure d w)) - firstProb s d n P| ≤
      7548 / n := by
  unfold firstProb
  rw [← sampleProb_prefix s (by omega) hm hb]
  refine (sampleProb_diff_le s (fun w => ¬ SparseInitial w) ?_).trans
    (sampleProb_not_sparseInitial_le s hn m)
  intro w hw
  have hle : firstFailure d w ≤ horizon n + 1 :=
    ((not_not.mp hw).firstFailure_le hc (by omega) d).trans (by unfold horizon; omega)
  simp only [firstFailure_prefix, min_eq_left hle]

/-- Any asymptotic matching probability transfers to both quantum models. -/
theorem tendsto_rate (hc : SparseCriterion) (s : Sampling) (d : Test)
    {m : ℕ → ℕ} {p : ℝ} (h : Tendsto (fun n => rate .iid .matching n (m n)) atTop (𝓝 p)) :
    Tendsto (fun n => rate s d n (m n)) atTop (𝓝 p) := by
  refine h.congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (7548:ℝ)) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1000] with n hn
  rw [dist_comm, Real.dist_eq]
  exact rate_iid_diff_le hc s d hn _

theorem gaussianWindow_rate {α σ : ℝ}
    (hc : SparseCriterion) (h : GaussianWindow (rate .iid .matching) α σ)
    (s : Sampling) (d : Test) : GaussianWindow (rate s d) α σ :=
  fun m x hm => tendsto_rate hc s d (h m x hm)

end Quantum3SAT
