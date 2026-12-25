/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairTransitionTransfer
public import Quantum3SAT.PairBelowQuant
public import Quantum3SAT.PairAbove

/-!
# The satisfiability threshold for random quantum 2-SAT

For general rows, product rows and the matching test, the threshold is
one half under independent sampling and under sampling without replacement.
The conclusion applies to any sequence of clause counts converging to a
density strictly on either side of one half.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

variable {a : ℝ} {m : ℕ → ℕ}

/-- Subcritical random pair instances admit a nonzero solution with
probability tending to one. -/
theorem pairRate_below (s : Sampling) (d : Test) (ha : a < 1/2) :
    Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1) :=
  pairRate_of_raw_one s d (by linarith : a ≤ 1) (pairDraw_below ha)

/-- At every supercritical density, monotonicity lets us keep a smaller
supercritical prefix of density strictly below one. -/
theorem pairRate_above (s : Sampling) (d : Test) (ha : 1/2 < a) :
    Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0) := by
  obtain ⟨c, hc, hca⟩ := exists_between (lt_min ha (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨hca, hc1⟩ := lt_min_iff.mp hca
  refine pairRate_zero_of_smaller (b := fun n => ⌊c*n⌋₊) ?_
    (pairRate_of_raw_zero s d hc1.le (pairDraw_above hc hc1))
  exact Eventually.of_forall fun n =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right hca.le (Nat.cast_nonneg n))

/-- The two-sided threshold at density one half. -/
theorem random_quantum_two_threshold (s : Sampling) (d : Test) (a : ℝ) :
    (a < 1/2 → Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1)) ∧
    (1/2 < a → Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0)) :=
  ⟨pairRate_below s d, pairRate_above s d⟩

/-- Rounding a convergent density sequence has no effect below one half. -/
theorem pairRate_below_of_tendsto (s : Sampling) (d : Test) (ha : a < 1/2)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n => pairRate s d n (m n)) atTop (𝓝 1) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  refine pairRate_one_of_larger (b := fun n => ⌊b*n⌋₊) ?_ (pairRate_below s d hb)
  filter_upwards [eventually_gt_atTop 0, hm.eventually (gt_mem_nhds hab)] with n hn h
  exact Nat.le_floor ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp h.le)

/-- Rounding a convergent density sequence has no effect above one half. -/
theorem pairRate_above_of_tendsto (s : Sampling) (d : Test) (ha : 1/2 < a)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n => pairRate s d n (m n)) atTop (𝓝 0) := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  refine pairRate_zero_of_smaller (b := fun n => ⌊b*n⌋₊) ?_ (pairRate_above s d hb)
  filter_upwards [eventually_gt_atTop 0, hm.eventually (lt_mem_nhds hba)] with n hn h
  have he : b * n ≤ (m n : ℝ) := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h.le
  simpa only [Nat.floor_natCast] using Nat.floor_mono he

/-- Equivalently, the supremum of the satisfiable densities and the
infimum of the unsatisfiable densities both equal one half. -/
theorem pair_threshold_values (s : Sampling) (d : Test) :
    sSup {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1)} = 1/2 ∧
    sInf {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0)} = 1/2 := by
  constructor
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨0, le_rfl, pairRate_below s d (by norm_num)⟩ ?_ ?_
    · rintro a ⟨_,ha⟩
      exact le_of_not_gt fun h => one_ne_zero (tendsto_nhds_unique ha (pairRate_above s d h))
    · intro b hb
      obtain ⟨a, hba, ha⟩ := exists_between (max_lt hb (by norm_num : (0:ℝ) < 1/2))
      obtain ⟨hba, ha₀⟩ := max_lt_iff.mp hba
      exact ⟨a, ⟨ha₀.le, pairRate_below s d ha⟩, hba⟩
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨1, zero_le_one, pairRate_above s d (by norm_num)⟩ ?_ ?_
    · rintro a ⟨_,ha⟩
      exact le_of_not_gt fun h => zero_ne_one (tendsto_nhds_unique ha (pairRate_below s d h))
    · intro b hb
      obtain ⟨a, ha, hab⟩ := exists_between hb
      exact ⟨a, ⟨by linarith, pairRate_above s d ha⟩, hab⟩

end Quantum3SAT
