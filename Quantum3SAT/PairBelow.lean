/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairObstruction
public import Quantum3SAT.PairBound
public import Quantum3SAT.ProbTendsto

/-! # Subcritical two-choice allocations

A minimal Hall obstruction forces every occupied site to be hit at least
twice. Summing the resulting witness bounds gives a uniform inverse-size
estimate below any fixed density less than one half.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

variable {a : ℝ} {m : ℕ → ℕ}

/-- The inverse-size estimate is uniform over all smaller row counts. -/
theorem pairDraw_not_SDR_bound (ha : a < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ}, 0 < n → m ≤ ⌊a*n⌋₊ →
      pr (fun w : PairDraw n m => ¬ SDR (pairEnds w)) ≤ C / n := by
  have ha₀ : 0 ≤ max a 0 := le_max_right _ _
  have ha₁ : max a 0 < 1/2 := max_lt ha (by norm_num)
  obtain ⟨C, hC, hsum⟩ := pairBound_sum ha₀ ha₁
  refine ⟨C, hC, ?_⟩
  intro n m hn hm
  have hfloor : ⌊a*n⌋₊ ≤ ⌊max a 0 * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hm' : (m : ℝ) ≤ max a 0 * n :=
    (Nat.le_floor_iff (mul_nonneg ha₀ (Nat.cast_nonneg _))).mp (hm.trans hfloor)
  exact (pair_obstruction_le hn).trans (hsum hn hm')

/-- The number of rows may vary with the number of sites as long as the
ratio eventually stays below a fixed subcritical bound. -/
theorem pairDraw_not_SDR_tendsto_zero (ha : a < 1/2)
    (hm : ∀ᶠ n : ℕ in atTop, m n ≤ ⌊a*n⌋₊) :
    Tendsto (fun n => pr (fun w : PairDraw n (m n) => ¬ SDR (pairEnds w))) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := pairDraw_not_SDR_bound ha
  refine pr_tendsto_zero (f := fun n => C / n) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, hm] with n hn h
  exact hC hn h

theorem pairDraw_SDR_tendsto_one (ha : a < 1/2)
    (hm : ∀ᶠ n : ℕ in atTop, m n ≤ ⌊a*n⌋₊) :
    Tendsto (fun n => pr (fun w : PairDraw n (m n) => SDR (pairEnds w))) atTop (𝓝 1) := by
  have hΩ : ∀ᶠ n : ℕ in atTop, Nonempty (PairDraw n (m n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨fun _ _ => ⟨0, hn⟩⟩
  simpa only [not_not] using pr_tendsto_not hΩ (pairDraw_not_SDR_tendsto_zero ha hm)

/-- For any sequence tending to a subcritical density, distinct representatives
exist with probability tending to one. -/
theorem pairDraw_below_of_tendsto (ha : a < 1/2)
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => pr (fun w : PairDraw n (m n) => SDR (pairEnds w))) atTop (𝓝 1) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  refine pairDraw_SDR_tendsto_one hb ?_
  filter_upwards [eventually_gt_atTop 0, hm.eventually (gt_mem_nhds hab)] with n hn h
  exact Nat.le_floor ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp h.le)

theorem pairDraw_not_SDR_below (ha : a < 1/2) :
    Tendsto (fun n : ℕ => pr (fun w : PairDraw n ⌊a*n⌋₊ => ¬ SDR (pairEnds w))) atTop (𝓝 0) :=
  pairDraw_not_SDR_tendsto_zero ha (Eventually.of_forall fun _ => le_rfl)

theorem pairDraw_below (ha : a < 1/2) :
    Tendsto (fun n : ℕ => pr (fun w : PairDraw n ⌊a*n⌋₊ => SDR (pairEnds w))) atTop (𝓝 1) :=
  pairDraw_SDR_tendsto_one ha (Eventually.of_forall fun _ => le_rfl)

end Quantum3SAT
