/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopDefs
public import Quantum3SAT.CoreLawBasic
public import Quantum3SAT.LimitsDefs

/-! # The surplus score on the frozen core

Every occupied bin contains at least two slots. Thus the non-affine part of
the score is quadratic in the distance from the unit thinning parameter.
-/

@[expose] public section
open Filter Topology Finset ProbabilityTheory
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

private theorem coreM_bound (w : Toss n m) : coreM w ≤ m := by
  simpa only [coreM, Fintype.card_fin] using card_le_univ (coreRows w)

theorem core_time_identity (w : Toss n m) :
    (coreM w:ℝ) / n = density n m - timeAt n (2 * (m - coreM w)) := by
  unfold density timeAt
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (coreM_bound w),
    mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num), sub_div, sub_sub_cancel]

theorem centeredCount_mul_sqrt (a : ℝ) (hn : 0 < n) (m : ℕ) :
    centeredCount a n m * Real.sqrt n = n * (density n m - a) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold centeredCount density
  rw [div_mul_cancel₀ _ (by positivity : Real.sqrt n ≠ 0), mul_sub,
    mul_div_cancel₀ _ hn', mul_comm a]

private theorem final_load_sum (w : Toss n m) :
    (∑ v, ((PeelState.final w).load v : ℝ)) = 3 * (coreM w : ℝ) := by
  have h := peel_sum_load (2*m) w
  rw [peel_final] at h
  have hM := coreM_bound w
  have hc : (PeelState.final w).clock = 2 * (m - coreM w) := rfl
  rw [hc] at h
  have he : ∑ v, (PeelState.final w).load v = 3 * coreM w := by omega
  exact_mod_cast he

private theorem final_score_term (w : Toss n m) {b : ℝ} (hb : |1 - b| ≤ 1)
    (v : Fin n) :
    |score false b 0 ((PeelState.final w).load v) -
      (b * ((PeelState.final w).load v:ℝ) - if v ∈ coreBins w then 1 else 0)| ≤ (1-b)^2 := by
  change |score false b 0 (tossLoad w (coreRows w) v) -
    (b * (tossLoad w (coreRows w) v:ℝ) - if v ∈ coreBins w then 1 else 0)| ≤ _
  by_cases hv : v ∈ coreBins w
  · have h₂ := (coreRows_stable w).two_le (v := v) hv
    simp only [score, Bool.false_eq_true, ite_false, neg_zero, Real.exp_zero, one_mul,
      add_zero, ite_eq_left hv, add_sub_cancel_left, abs_pow]
    exact (pow_le_pow_of_le_one (abs_nonneg _) hb h₂).trans_eq (sq_abs _)
  · have h₀ : tossLoad w (coreRows w) v = 0 := by
      exact Nat.eq_zero_of_not_pos fun h => hv (mem_coreBins_iff.mpr h)
    simp [h₀, hv, score, sq_nonneg]

theorem postScore_final_bound (w : Toss n m) (ξ : ℝ)
    (hb : |1 - par ξ n m (2 * (m - coreM w))| ≤ 1) :
    |postScore false ξ n m (PeelState.final w) -
      (3 * (coreM w:ℝ) * par ξ n m (2 * (m - coreM w)) - coreN w)| ≤
      n * (1 - par ξ n m (2 * (m - coreM w)))^2 := by
  let b := par ξ n m (2 * (m - coreM w))
  let f := fun v => score false b 0 ((PeelState.final w).load v)
  let g := fun v => b * ((PeelState.final w).load v:ℝ) - if v ∈ coreBins w then 1 else 0
  have hg : ∑ v, g v = 3 * (coreM w:ℝ) * b - coreN w := by
    unfold g
    rw [sum_sub_distrib, ← mul_sum, final_load_sum, sum_boole, mul_comm b]
    simp [coreN]
  change |∑ v, f v - (3 * (coreM w:ℝ) * b - coreN w)| ≤ (n:ℝ) * (1-b)^2
  rw [← hg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v : Fin n, (1-b)^2 := sum_le_sum fun v _ => final_score_term w hb v
    _ = _ := by simp

end Quantum3SAT
