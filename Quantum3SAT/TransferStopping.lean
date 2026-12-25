/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferCover
public import Quantum3SAT.Limits

/-! # Uncensored first failure

Every possible list fails by `6*n`. Hence the first-failure distribution on
lists of that length is exact for a process of arbitrary longer duration.
Its survival function is the satisfiability probability at every integer.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

open ProbabilityTheory MeasureTheory

variable {n m : ℕ}

/-- The full first-failure law, computed on a list long enough to force failure. -/
noncomputable def stoppingProb (s : Sampling) (d : Test) (n : ℕ) (P : ℕ → Prop) : ℝ :=
  sampleProb s (fun w : Fin (6*n) → Triple n => P (firstFailure d w))

theorem six_le_triples (hn : 100 ≤ n) : 6 * n ≤ Fintype.card (Triple n) := by
  rw [triple_card]
  have hc := cube_le_choose_three (n := n) (by omega)
  have hm : 100 ^ 2 * n ≤ n ^ 3 := by
    rw [show n ^ 3 = n ^ 2 * n by ring]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn _)
  omega

/-- No continuation of the list can change the first failure. -/
theorem stoppingProb_extension (s : Sampling) (d : Test) (hn : 3 ≤ n) (hm : 6*n ≤ m)
    (hb : s = .distinct → m ≤ Fintype.card (Triple n)) (P : ℕ → Prop) :
    sampleProb s (fun w : Fin m → Triple n => P (firstFailure d w)) = stoppingProb s d n P := by
  unfold stoppingProb
  rw [← sampleProb_prefix s hn hm hb]
  refine sampleProb_congr s fun w => ?_
  rw [firstFailure_prefix, min_eq_left ((firstFailure_le_six d w (by omega)).trans
    (Nat.le_succ _))]

/-- The full first failure has the exact survival law at every integer cutoff. -/
theorem stoppingProb_survival (s : Sampling) (d : Test) (hn : 100 ≤ n) (m : ℕ) :
    stoppingProb s d n (fun t => m < t) = rate s d n m := by
  unfold stoppingProb rate
  by_cases hm : m ≤ 6*n
  · rw [← sampleProb_prefix s (by omega) hm (fun _ => six_le_triples hn)]
    refine sampleProb_congr _ fun w => ?_
    simp only [lt_firstFailure_iff]
    exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨hm, hw⟩⟩
  · refine (sampleProb_zero s ?_).trans (sampleProb_zero s ?_).symm
    · exact fun w => not_lt.mpr ((firstFailure_le_six d w (by omega)).trans (by omega))
    · exact fun w => test_fails_six d w (by omega) (by omega)

/-- The first unsatisfiable prefix converges to a centered Gaussian after rescaling.
This statement uses the full first-failure law in both sampling models. -/
theorem stopping_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test)
    (h : GaussianWindow (rate s d) (alpha ξ) (sigma ξ)) :
    TendstoUniformly
      (fun n x => stoppingProb s d n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop := by
  simp only [cdf_gaussianReal_scaled _ _ hc.sigma_pos, sub_zero]
  apply tendstoUniformly_normalCDF hc.sigma_pos
  · refine Eventually.of_forall fun n => ⟨?_, fun _ => sampleProb_mem s _⟩
    intro x y hxy
    exact sampleProb_mono s fun _ hw => hw.trans hxy
  intro x
  apply (h.floor_compl hc.alpha_pos x).congr'
  filter_upwards [eventually_ge_atTop 100, eventually_window_nonneg hc.alpha_pos x] with n hn hx
  rw [← stoppingProb_survival s d hn]
  unfold stoppingProb
  rw [← sampleProb_not s (by omega) (six_le_triples hn)]
  refine sampleProb_congr s fun w => ?_
  simp only [centeredCount_le_iff (by omega) hx, not_lt]

end Quantum3SAT
