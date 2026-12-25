/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalGrid

/-! # Boundedness and convergence of the deterministic variance template -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT
namespace Critical

variable {ξ : ℝ} {m H : ℕ → ℕ}

/-- The integrated variance indexed by partner draws per site. -/
theorem integral_partnerVar_radius (h : Critical ξ) :
    (∫ z in (0:ℝ)..2 * stopFrac ξ,
      partnerVarIntegrand ξ (radius (alpha ξ) (z / 2))) = partnerVar ξ :=
  h.integral_partnerVar_draw (radius_zero _) h.radius_stop
    (fun _ ht => radius_pos h.alpha_pos (lt_of_le_of_lt ht.2 h.stopFrac_lt))
    (fun _ ht => hasDerivAt_radius h.alpha_pos (lt_of_le_of_lt ht.2 h.stopFrac_lt))

private theorem partner_continuous (h : Critical ξ) :
    ContinuousOn (fun z => partnerVarIntegrand ξ (radius (alpha ξ) (z / 2)))
      (Set.Icc 0 (alpha ξ + stopFrac ξ)) := by
  intro z hz
  have ht : z / 2 < alpha ξ := by linarith [hz.2, h.stopFrac_lt]
  have hd : ContinuousAt (fun z : ℝ => z / 2) z := continuousAt_id.div_const 2
  have hr := (continuousAt_radius h.alpha_pos ht).comp (f := fun z : ℝ => z / 2) hd
  exact ((continuousAt_partnerVarIntegrand ξ (radius_pos h.alpha_pos ht)).comp
    (f := fun z : ℝ => radius (alpha ξ) (z / 2)) hr).continuousWithinAt

private theorem init_count
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 (alpha ξ))) :
    Tendsto (fun n => ((3 * m n : ℕ) : ℝ) / n) atTop (𝓝 (3 * alpha ξ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hm.const_mul 3

private theorem partner_count
    (hH : Tendsto (fun n => (H n : ℝ) / (2 * n)) atTop (𝓝 (stopFrac ξ))) :
    Tendsto (fun n => (H n : ℝ) / n) atTop (𝓝 (2 * stopFrac ξ)) := by
  refine (hH.const_mul 2).congr' (Eventually.of_forall fun n => ?_)
  rw [mul_comm 2 (n : ℝ), ← div_div, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem varTemplate_bounded (h : Critical ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => (H n : ℝ) / (2 * n)) atTop (𝓝 (stopFrac ξ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i < 3 * m n + H n, |varTemplate ξ n (m n) i| ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3 * alpha ξ + 1)).exists_bound_of_continuousOn
    (continuous_initVarIntegrand ξ).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.partner_continuous
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have h₁ : 3 * alpha ξ < 3 * alpha ξ + 1 := by linarith
  have h₂ : 2 * stopFrac ξ < alpha ξ + stopFrac ξ := by linarith [h.stopFrac_lt]
  filter_upwards [(init_count hm).eventually_lt_const h₁,
    (partner_count hH).eventually_lt_const h₂] with n hn hn' i hi
  refine le_trans ?_ (le_max_right _ _)
  rw [varTemplate, ← Real.norm_eq_abs]
  split
  · rename_i hj
    refine le_trans (hA _ ⟨by positivity, ?_⟩) (le_max_left _ _)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (Nat.cast_nonneg n)) hn.le
  · rename_i hj
    have hk := Nat.sub_lt_left_of_lt_add (le_of_not_gt hj) hi
    rw [mul_comm 2 (n : ℝ), ← div_div]
    refine le_trans (hB _ ⟨by positivity, ?_⟩) (le_max_right _ _)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk.le) (Nat.cast_nonneg n)) hn'.le

theorem varTemplate_tendsto (h : Critical ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => (H n : ℝ) / (2 * n)) atTop (𝓝 (stopFrac ξ))) :
    Tendsto (fun n => (∑ i ∈ range (3 * m n + H n), varTemplate ξ n (m n) i) / (n:ℝ))
      atTop (𝓝 (variance ξ)) := by
  have h₀ := tendsto_grid_integral (by linarith [h.alpha_pos] : 0 < 3 * alpha ξ)
    (by linarith : 3 * alpha ξ < 3 * alpha ξ + 1)
    (continuous_initVarIntegrand ξ).continuousOn (init_count hm)
  have h₁ := tendsto_grid_integral (by linarith [h.stopFrac_pos] : 0 < 2 * stopFrac ξ)
    (by linarith [h.stopFrac_lt] : 2 * stopFrac ξ < alpha ξ + stopFrac ξ)
    h.partner_continuous (partner_count hH)
  rw [h.integral_initVar] at h₀
  rw [h.integral_partnerVar_radius] at h₁
  rw [← h.variance_split]
  refine (h₀.add h₁).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sum_range_add, add_div]
  congr 2
  · exact sum_congr rfl fun i hi => (varTemplate_init (mem_range.mp hi) ξ n).symm
  · refine sum_congr rfl fun i _ => ?_
    rw [varTemplate_partner, mul_comm 2 (n : ℝ), ← div_div]

end Critical
end Quantum3SAT
