/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalRiemannDefs

/-!
# Uniform grids with a moving endpoint

The endpoint is allowed to approach its limit from either side. The integrand
need only be continuous on a compact interval slightly larger than the one
of integration, which avoids the singularity of the partner profile.
-/

@[expose] public section
open Finset Filter MeasureTheory Topology
open scoped Interval
namespace Quantum3SAT

private theorem grid_error {f : ℝ → ℝ} {B δ ε : ℝ} {K n : ℕ}
    (hf : ContinuousOn f (Set.Icc 0 B))
    (hδ : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, dist x y < δ → dist (f x) (f y) < ε)
    (hd : 1 / (n : ℝ) < δ) (hK : (K : ℝ) / n ≤ B) :
    |(∑ i ∈ range K, f ((i : ℝ) / n)) / (n : ℝ) - ∫ x in (0:ℝ)..(K : ℝ) / n, f x| ≤
      ε * ((K : ℝ) / n) := by
  let x (i : ℕ) := (i : ℝ) / n
  have hzero : x 0 = 0 := by simp [x]
  have hmono : Monotone x := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)
  have hstep (i : ℕ) : x (i + 1) - x i = 1 / (n : ℝ) := by
    simp [x, add_div]
  have hsub (i : ℕ) (hi : i < K) : [[x i, x (i + 1)]] ⊆ Set.Icc 0 B := by
    rw [Set.uIcc_of_le (hmono (Nat.le_succ _))]
    exact Set.Icc_subset_Icc ((hzero ▸ hmono (Nat.zero_le i)) : 0 ≤ x i)
      ((hmono hi).trans hK)
  have hint (i : ℕ) (hi : i < K) : IntervalIntegrable f volume (x i) (x (i + 1)) :=
    (hf.mono (hsub i hi)).intervalIntegrable
  have he (i : ℕ) (hi : i < K) :
      |f (x i) / n - ∫ t in x i..x (i + 1), f t| ≤ ε * (1 / (n : ℝ)) := by
    have hdist (t : ℝ) (ht : t ∈ Set.uIoc (x i) (x (i + 1))) :
        ‖f (x i) - f t‖ ≤ ε := by
      rw [← dist_eq_norm]
      refine (hδ _ (hsub i hi Set.left_mem_uIcc) _ (hsub i hi (Set.uIoc_subset_uIcc ht)) ?_).le
      rw [Set.uIoc_of_le (hmono (Nat.le_succ _))] at ht
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
      exact lt_of_le_of_lt (sub_le_sub ht.2 le_rfl) ((hstep i).trans_lt hd)
    have hi' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => f (x i) - f t) hdist
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint i hi),
      intervalIntegral.integral_const, hstep, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)), one_div, inv_mul_eq_div] at hi'
    simpa only [one_div] using hi'
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := x) hint
  rw [hzero] at hs
  change |(∑ i ∈ range K, f (x i)) / (n : ℝ) - ∫ t in (0:ℝ)..x K, f t| ≤ _
  rw [← hs, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ range K, ε * (1 / (n : ℝ)) :=
      Finset.sum_le_sum (fun i hi => he i (mem_range.mp hi))
    _ = ε * ((K : ℝ) / n) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Left-endpoint sums with spacing `1/n` and a moving number of cells. -/
theorem tendsto_grid_integral {f : ℝ → ℝ} {b B : ℝ} {K : ℕ → ℕ}
    (hb : 0 < b) (hbB : b < B) (hf : ContinuousOn f (Set.Icc 0 B))
    (hK : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 b)) :
    Tendsto (fun n => (∑ i ∈ range (K n), f ((i : ℝ) / n)) / (n : ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..b, f x)) := by
  have hB := lt_trans hb hbB
  have hint : IntervalIntegrable f volume 0 B :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hB.le])
  have hp := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le hB.le] at hp
  have hlim := (hp.continuousAt (Icc_mem_nhds hb hbB)).tendsto.comp hK
  have he : Tendsto (fun n => (∑ i ∈ range (K n), f ((i : ℝ) / n)) / (n : ℝ) -
      ∫ x in (0:ℝ)..(K n : ℝ) / n, f x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hεB := div_pos hε hB
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / B) hεB
    filter_upwards [hK.eventually_lt_const hbB,
      tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hd] with n hn hstep
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (grid_error hf hδ hstep hn.le)
      ((mul_lt_mul_of_pos_left hn hεB).trans_eq (div_mul_cancel₀ _ hB.ne'))
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add hlim

end Quantum3SAT
