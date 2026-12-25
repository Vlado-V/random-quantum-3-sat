/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoupleWindow

/-! # The independent-endpoint model with a fixed number of equations -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

/-- XORSAT success in the model whose three endpoints in each equation
are sampled independently. All right-hand sides have equal probability. -/
noncomputable def rawXorProbability (n m : ℕ) : ℝ :=
  pr (fun z : Toss n m × (Fin m → ZMod 2) => xorSolvable z.1 z.2)

theorem prefixLaw_rawXorProbability : PrefixLaw rawXorProbability := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, fun _ => ⟨pr_nonneg _, pr_le_one _⟩⟩
  intro k m h
  unfold rawXorProbability
  have he := pr_independent_map
    (fun u : Toss n m => fun i => u (Fin.castLE h i))
    (fun b : Fin m → ZMod 2 => fun i => b (Fin.castLE h i))
    (pr_prefix h) (pr_prefix h) (fun u : Toss n k => xorSolvable u)
  rw [← he]
  apply pr_mono
  rintro ⟨u,b⟩ ⟨x, hx⟩
  exact ⟨x, fun i => hx (Fin.castLE h i)⟩

theorem Critical.rawXor_window {ξ : ℝ} (hc : Critical ξ) :
    GaussianWindow rawXorProbability (alpha ξ) (sigma ξ) := by
  intro m x hx
  refine (gaussianWindow_rawSDR hc hc.coreLimits m x hx).congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc.xor_window hx)
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  rw [Real.dist_eq, rawSDR, ← pr_left (A := Fin (m n) → ZMod 2)]
  exact pr_diff_le _ (fun z hg => (not_not.mp hg).2.symm)

/-- Inverting the density and exchanging the two counts changes the
square-root scale by `-α^(3/2)`. -/
theorem inverse_centeredCount {α y : ℝ} {n : ℕ → ℕ} (hα : 0 < α)
    (hy : Tendsto (fun m => centeredCount α⁻¹ m (n m)) atTop (𝓝 y)) :
    Tendsto n atTop atTop ∧
      Tendsto (fun m => centeredCount α (n m) m) atTop (𝓝 (-(α ^ (3 / 2 : ℝ)) * y)) := by
  have hd := tendsto_density_of_centeredCount hy
  constructor
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hi : 0 < α⁻¹ := by positivity
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hi))
    filter_upwards [hd.eventually (lt_mem_nhds (half_lt_self hi)),
      eventually_gt_atTop 0] with m hm hm'
    exact ((lt_div_iff₀ (by positivity : 0 < (m:ℝ))).mp hm).le
  have h := (hy.const_mul (-α)).div hd.sqrt (by positivity)
  rw [Real.sqrt_inv, div_inv_eq_mul, show -α * y * Real.sqrt α = -(α ^ (3 / 2 : ℝ)) * y by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply, centeredCount, Real.sqrt_div (Nat.cast_nonneg _), ← mul_div_assoc,
    div_div_div_cancel_right₀ (by positivity : Real.sqrt m ≠ 0)]
  congr 1
  field_simp
  ring

/-- A Gaussian window in the number of equations is equivalently a
Gaussian window in the number of variables for nonincreasing tests. -/
theorem GaussianWindow.fixed_equations {P : ℕ → ℕ → ℝ} {α σ : ℝ}
    (h : GaussianWindow P α σ) (hα : 0 < α) (hσ : 0 < σ) (hp : PrefixLaw P) (y : ℝ) :
    Tendsto (fun m : ℕ => P ⌊(m:ℝ) / α + y * Real.sqrt m⌋₊ m) atTop
      (𝓝 (normalCDF ((α ^ (3 / 2 : ℝ) / σ) * y))) := by
  let n : ℕ → ℕ := fun m => ⌊(m:ℝ) / α + y * Real.sqrt m⌋₊
  have hy : Tendsto (fun m => centeredCount α⁻¹ m (n m)) atTop (𝓝 y) := by
    simpa only [n, windowFloor, inv_mul_eq_div] using
      tendsto_centeredCount_floor (inv_pos.mpr hα) y
  obtain ⟨hn, hx⟩ := inverse_centeredCount hα hy
  have ht := continuous_normalCDF.continuousAt.tendsto.comp (hx.neg.div_const σ)
  rw [show -(-(α ^ (3 / 2 : ℝ)) * y) / σ = α ^ (3 / 2 : ℝ) / σ * y by ring] at ht
  refine ht.congr_dist ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hn.eventually (h.uniform hα hσ hp _ hε)] with m hm
  rw [dist_zero_right, dist_comm, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact hm m

/-- The scaling coefficient in Goswami's fixed-equation convention for
random 3-XORSAT, allowing endpoint repetitions within an equation. -/
theorem Critical.xor_fixed_equations {ξ : ℝ} (hc : Critical ξ) (y : ℝ) :
    Tendsto (fun m : ℕ =>
      rawXorProbability ⌊(m:ℝ) / alpha ξ + y * Real.sqrt m⌋₊ m) atTop
      (𝓝 (normalCDF ((alpha ξ ^ (3 / 2 : ℝ) / sigma ξ) * y))) :=
  hc.rawXor_window.fixed_equations hc.alpha_pos hc.sigma_pos prefixLaw_rawXorProbability y

end Quantum3SAT
