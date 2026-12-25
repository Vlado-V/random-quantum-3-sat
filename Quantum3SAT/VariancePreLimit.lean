/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePreMoment

/-!
# Conditional second moments along converging initial times

The two surplus scores identify the first two empirical moments of the
random part of the next increment. We allow the index, sample size and
good realization to vary along an arbitrary sequence.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.VariancePre

variable {ξ : ℝ} {n m : ℕ}

def Near (B : ℝ) (i : ℕ) (w : Toss n m) : Prop :=
  |fullScore false B n m i (fullState i w) - n * target false B| ≤ n * gap n

structure Good (ξ : ℝ) (i : ℕ) (w : Toss n m) : Prop where
  index : i < 3 * m
  first : Near ξ i w
  second : Near (secondParam ξ n m) i w
  drift_le : |drift (fullProb n m) (fullStep n m) (fullScore false ξ n m) i
    (fullState i w)| ≤ 10^30 / (n:ℝ)

variable {k M j : ℕ → ℕ} {z : ℝ}

theorem tendsto_par (hc : Critical ξ)
    (hm : Tendsto (fun n => (M n:ℝ) / k n) atTop (𝓝 (alpha ξ))) :
    Tendsto (fun n => par ξ (k n) (M n) 0) atTop (𝓝 (rho ξ ^ 2)) := by
  have hα := hc.alpha_pos
  have hp := (tendsto_const_nhds (x := ξ)).div (hm.const_mul 3)
    (by positivity : 3 * alpha ξ ≠ 0)
  have he : ξ / (3 * alpha ξ) = rho ξ ^ 2 :=
    (div_eq_iff (by positivity)).mpr (by rw [mul_comm, hc.alpha_mul])
  simpa only [par_at_zero, density, he, Pi.div_def] using hp

theorem tendsto_secondParam (hc : Critical ξ)
    (hm : Tendsto (fun n => (M n:ℝ) / k n) atTop (𝓝 (alpha ξ))) :
    Tendsto (fun n => secondParam ξ (k n) (M n)) atTop (𝓝 (ξ * (2 - rho ξ ^ 2))) :=
  ((tendsto_par hc hm).const_sub 2).const_mul ξ

theorem tendsto_second_par (hc : Critical ξ)
    (hm : Tendsto (fun n => (M n:ℝ) / k n) atTop (𝓝 (alpha ξ))) :
    Tendsto (fun n => par (secondParam ξ (k n) (M n)) (k n) (M n) 0)
      atTop (𝓝 (2 * rho ξ ^ 2 - (rho ξ ^ 2)^2)) := by
  have hb := tendsto_par hc hm
  simpa only [par_secondParam] using (hb.const_mul 2).sub (hb.pow 2)

theorem tendsto_coef (hc : Critical ξ) (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun n => (M n:ℝ) / k n) atTop (𝓝 (alpha ξ)))
    (hj : ∀ n, j n < 3 * M n) (hz : Tendsto (fun n => (j n:ℝ) / k n) atTop (𝓝 z)) :
    Tendsto (fun n => (par ξ (k n) (M n) 0 *
      Real.exp (-leftMean ξ (k n) (M n) (j n + 1))) ^ 2) atTop
        (𝓝 ((rho ξ ^ 2 * Real.exp (-(rho ξ ^ 2) * (3 * alpha ξ - z))) ^ 2)) := by
  have hz' : Tendsto (fun n => ((j n + 1 : ℕ):ℝ) / k n) atTop (𝓝 z) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hz.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
  have hb := tendsto_par hc hm
  have hM : ∀ n, 0 < M n := fun n => by have := hj n; omega
  have hl := tendsto_leftMean hk hM hj hz' (tendsto_const_nhds (x := ξ)) hb
  have he : -(ξ - rho ξ ^ 2 * z) = -(rho ξ ^ 2) * (3 * alpha ξ - z) := by
    linear_combination hc.alpha_mul
  simpa only [he] using (hb.mul hl.neg.rexp).pow 2

theorem tendsto_moment (hc : Critical ξ) (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun n => (M n:ℝ) / k n) atTop (𝓝 (alpha ξ)))
    (w : (n : ℕ) → Toss (k n) (M n)) (hg : ∀ n, Good ξ (j n) (w n))
    (hz : Tendsto (fun n => (j n:ℝ) / k n) atTop (𝓝 z)) :
    Tendsto (fun n => secondMoment (fullProb (k n) (M n)) (fullStep (k n) (M n))
      (fullScore false ξ (k n) (M n)) (j n) (fullState (j n) (w n))) atTop
        (𝓝 (initVarIntegrand ξ z)) := by
  have hj := fun n => (hg n).index
  have h₁ := tendsto_avgPower hk hj hz tendsto_const_nhds (tendsto_par hc hm) w
    (fun n => (hg n).first)
  have h₂ := tendsto_avgPower hk hj hz (tendsto_secondParam hc hm) (tendsto_second_par hc hm) w
    (fun n => (hg n).second)
  have hd := tendsto_of_drift_bound hk (Eventually.of_forall fun n => (hg n).drift_le)
  have hl := (hd.pow 2).add ((tendsto_coef hc hk hm hj hz).mul (h₂.sub (h₁.pow 2)))
  rw [zero_pow (by decide : 2 ≠ 0), zero_add, hc.initVar_of_moments] at hl
  refine hl.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  rw [secondMoment_pre_eq hn ξ (hj n), avgPower_secondParam]
  rfl

end Quantum3SAT.VariancePre
