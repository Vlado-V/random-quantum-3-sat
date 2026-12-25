/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CLTScore
public import Quantum3SAT.TossSDRConcentration
public import Quantum3SAT.XorDefs

/-! # Core sizes for the coupled binary system

A fourth-root change to either side of the balance point is invisible on
the Gaussian scale. Away from this interval, the subcritical case lies in
the range of the constrained allocation estimate with high probability.
-/

@[expose] public section
open Finset Filter Topology ProbabilityTheory MeasureTheory
open scoped Classical
namespace Quantum3SAT

namespace XorWindow

private theorem pr_between {Ω : Type} [Fintype Ω] {A B : Ω → Prop}
    (h : ∀ w, A w → B w) :
    pr (fun w => B w ∧ ¬ A w) = pr B - pr A := by
  rw [pr_eq_sum, pr_eq_sum, pr_eq_sum, ← sub_div, ← sum_sub_distrib]
  refine congrArg (· / (Fintype.card Ω:ℝ)) (sum_congr rfl fun w _ => ?_)
  by_cases ha : A w
  · simp [ha, h w ha]
  · simp [ha]

/-- The parameter range for the moment bound, before applying the gap condition. -/
def regular (L M N : ℕ) : Prop :=
  L ≤ M ∧ 9999999 * N ≤ 10000000 * M

private theorem regular_of_close {n L M N : ℕ} {c : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hl : 2 * (L:ℝ) ≤ c*n)
    (hm : |(M:ℝ) / n - c| < c/20000000) (hb : |(N:ℝ) / n - c| < c/20000000) :
    regular L M N := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : (c - c/20000000) * n < (M:ℝ) :=
    (lt_div_iff₀ hn').mp (by linarith only [(abs_lt.mp hm).1])
  have hb' : (N:ℝ) < (c + c/20000000) * n :=
    (div_lt_iff₀ hn').mp (by linarith only [(abs_lt.mp hb).2])
  have hp := mul_pos hc hn'
  constructor
  · exact_mod_cast (show (L:ℝ) ≤ M by linarith only [hl, hm', hp])
  · exact_mod_cast (show 9999999 * (N:ℝ) ≤ 10000000 * M by linarith only [hm', hb', hp])

variable {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x))

include hc hx

theorem regular_limit (L : ℕ) :
    Tendsto (fun n => pr (fun w : Toss n (m n) => regular L (coreM w) (coreN w)))
      atTop (𝓝 1) := by
  have hpos := mul_pos hc.alpha_pos (pow_pos hc.rho_pos 3)
  have ht := (hc.core_asymptotics hx).1 _ (div_pos hpos (by norm_num : (0:ℝ) < 20000000))
  refine pr_tendsto_mono ?_ ht
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hpos).eventually (eventually_ge_atTop
      (2 * (L:ℝ)))] with n hn hl w hw
  exact regular_of_close hn hpos hl hw.1 hw.2

theorem gap_limit :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      coreM w ≤ coreN w + fourthCut n ∧ ¬ coreM w + fourthCut n ≤ coreN w))
      atTop (𝓝 0) := by
  have hs := (hc.coreLimits m x hx).2
  have : NullSingletonClass (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hc.variance_pos).ne'
  have ht := (pr_core_above_cutoff hs).sub (pr_core_below_cutoff hs)
  rw [sub_self] at ht
  apply ht.congr
  intro n
  exact (pr_between (fun w (hw : coreM w + fourthCut n ≤ coreN w) => by omega)).symm

end XorWindow
end Quantum3SAT
