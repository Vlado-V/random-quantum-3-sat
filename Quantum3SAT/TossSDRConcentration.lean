/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TossSDRDefs
public import Quantum3SAT.LimitsMoving
public import Quantum3SAT.LimitsShift

/-! # Concentration of the core parameters in the Hall estimate

The row count has a positive limiting density. A one-sided tightness bound on
the surplus then ensures that the ratio of rows to bins is close enough to one.
The two fourth-root cutoffs have the same limiting probability.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

private theorem core_ratio_of_bounds {c z : ℝ} {n L M N : ℕ} (hn : 0 < n)
    (hl : 2 * (L:ℝ) ≤ c*n) (hz : 20000 * (-z) ≤ c * Real.sqrt n)
    (hm : |(M:ℝ) / n - c| < c/2) (hs : z < ((M:ℝ) - N) / Real.sqrt n) :
    L ≤ M ∧ 9999*N ≤ 10000*M := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : c/2 * n ≤ (M:ℝ) := (le_div_iff₀ hn').mp (by linarith only [(abs_lt.mp hm).1])
  have hs' := (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hs
  have hz' := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg n)
  rw [mul_assoc c, Real.mul_self_sqrt hn'.le] at hz'
  have hm0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  constructor
  · exact_mod_cast (show (L:ℝ) ≤ M by linarith only [hl, hm'])
  · exact_mod_cast (show 9999*(N:ℝ) ≤ 10000*M by linarith only [hm', hz', hs', hm0])

variable {m : ℕ → ℕ} {μ : Measure ℝ}
  (hs : ∀ y : ℝ, Tendsto (fun n => pr (fun w : Toss n (m n) =>
    ((coreM w : ℝ) - coreN w) / Real.sqrt n ≤ y)) atTop (𝓝 (cdf μ y)))

include hs

theorem pr_core_regular {c : ℝ} (hc : 0 < c)
    (hm : ∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |(coreM w:ℝ) / n - c| < ε)) atTop (𝓝 1)) (L : ℕ) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      L ≤ coreM w ∧ 9999 * coreN w ≤ 10000 * coreM w)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot μ).eventually
      (gt_mem_nhds (show 0 < 1 - b by linarith))).exists
    have hm' := hm (c/2) (by positivity)
    have ht := (hm'.add ((hs z).const_sub 1)).sub_const 1
    have hbt : b < 1 + (1 - cdf μ z) - 1 := by linarith
    filter_upwards [ht.eventually (lt_mem_nhds hbt), pr_eventually_nonempty hm',
      eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
        (eventually_ge_atTop (2 * (L:ℝ))), (sqrt_nat_atTop.const_mul_atTop hc).eventually
        (eventually_ge_atTop (20000 * (-z)))] with n ht' _ hn hl hzn
    rw [← pr_not] at ht'
    refine ht'.trans_le ((pr_and_ge _ _).trans (pr_mono ?_))
    intro w hw
    exact core_ratio_of_bounds hn hl hzn hw.1 (lt_of_not_ge hw.2)
  · intro b hb
    exact Eventually.of_forall fun _ => (pr_le_one _).trans_lt hb

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem pr_core_below_cutoff :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      coreM w + fourthCut n ≤ coreN w)) atTop (𝓝 (cdf μ 0)) := by
  have ht := fourthCut_div_sqrt.neg
  rw [neg_zero] at ht
  apply (pr_cdf_moving hs ht).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply pr_congr
  intro w
  rw [← neg_div, div_le_div_iff_of_pos_right (by positivity : 0 < Real.sqrt n)]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
  constructor <;> intro h <;> linarith

theorem pr_core_above_cutoff :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      coreM w ≤ coreN w + fourthCut n)) atTop (𝓝 (cdf μ 0)) := by
  apply (pr_cdf_moving hs fourthCut_div_sqrt).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply pr_congr
  intro w
  rw [div_le_div_iff_of_pos_right (by positivity : 0 < Real.sqrt n)]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
  constructor <;> intro h <;> linarith

end Quantum3SAT
