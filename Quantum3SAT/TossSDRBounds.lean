/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TossSDRConcentration
public import Quantum3SAT.ProbRepairDefs
public import Quantum3SAT.Limits
public import Mathlib.Combinatorics.Hall.Finite

/-! # Squeezing the matching probability between the two surplus cutoffs

The lower bound uses a uniform bound on the probability of no matching in
the range covered by the conditional core estimate. The upper bound also
applies when Hall's inequalities may fail by a fourth-root error.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

/-- Range in which the constrained allocation estimate is applied.
`L` is a lower cutoff depending only on the requested probability error. -/
def coreHallRange (L M N : ℕ) : Prop :=
  (L ≤ M ∧ 9999*N ≤ 10000*M) ∧ M ≤ N ∧ M ≤ (N-M)^4

private theorem coreHallRange_of_cutoff {n m L : ℕ} (w : Toss n m)
    (hgap : coreM w + fourthCut n ≤ coreN w)
    (hreg : L ≤ coreM w ∧ 9999*coreN w ≤ 10000*coreM w) :
    coreHallRange L (coreM w) (coreN w) := by
  have hn : coreN w ≤ n := by
    simpa [coreN] using Finset.card_le_univ (coreBins w)
  refine ⟨hreg, by omega, ?_⟩
  exact le_trans (by omega : coreM w ≤ n)
    ((le_fourthCut_pow n).trans (Nat.pow_le_pow_left (by omega) 4))

theorem rawSDR_le_rawNearSDR (n m : ℕ) : rawSDR n m ≤ rawNearSDR n m := by
  apply pr_mono
  intro w hw S
  have h := (Finset.all_card_le_biUnion_card_iff_existsInjective' (ends w)).mpr hw S
  exact h.trans (Nat.le_add_right _ _)

theorem rawNearSDR_le_core (n m : ℕ) :
    rawNearSDR n m ≤ pr (fun w : Toss n m => coreM w ≤ coreN w + fourthCut n) := by
  apply pr_mono
  intro w hw
  exact hw (coreRows w)

private theorem lower_mass_le {n m L : ℕ} {ε : ℝ}
    (hbad : pr (fun w : Toss n m => coreHallRange L (coreM w) (coreN w) ∧
      ¬ SDR (ends w)) ≤ ε) :
    pr (fun w : Toss n m => coreM w + fourthCut n ≤ coreN w ∧
      L ≤ coreM w ∧ 9999 * coreN w ≤ 10000 * coreM w) ≤ rawSDR n m + ε := by
  refine le_trans ?_ (add_le_add_right hbad (rawSDR n m))
  refine le_trans (pr_mono ?_) (pr_or_le (fun w => SDR (ends w)) _)
  intro w hw
  exact or_iff_not_imp_left.mpr fun h => ⟨coreHallRange_of_cutoff w hw.1 hw.2, h⟩

variable {ξ : ℝ} (hc : Critical ξ) (hcore : CoreLimits ξ)

include hc hcore

theorem gaussianWindow_rawSDR_of_bound
    (hbad : ∀ ε > (0:ℝ), ∃ L : ℕ, ∀ n m : ℕ, pr (fun w : Toss n m =>
      coreHallRange L (coreM w) (coreN w) ∧ ¬ SDR (ends w)) ≤ ε) :
    GaussianWindow rawSDR (alpha ξ) (sigma ξ) := by
  intro m x hx
  obtain ⟨hm, hs⟩ := hcore m x hx
  let μ := gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal
  have : NullSingletonClass μ :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hc.variance_pos).ne'
  rw [← cdf_core_surplus hc x, tendsto_order]
  constructor
  · intro b hb
    let ε := (cdf μ 0 - b) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hb)
    obtain ⟨L, hL⟩ := hbad ε hε
    have hpos := mul_pos hc.alpha_pos (pow_pos hc.rho_pos 3)
    have hreg := pr_core_regular hs hpos hm L
    have ht := ((pr_core_below_cutoff hs).add hreg).sub_const 1
    have hlt : b + ε < cdf μ 0 + 1 - 1 := by
      change b < cdf μ 0 at hb
      unfold ε
      linarith
    filter_upwards [ht.eventually (lt_mem_nhds hlt), pr_eventually_nonempty hreg] with n hn _
    have h := hn.trans_le ((pr_and_ge _ _).trans (lower_mass_le (hL n (m n))))
    exact lt_of_add_lt_add_right h
  · intro b hb
    filter_upwards [(pr_core_above_cutoff hs).eventually (gt_mem_nhds hb)] with n hn
    exact ((rawSDR_le_rawNearSDR _ _).trans (rawNearSDR_le_core _ _)).trans_lt hn

theorem gaussianWindow_rawNearSDR_of_rawSDR
    (h : GaussianWindow rawSDR (alpha ξ) (sigma ξ)) :
    GaussianWindow rawNearSDR (alpha ξ) (sigma ξ) := by
  intro m x hx
  have hs := (hcore m x hx).2
  have : NullSingletonClass (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hc.variance_pos).ne'
  have ht := pr_core_above_cutoff hs
  rw [cdf_core_surplus hc] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h m x hx) ht
    (Eventually.of_forall fun _ => rawSDR_le_rawNearSDR _ _)
    (Eventually.of_forall fun _ => rawNearSDR_le_core _ _)

end Quantum3SAT
