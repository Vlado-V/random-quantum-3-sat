/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairGainWeight
public import Quantum3SAT.PairPartMax
public import Quantum3SAT.PairLocal
public import Quantum3SAT.PairRatio

/-! # Linear gain in the mean tree-component count above the threshold

Compare loads `c` and `1-c` using the same site subsets. For each fixed
component size the dependence on the number of rows is explicit. A weighted
sum of these comparisons gives a gain on the scale of the number of sites.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT

namespace PairGain

variable {n m m' K : ℕ} {r : ℝ}

private theorem weighted_probability_le (hn : 0 < n) (hK : 0 < K) (hr : 0 < r)
    (h : ∀ t ∈ Icc 1 K, r * partWeight n m' t ≤ partWeight n m t)
    (S : Finset (Fin n)) :
    r * (1 - (S.card:ℝ) / K) * pr (fun w : PairDraw n m' => TreePart (pairEnds w) S) ≤
      pr (fun w : PairDraw n m => TreePart (pairEnds w) S) := by
  by_cases hS : 1 ≤ S.card
  · by_cases hk : S.card ≤ K
    · have he : r * (1 - (S.card:ℝ) / K) ≤ r :=
        mul_le_of_le_one_right hr.le (sub_le_self _ (by positivity))
      refine (mul_le_mul_of_nonneg_right he (pr_nonneg _)).trans ?_
      rw [pr_treePart hn m', pr_treePart hn m, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _ (mem_Icc.mpr ⟨hS, hk⟩)) (pr_nonneg _)
    · have he : 1 - (S.card:ℝ) / K ≤ 0 :=
        sub_nonpos.mpr ((one_le_div (by positivity : 0 < (K:ℝ))).mpr
          (Nat.cast_le.mpr (le_of_not_ge hk)))
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le he)
        (pr_nonneg _)).trans (pr_nonneg _)
  · have he : pr (fun w : PairDraw n m' => TreePart (pairEnds w) S) = 0 :=
      (pr_eq_zero_iff _).mpr fun _ hw => hS (one_le_card.mpr hw.nonempty)
    rw [he, mul_zero]
    exact pr_nonneg _

theorem compare (hn : 0 < n) (hK : 0 < K) (hr : 0 < r)
    (h : ∀ t ∈ Icc 1 K, r * partWeight n m' t ≤ partWeight n m t) :
    r * ((n:ℝ) - m' - n / (K:ℝ)) ≤ 𝔼 w : PairDraw n m, partCount w := by
  have : Nonempty (PairDraw n m') := ⟨fun _ _ => ⟨0, hn⟩⟩
  let g := fun S : Finset (Fin n) => r * (1 - (S.card:ℝ) / K)
  calc
    _ = 𝔼 _w : PairDraw n m', r * ((n:ℝ) - m' - n / (K:ℝ)) := (Fintype.expect_const _).symm
    _ ≤ 𝔼 w : PairDraw n m', ∑ S ∈ treeParts (pairEnds w), g S := by
      refine expect_le_expect fun w _ => weighted_sum_lower (treeParts (pairEnds w)) ?_ ?_ hr K
      · simpa only [Fintype.card_fin] using
          sum_card_treeParts_le (pairEnds w) (card_pairEnds_le w)
      · simpa only [Fintype.card_fin] using
          card_le_card_add_treeParts (pairEnds w) (card_pairEnds_le w)
    _ = ∑ S, g S * pr (fun w : PairDraw n m' => TreePart (pairEnds w) S) :=
      expect_weighted m' g
    _ ≤ ∑ S, pr (fun w : PairDraw n m => TreePart (pairEnds w) S) :=
      sum_le_sum fun S _ => weighted_probability_le hn hK hr h S
    _ = _ := (expect_count n m).symm

end PairGain

/-- Above one half, the mean exceeds the value compatible with a matching
by a positive multiple of the number of sites. -/
theorem partCount_gain {c : ℝ} (hc : 1/2 < c) (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) - ⌊c*n⌋₊ + δ * n ≤ 𝔼 w : PairDraw n ⌊c*n⌋₊, partCount w := by
  obtain ⟨r, hrc, hr, hg⟩ := exists_part_gain hc hc1
  obtain ⟨K, hK, δ, hδ, hfloor⟩ := PairGain.choose_cutoff hc hc1 hr hrc
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 1 K,
      r * partWeight n ⌊(1-c)*n⌋₊ t ≤ partWeight n ⌊c*n⌋₊ t :=
    (eventually_all_finset _).mpr fun t ht => hg t (mem_Icc.mp ht).1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hfloor, hfinite] with n hn hf h
  exact hf.trans (PairGain.compare hn hK hr h)

end Quantum3SAT
