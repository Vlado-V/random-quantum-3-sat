/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairLipschitzDefs
public import Quantum3SAT.PairLocalDefs

/-! # A linear weight for tree components

The weight `r (1 - t/K)` is at most `r` on components of size at most
`K` and is nonpositive beyond the cutoff. Its sum costs at most `rn/K`
compared with giving every component weight `r`, since the components
are disjoint.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT

namespace PairGain

variable {n m K : ℕ} {r c : ℝ}

theorem expect_weighted (m : ℕ) (g : Finset (Fin n) → ℝ) :
    (𝔼 w : PairDraw n m, ∑ S ∈ treeParts (pairEnds w), g S) =
    ∑ S : Finset (Fin n), g S * pr (fun w : PairDraw n m => TreePart (pairEnds w) S) := by
  simp_rw [treeParts, sum_filter]
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [pr_eq_expect, mul_expect]
  simp [mul_ite]

theorem expect_count (n m : ℕ) :
    (𝔼 w : PairDraw n m, partCount w) =
    ∑ S : Finset (Fin n), pr (fun w : PairDraw n m => TreePart (pairEnds w) S) := by
  simpa [partCount] using expect_weighted (n := n) m (fun _ => 1)

theorem weighted_sum_lower (T : Finset (Finset (Fin n)))
    (hs : ∑ S ∈ T, S.card ≤ n) (hc : n ≤ m + T.card) (hr : 0 < r) (K : ℕ) :
    r * ((n:ℝ) - m - n / (K:ℝ)) ≤ ∑ S ∈ T, r * (1 - (S.card:ℝ) / K) := by
  have hs' : ∑ S ∈ T, (S.card:ℝ) ≤ n := by exact_mod_cast hs
  have hc' : (n:ℝ) ≤ (m:ℝ) + T.card := by exact_mod_cast hc
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (by linarith only [hc']) (div_le_div_of_nonneg_right hs' (Nat.cast_nonneg K))) hr.le

/-- Choose the cutoff before allowing the number of sites to tend to infinity. -/
theorem choose_cutoff (hc : 1/2 < c) (hc1 : c < 1) (hr : 0 < r) (hrc : (1-c)/c < r) :
    ∃ K : ℕ, 0 < K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) - ⌊c*n⌋₊ + δ*n ≤ r * ((n:ℝ) - ⌊(1-c)*n⌋₊ - n / (K:ℝ)) := by
  have hc' : 0 < c := by linarith
  have hlim := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub c).const_mul r
  rw [sub_zero] at hlim
  obtain ⟨K, hK, hgain⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (lt_mem_nhds ((div_lt_iff₀ hc').mp hrc)))).exists
  let δ := (r * (c - 1 / (K:ℝ)) - (1-c))/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgain)
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually
    (eventually_ge_atTop 1)] with n hn
  have hf := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hc1.le) (Nat.cast_nonneg n))
  calc
    _ ≤ (1-c) * n + 2 * δ * n := by linarith only [hn, Nat.lt_floor_add_one (c*n)]
    _ = r * ((n:ℝ) - (1-c)*n - n / (K:ℝ)) := by unfold δ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub_left hf n) le_rfl) hr.le

end PairGain
end Quantum3SAT
