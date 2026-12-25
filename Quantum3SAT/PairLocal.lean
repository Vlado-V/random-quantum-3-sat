/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairLocalSplit
public import Quantum3SAT.PairPartBasic

/-!
# The probability of a fixed tree component

A tree part on `t` sites has exactly `t-1` touching rows. Partitioning the
event according to their labels isolates the factor depending on the total
number of rows. The residual event uses only `t-1` rows.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT

private theorem pr_treePart_split {n m : ℕ} (S : Finset (Fin n)) :
    pr (fun w : PairDraw n m => TreePart (pairEnds w) S) =
      ∑ T ∈ powersetCard (S.card-1) (univ : Finset (Fin m)),
        pr (fun w : PairDraw n m => TreePart (pairEnds w) S ∧ touching (pairEnds w) S ⊆ T) := by
  simp_rw [pr_eq_sum]
  rw [← sum_div, sum_comm (s := powersetCard _ _)]
  refine congrArg (· / (Fintype.card (PairDraw n m) : ℝ)) (sum_congr rfl fun w _ => ?_)
  by_cases h : TreePart (pairEnds w) S
  · have hc : (touching (pairEnds w) S).card = S.card-1 := by
      have := h.card
      omega
    have ht := mem_powersetCard.mpr ⟨subset_univ _, hc⟩
    rw [sum_eq_single_of_mem _ ht]
    · simp [h]
    · intro T hT hne
      have hn : ¬touching (pairEnds w) S ⊆ T := by
        intro hs
        exact hne (eq_of_subset_of_card_le hs (((mem_powersetCard.mp hT).2.trans hc.symm).le)).symm
      simp [hn]
  · simp [h]

/-- Exact separation of the row-count dependence for a specified tree part.
The identity includes isolated vertices and the case of too few rows. -/
theorem pr_treePart {n : ℕ} (hn : 0 < n) (m : ℕ) (S : Finset (Fin n)) :
    pr (fun w : PairDraw n m => TreePart (pairEnds w) S) =
      partWeight n m S.card * pr (fun w : PairDraw n (S.card-1) => TreePart (pairEnds w) S) := by
  rw [pr_treePart_split]
  calc
    _ = ∑ _T ∈ powersetCard (S.card-1) (univ : Finset (Fin m)),
        pr (fun w : PairDraw n (S.card-1) => TreePart (pairEnds w) S) *
          (1 - (S.card : ℝ)/n)^(2*(m-(S.card-1))) := by
      exact sum_congr rfl fun T hT =>
        PairLocal.pr_treePart_subset hn S T (mem_powersetCard.mp hT).2
    _ = _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, partWeight]
      ring

end Quantum3SAT
