/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlotsBasic
public import Quantum3SAT.SlotsOrder
public import Quantum3SAT.ProbPrefix
public import Quantum3SAT.RatioDefs

/-!
# The first moment for violations of uniform sparsity

Sum the bound for prescribed marked vertices, then the bound for prescribed
clauses. The final bound applies to any lower cut-off on the size of a
witness. In particular it separates witnesses of size three from the tail.
-/

@[expose] public section
open Finset
open scoped BigOperators
namespace Quantum3SAT

variable {n m j : ℕ}

/-- Restriction to a prescribed set of clauses preserves the independent law. -/
theorem pr_heavy_subfamily_le (hn : 3 ≤ n)
    {S : Finset (Fin m)} {T : Finset (Fin n)} (hS : S.card = j) (hT : T.card + 1 = j) :
    pr (fun w : Fin m → Triple n => T ⊆ heavy (supports w) S) ≤
      ((3*j).factorial * (n:ℝ)^3) / (6^j * (n.descFactorial 3 : ℝ)^j) := by
  have := triple_nonempty hn
  let u := Function.Embedding.subtype fun i => i ∈ S
  have hu : univ.map u = S := S.attach_map_val
  refine le_trans ?_ (pr_heavy_fixed_le hn ((Fintype.card_coe S).trans hS) hT)
  rw [← pr_sublist u]
  apply le_of_eq
  apply pr_congr
  intro w
  change _ ↔ T ⊆ heavy (supports w ∘ u) univ
  rw [heavy_comp, hu]

/-- The expected number of witnesses with `j` chosen clauses and `j-1`
chosen marked vertices is bounded by `slotBound`. -/
theorem sum_pr_heavy_le (hn : 3 ≤ n) (hj : 1 ≤ j) :
    ∑ S ∈ (univ : Finset (Fin m)).powersetCard j,
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard (j-1),
        pr (fun w : Fin m → Triple n => T ⊆ heavy (supports w) S) ≤ slotBound n m j := by
  calc
    _ ≤ ∑ _S ∈ (univ : Finset (Fin m)).powersetCard j,
          ∑ _T ∈ (univ : Finset (Fin n)).powersetCard (j-1),
            ((3*j).factorial * (n:ℝ)^3) / (6^j * (n.descFactorial 3 : ℝ)^j) := by
      refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
      exact pr_heavy_subfamily_le hn (mem_powersetCard.mp hS).2
        (by rw [(mem_powersetCard.mp hT).2, Nat.sub_add_cancel hj])
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
        slotBound, ← mul_div_assoc, ← mul_assoc]

/-- First moment bound for the existence of an obstruction of prescribed size. -/
theorem pr_obstruction_card_le (hn : 3 ≤ n) (j : ℕ) :
    pr (fun w : Fin m → Triple n => ∃ S : Finset (Fin m),
      S.card = j ∧ 2 ≤ S.card ∧ S.card < (heavy (supports w) S).card + 2) ≤
      slotBound n m j := by
  by_cases hj : 1 ≤ j
  · refine le_trans ?_ (sum_pr_heavy_le hn hj)
    refine le_trans ?_ (sum_le_sum (fun S _ =>
      pr_exists_mem_le ((univ : Finset (Fin n)).powersetCard (j-1))
        (fun T (w : Fin m → Triple n) => T ⊆ heavy (supports w) S)))
    refine le_trans ?_ (pr_exists_mem_le ((univ : Finset (Fin m)).powersetCard j)
      (fun S (w : Fin m → Triple n) => ∃ T ∈ (univ : Finset (Fin n)).powersetCard (j-1),
        T ⊆ heavy (supports w) S))
    apply pr_mono
    rintro w ⟨S, hs, h2, hS⟩
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq
      (show j-1 ≤ (heavy (supports w) S).card from by omega)
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, T,
      mem_powersetCard.mpr ⟨subset_univ _, ht⟩, hT⟩
  · refine le_trans (pr_mono (Q := fun _ => False) ?_) ?_
    · rintro _ ⟨S, hs, h2, _⟩
      omega
    · rw [pr_false, slotBound]
      positivity

/-- An obstruction of size at least `J` contributes only the corresponding
tail of the first moment. -/
theorem pr_large_obstruction_le_sum (hn : 3 ≤ n) (J : ℕ) :
    pr (fun w : Fin m → Triple n => ∃ S : Finset (Fin m),
      J ≤ S.card ∧ 2 ≤ S.card ∧ S.card < (heavy (supports w) S).card + 2) ≤
      ∑ j ∈ Icc J (n+1), slotBound n m j := by
  refine le_trans ?_ (sum_le_sum (fun j _ => pr_obstruction_card_le (m := m) hn j))
  refine le_trans ?_ (pr_exists_mem_le (Icc J (n+1)) (fun j (w : Fin m → Triple n) =>
    ∃ S : Finset (Fin m), S.card = j ∧ 2 ≤ S.card ∧ S.card < (heavy (supports w) S).card + 2))
  apply pr_mono
  rintro w ⟨S, hJ, h2, hS⟩
  have hsize := card_le_univ (heavy (supports w) S)
  rw [Fintype.card_fin] at hsize
  exact ⟨S.card, mem_Icc.mpr ⟨hJ, by omega⟩, S, rfl, h2, hS⟩

/-- Uniform sparsity fails with probability at most the sum of the
witness estimates, starting at three clauses and ending at `n+1`. -/
theorem pr_not_sparse_le_sum (hn : 3 ≤ n) :
    pr (fun w : Fin m → Triple n => ¬ Sparse (supports w)) ≤
      ∑ j ∈ Icc 3 (n+1), slotBound n m j := by
  refine le_trans (pr_mono ?_) (pr_large_obstruction_le_sum hn 3)
  intro w h
  obtain ⟨S, hS, _, T, ht, hT⟩ := exists_sparse_obstruction h
  have := card_le_card hT
  exact ⟨S, hS, by omega, by omega⟩

end Quantum3SAT
