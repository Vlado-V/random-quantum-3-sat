/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherWeightCount
public import Quantum3SAT.HigherWeightSpecial

/-! # Recurrence for the alternating dimension formula

Label the clauses through the selected site by distinct local basis indices.
After deleting this site in each branch, it contributes the constant factor
`q v`. For a fixed subset of clauses, summing over the branches that retain
it restores exactly its original site weight.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {q : V → ℕ}

/-- The signed product with the selected site omitted. -/
private def away (q : V → ℕ) (e : I → Finset V) (v : V) (S : Finset I) : ℚ :=
  (-1:ℚ)^S.card * ∏ w ∈ univ.erase v, siteWeight (q w) (deg e S w)

private theorem factor_at (q : V → ℕ) (e : I → Finset V) (v : V) :
    formula q e = ∑ S : Finset I, siteWeight (q v) (deg e S v) * away q e v S := by
  unfold formula
  refine sum_congr rfl fun S _ => ?_
  unfold away
  rw [← prod_erase_mul _ _ (mem_univ v)]
  ring

/-- Reindex a branch sum by subsets of the original clause set. -/
private theorem branch_sum (hq : Good q) (e : I → Finset V) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) :
    formula q (residual q e v ℓ j) =
      ∑ S : Finset I, if S ⊆ retained q e v ℓ j then (q v : ℚ) * away q e v S else 0 := by
  rw [factor_at _ _ v, ← sum_filter]
  refine sum_bij (fun S _ => S.map (Function.Embedding.subtype (· ∈ retained q e v ℓ j)))
    ?_ ?_ ?_ ?_
  · intro S _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    exact i.property
  · intro S _ T _ he
    exact map_injective _ he
  · intro S hS
    exact ⟨S.subtype (· ∈ retained q e v ℓ j), mem_univ _,
      map_subtype_retained e v ℓ j (mem_filter.mp hS).2⟩
  · intro S _
    rw [deg_residual_self, siteWeight_zero (hq v)]
    unfold away
    rw [card_map]
    refine congrArg _ (congrArg _ (prod_congr rfl fun w hw => ?_))
    rw [deg_residual_of_ne q e v ℓ j S (mem_erase.mp hw).1]

/-- The formula obeys the same branching identity as the actual dimensions. -/
theorem formula_recurrence (hq : Good q) (e : I → Finset V) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) :
    (q v : ℚ) * formula q e = ∑ j, formula q (residual q e v ℓ j) := by
  simp_rw [branch_sum hq e v ℓ]
  rw [sum_comm, factor_at q e v, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [siteWeight_eq_branches e v ℓ hq S, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

end
end Quantum3SAT.LocalDim
