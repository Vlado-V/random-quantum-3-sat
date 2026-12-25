/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs

/-!
# Residual families at a site of low degree

Label the incident clauses by distinct basis indices. In branch `j` we keep
every clause missing the site and only the incident clause bearing label
`j`, when it exists. The site stays in the ambient space as a free factor.
-/

@[expose] public section

open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

section Definitions
variable (q : V → ℕ) (e : I → Finset V) (v : V)
  (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v))

/-- Clauses surviving in one branch. -/
def retained : Finset I := univ.filter fun i => ∀ h : v ∈ e i, ℓ ⟨i, h⟩ = j

/-- Residual supports, with the site erased. -/
def residual : ↥(retained q e v ℓ j) → Finset V := fun i => (e i.val).erase v

/-- Restrict the original product factors to the surviving clauses. -/
def residualFactors (f : I → Factors q) : ↥(retained q e v ℓ j) → Factors q :=
  fun i => f i.val

omit [Fintype V] [DecidableEq I] in
theorem mem_retained {i : I} : i ∈ retained q e v ℓ j ↔ ∀ h : v ∈ e i, ℓ ⟨i, h⟩ = j := by
  rw [retained, mem_filter, and_iff_right (mem_univ _)]

omit [Fintype V] [DecidableEq I] in
theorem deg_residual_self (S : Finset ↥(retained q e v ℓ j)) :
    deg (residual q e v ℓ j) S v = 0 := by
  simp [deg, residual]

omit [Fintype V] [DecidableEq I] in
theorem deg_residual_of_ne (S : Finset ↥(retained q e v ℓ j)) {w : V} (hw : w ≠ v) :
    deg (residual q e v ℓ j) S w =
      deg e (S.map (Function.Embedding.subtype (· ∈ retained q e v ℓ j))) w := by
  simp only [deg, residual, filter_map, card_map, Function.comp_def,
    Function.Embedding.subtype_apply, mem_erase, and_iff_right hw]
  rfl

omit [Fintype V] [DecidableEq I] in
theorem deg_map_retained_le_one (S : Finset ↥(retained q e v ℓ j)) :
    deg e (S.map (Function.Embedding.subtype (· ∈ retained q e v ℓ j))) v ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, hva⟩ := mem_filter.mp ha
  obtain ⟨hb, hvb⟩ := mem_filter.mp hb
  obtain ⟨x, _, rfl⟩ := mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := mem_map.mp hb
  have hx := (mem_retained q e v ℓ j).mp x.property hva
  have hy := (mem_retained q e v ℓ j).mp y.property hvb
  exact congrArg (fun z : {i : I // v ∈ e i} => z.val) (ℓ.injective (hx.trans hy.symm))

end Definitions

/-- Size used for well-founded induction, counting all incidences. -/
def incidenceTotal (e : I → Finset V) := ∑ i, (e i).card

end
end Quantum3SAT.LocalDim
