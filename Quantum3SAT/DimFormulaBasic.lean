/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Splitting the alternating dimension formula at a site

Deleting the site from all supports retains the site as a free qubit. For this
reason the answers on the two branches sum to twice the original answer.
The arguments are identities of integers, with no sparsity hypotheses.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

omit [DecidableEq I] in
/-- With no clauses, all qubits are free. -/
theorem formula_empty [IsEmpty I] (e : I → Finset V) : formula e = 2 ^ Fintype.card V := by
  unfold formula
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [deg]
  · intro S _ h
    exact (h (Subsingleton.elim S ∅)).elim

/-- A summand with the local factor at `v` removed. -/
private def offSite (e : I → Finset V) (v : V) (S : Finset I) : ℤ :=
  (-1 : ℤ) ^ S.card * ∏ w ∈ univ.erase v, (2 - (deg e S w : ℤ))

omit [DecidableEq I] in
private theorem formula_factor (e : I → Finset V) (v : V) :
    formula e = ∑ S : Finset I, (2 - (deg e S v : ℤ)) * offSite e v S := by
  apply sum_congr rfl
  intro S _
  unfold offSite
  rw [← prod_erase_mul _ _ (mem_univ v)]
  ring

omit [DecidableEq I] in
private theorem formula_erase (e : I → Finset V) (v : V) :
    formula (eraseSite e v) = ∑ S : Finset I, 2 * offSite e v S := by
  rw [formula_factor _ v]
  apply sum_congr rfl
  intro S _
  have h : deg (eraseSite e v) S v = 0 := by simp [eraseSite, deg]
  rw [h, Nat.cast_zero, sub_zero]
  unfold offSite
  apply congrArg (2 * ·)
  apply congrArg ((-1 : ℤ) ^ S.card * ·)
  apply prod_congr rfl
  intro w hw
  simp [eraseSite, deg, (mem_erase.mp hw).1]

private theorem formula_skip (e : I → Finset V) (v : V) (i : I) :
    formula (skipSite e v i) =
      ∑ S : Finset I, if i ∉ S then 2 * offSite e v S else 0 := by
  change formula (eraseSite (fun j : {j : I // j ≠ i} => e j.val) v) = _
  rw [formula_erase, ← sum_filter]
  refine sum_bij (fun S _ => S.map (Function.Embedding.subtype (· ≠ i))) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S _ T _ heq
    exact map_injective _ heq
  · intro S hS
    refine ⟨S.subtype (· ≠ i), mem_univ _, ?_⟩
    rw [subtype_map]
    exact filter_true_of_mem (fun a ha hab => (mem_filter.mp hS).2 (hab ▸ ha))
  · intro S _
    simp [offSite, deg, filter_map, Function.comp_def]
    rfl

omit [Fintype I] [Fintype V] in
private theorem deg_one_eq (e : I → Finset V) (v : V) (i : I)
    (hi : v ∈ e i) (h : ∀ a, v ∈ e a → a = i) (S : Finset I) :
    deg e S v = if i ∈ S then 1 else 0 := by
  have heq : ∀ a, v ∈ e a ↔ a = i := fun a => ⟨h a, fun ha => ha.symm ▸ hi⟩
  simp [deg, card_filter, heq]

omit [Fintype I] [Fintype V] in
private theorem deg_two_eq (e : I → Finset V) (v : V) (i j : I) (hne : i ≠ j)
    (hi : v ∈ e i) (hj : v ∈ e j) (h : ∀ a, v ∈ e a → a = i ∨ a = j) (S : Finset I) :
    deg e S v = (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
  have heq : ∀ a, (if v ∈ e a then 1 else 0 : ℕ) =
      (if a = i then 1 else 0) + (if a = j then 1 else 0) := by
    intro a
    by_cases hai : a = i
    · simp [hai, hi, hne]
    by_cases haj : a = j
    · simp [haj, hj, Ne.symm hne]
    have hn : v ∉ e a := fun ha => haj ((h a ha).resolve_left hai)
    simp [hn, hai, haj]
  simp only [deg, card_filter, heq, sum_add_distrib, sum_ite_eq']

/-- The two terms correspond to skipping and retaining the unique incident clause. -/
theorem formula_one (e : I → Finset V) (v : V) (i : I)
    (hi : v ∈ e i) (h : ∀ a, v ∈ e a → a = i) :
    2 * formula e = formula (skipSite e v i) + formula (eraseSite e v) := by
  rw [formula_factor e v, formula_skip, formula_erase, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [deg_one_eq e v i hi h]
  by_cases hiS : i ∈ S <;> simp [hiS]
  ring

/-- For two incident clauses, each branch skips one. Subsets containing both
contribute zero on both sides. -/
theorem formula_two (e : I → Finset V) (v : V) (i j : I) (hne : i ≠ j)
    (hi : v ∈ e i) (hj : v ∈ e j) (h : ∀ a, v ∈ e a → a = i ∨ a = j) :
    2 * formula e = formula (skipSite e v i) + formula (skipSite e v j) := by
  rw [formula_factor e v, formula_skip, formula_skip, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [deg_two_eq e v i j hne hi hj h]
  by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp [hiS, hjS]
  ring

end Quantum3SAT
