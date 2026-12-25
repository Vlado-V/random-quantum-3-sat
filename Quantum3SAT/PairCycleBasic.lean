/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaSquare

/-!
# Counting representatives by deleting one clause

When deleting a clause leaves exactly one matching avoiding each prescribed
site of that clause, evaluation at the deleted clause is a bijection onto
its support. The supports of the other clauses may have arbitrary sizes.
-/

@[expose] public section

open Finset
open scoped Classical

namespace Quantum3SAT

variable {I V : Type} [DecidableEq I] {e : I → Finset V}

private theorem restore_representative {i : I} {v : V} (hv : v ∈ e i)
    {a : {j : I // j ≠ i} → V} (ha : Function.Injective a)
    (he : ∀ j, a j ∈ e j.val) (hr : ∀ j, a j ≠ v) :
    ∃ f : I → V, (Function.Injective f ∧ ∀ j, f j ∈ e j) ∧ f i = v := by
  let f (j : I) := if h : j ≠ i then a ⟨j, h⟩ else v
  have hi : f i = v := by simp [f]
  have hj (j : I) (h : j ≠ i) : f j = a ⟨j, h⟩ := dite_eq_left h
  refine ⟨f, ⟨?_, ?_⟩, hi⟩
  · intro j k hjk
    by_cases h : j = i
    · subst j
      by_contra hk
      exact hr ⟨k, Ne.symm hk⟩ ((hj k (Ne.symm hk)).symm.trans (hjk.symm.trans hi))
    · by_cases hk : k = i
      · subst k
        exact (hr ⟨j, h⟩ ((hj j h).symm.trans (hjk.trans hi))).elim
      · rw [hj j h, hj k hk] at hjk
        exact congrArg Subtype.val (ha hjk)
  · intro j
    by_cases h : j = i
    · rwa [h, hi]
    · rw [hj j h]
      exact he ⟨j, h⟩

variable [Fintype I] [Fintype V] [DecidableEq V]

/-- Rooting the remaining family at each candidate representative gives
exactly one completion of that choice. -/
theorem sdrCount_eq_card_of_rooted_delete (i : I)
    (h : ∀ v ∈ e i, ∃! a : {j : I // j ≠ i} → V,
      Function.Injective a ∧ (∀ j, a j ∈ e j.val) ∧ ∀ j, a j ≠ v) :
    sdrCount e = (e i).card := by
  unfold sdrCount
  refine card_bij (fun f _ => f i) ?_ ?_ ?_
  · exact fun _ hf => (mem_filter.mp hf).2.2 i
  · intro f hf g hg he
    obtain ⟨hfi, hfe⟩ := (mem_filter.mp hf).2
    obtain ⟨hgi, hge⟩ := (mem_filter.mp hg).2
    have ha : (fun j : {j : I // j ≠ i} => f j.val) = (fun j => g j.val) :=
      (h (f i) (hfe i)).unique
        ⟨hfi.comp Subtype.val_injective, fun j => hfe j.val, fun j hj => j.property (hfi hj)⟩
        ⟨hgi.comp Subtype.val_injective, fun j => hge j.val,
          fun j hj => j.property (hgi (hj.trans he))⟩
    funext j
    by_cases hj : j = i
    · rwa [hj]
    · exact congrFun ha ⟨j, hj⟩
  · intro v hv
    obtain ⟨a, ha, he, hr⟩ := (h v hv).exists
    obtain ⟨f, hf, hi⟩ := restore_representative hv ha he hr
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩, hi⟩

end Quantum3SAT
