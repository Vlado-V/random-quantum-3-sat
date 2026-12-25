/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeCases

/-!
# Recognizing incidence trees by edge counts

The bipartite incidence graph on clauses `A` and sites `T` is a tree exactly
when it has one fewer edge than vertices and every nonempty induced subgraph
has strictly fewer edges than vertices. Here the clauses also have at least
two incident sites, as required in the tree recursion. It suffices to test
each nonempty set of clauses on the union of its supports.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

/-- The incidence-tree count criterion with a lower bound on clause sizes. -/
structure IncidenceTree (e : I → Finset V) (A : Finset I) (T : Finset V) : Prop where
  covers : ∀ i ∈ A, e i ⊆ T
  size : ∀ i ∈ A, 2 ≤ (e i).card
  total : (∑ i ∈ A, (e i).card) + 1 = A.card + T.card
  acyclic : ∀ S ⊆ A, S.Nonempty → (∑ i ∈ S, (e i).card) < S.card + (S.biUnion e).card

omit [DecidableEq I] in
theorem IncidenceTree.induced (h : IncidenceTree e A T) {S : Finset I}
    (hs : S ⊆ A) (hne : S.Nonempty) (X : Finset V) :
    (∑ i ∈ S, (e i ∩ X).card) < S.card + X.card := by
  have hsub : S.biUnion e \ X ⊆ S.biUnion (fun i => e i \ X) := by
    intro v hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hv, hn⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hsplit : (∑ i ∈ S, (e i ∩ X).card) + (∑ i ∈ S, (e i \ X).card) =
      ∑ i ∈ S, (e i).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_inter_add_card_sdiff (e i) X
  have hX : (S.biUnion e ∩ X).card ≤ X.card := card_le_card inter_subset_right
  have htotal := card_inter_add_card_sdiff (S.biUnion e) X
  have := h.acyclic S hs hne
  omega

omit [DecidableEq I] in
/-- With at least one clause the total identity leaves no isolated sites. -/
theorem IncidenceTree.union_eq (h : IncidenceTree e A T) (hne : A.Nonempty) :
    A.biUnion e = T := by
  apply eq_of_subset_of_card_le (biUnion_subset_iff_forall_subset.mpr h.covers)
  have h₁ := h.total
  have h₂ := h.acyclic A (Subset.refl _) hne
  omega

namespace ForestMessage
variable {a : TreeMessage}

/-- The components of the rooted forest are counted by its roots. -/
theorem euler (h : ForestMessage e A T R a) :
    (∑ i ∈ A, (e i).card) + R.card = A.card + T.card := by
  induction h with
  | leaf => simp
  | join left right hd ht h₁ h₂ =>
    rw [sum_union hd, card_union_of_disjoint (ht.mono left.roots_subset right.roots_subset),
      card_union_of_disjoint hd, card_union_of_disjoint ht]
    omega
  | @attach A B T U Q r i a b parent children hd ht hi he h₁ h₂ =>
    have hn : r ∉ Q :=
      disjoint_left.mp (ht.mono parent.roots_subset children.roots_subset) (mem_singleton_self _)
    rw [sum_insert hi, he, card_insert_of_notMem hn, sum_union hd, card_insert_of_notMem hi,
      card_union_of_disjoint hd, card_union_of_disjoint ht]
    omega

theorem clause_size (h : ForestMessage e A T R a) : ∀ i ∈ A, 2 ≤ (e i).card := by
  induction h with
  | leaf => simp
  | join _ _ _ _ h₁ h₂ =>
    intro j hj
    exact (mem_union.mp hj).elim (h₁ j) (h₂ j)
  | @attach A B T U Q r i a b parent children _ ht _ he h₁ h₂ =>
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have hn : r ∉ Q :=
        disjoint_left.mp (ht.mono parent.roots_subset children.roots_subset) (mem_singleton_self _)
      rw [he, card_insert_of_notMem hn]
      have := children.roots_nonempty.card_pos
      omega
    · exact (mem_union.mp hj).elim (h₁ j) (h₂ j)

private def Strict (e : I → Finset V) (A : Finset I) (T : Finset V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∀ X : Finset V, (∑ i ∈ S, (e i ∩ X).card) < S.card + (T ∩ X).card

private theorem strict_join (hd : Disjoint A B) (ht : Disjoint T U)
    (h₁ : Strict e A T) (h₂ : Strict e B U) : Strict e (A ∪ B) (T ∪ U) := by
  intro S hs hne X
  have hdu : Disjoint (S ∩ A) (S ∩ B) :=
    hd.mono inter_subset_right inter_subset_right
  have hdv : Disjoint (T ∩ X) (U ∩ X) :=
    ht.mono inter_subset_left inter_subset_left
  have hsplit : S = (S ∩ A) ∪ (S ∩ B) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
  rw [hsplit, sum_union hdu, card_union_of_disjoint hdu, union_inter_distrib_right,
    card_union_of_disjoint hdv]
  rcases (S ∩ A).eq_empty_or_nonempty with hA | hA
  · have hB : (S ∩ B).Nonempty := by rwa [hsplit, hA, empty_union] at hne
    have h' := h₂ _ inter_subset_right hB X
    rw [hA, sum_empty]
    omega
  · have h' := h₁ _ inter_subset_right hA X
    rcases (S ∩ B).eq_empty_or_nonempty with hB | hB
    · rw [hB, sum_empty]
      omega
    · have h'' := h₂ _ inter_subset_right hB X
      omega

private theorem strict (h : ForestMessage e A T R a) : Strict e A T := by
  induction h with
  | leaf =>
    intro S hs hn
    exact (hn.ne_empty (subset_empty.mp hs)).elim
  | join _ _ hd ht h₁ h₂ => exact strict_join hd ht h₁ h₂
  | @attach A B T U Q r i a b parent children hd ht hi he h₁ h₂ =>
    intro S hs hn X
    by_cases hiS : i ∈ S
    · have hbound := (parent.bound.join children.bound hd ht) (S.erase i)
        (subset_insert_iff.mp hs) X
      rw [← insert_eq, ← he] at hbound
      rw [← insert_erase hiS, sum_insert (notMem_erase _ _),
        card_insert_of_notMem (notMem_erase _ _)]
      omega
    · exact strict_join hd ht h₁ h₂ S ((subset_insert_iff_of_notMem hiS).mp hs) hn X

/-- The inductive construction with one root satisfies the incidence-tree test. -/
theorem counts (h : ForestMessage e A T {r} a) : IncidenceTree e A T := by
  refine ⟨h.covers, h.clause_size, by simpa using h.euler, ?_⟩
  intro S hs hn
  have h' := h.strict S hs hn (S.biUnion e)
  have heq : (∑ i ∈ S, (e i ∩ S.biUnion e).card) = ∑ i ∈ S, (e i).card :=
    sum_congr rfl fun _ hi => by rw [inter_eq_left.mpr (subset_biUnion_of_mem e hi)]
  rw [heq] at h'
  exact lt_of_lt_of_le h' (Nat.add_le_add_left (card_le_card inter_subset_right) _)

end ForestMessage
end Quantum3SAT
