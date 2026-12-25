/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting incidences in pseudoforests

A finite graph is a pseudoforest precisely when any induced subgraph has at
most as many edges as vertices. For a bipartite incidence graph the two
pieces of the vertex set are a family of clauses `S` and a set of sites `X`.
Testing this inequality on the heavy sites gives the required sparsity bound.

A rooted forest has a stronger inequality, retaining a credit for each
root in `X`. We verify its behavior under joining disjoint forests and
attaching a parent clause.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

/-- The induced edge count test for the incidence pseudoforest condition. -/
def IncidencePseudoforest (e : I → Finset V) : Prop :=
  ∀ S : Finset I, ∀ X : Finset V, (∑ i ∈ S, (e i ∩ X).card) ≤ S.card + X.card

omit [Fintype I] [DecidableEq I] [Fintype V] in
/-- It suffices to check the count on all sites actually incident to the
chosen clauses. Each omitted incident site removes at least one edge. -/
theorem incidencePseudoforest_iff (e : I → Finset V) :
    IncidencePseudoforest e ↔
      ∀ S : Finset I, (∑ i ∈ S, (e i).card) ≤ S.card + (S.biUnion e).card := by
  constructor
  · intro h S
    refine le_of_eq_of_le ?_ (h S (S.biUnion e))
    exact sum_congr rfl fun i hi => by rw [inter_eq_left.mpr (subset_biUnion_of_mem e hi)]
  · intro h S X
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
    have := h S
    omega

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem sum_deg_eq_incidence (e : I → Finset V) (S : Finset I) (X : Finset V) :
    ∑ v ∈ X, deg e S v = ∑ i ∈ S, (e i ∩ X).card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

omit [Fintype I] [DecidableEq I] in
/-- At least three edges end at every heavy site. The pseudoforest bound
pays for at most one of them at each such site. -/
theorem IncidencePseudoforest.sparse (h : IncidencePseudoforest e) : Sparse e := by
  intro S hS
  by_cases h₂ : S.card = 2
  · have hempty : heavy e S = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro v _
      have hle : deg e S v ≤ S.card := card_filter_le _ _
      omega
    rw [hempty, card_empty]
    exact hS
  · have hbound : (heavy e S).card * 3 ≤ S.card + (heavy e S).card := by
      calc
        _ = ∑ _v ∈ heavy e S, 3 := by simp
        _ ≤ ∑ v ∈ heavy e S, deg e S v :=
          sum_le_sum fun _ hv => (mem_filter.mp hv).2
        _ ≤ _ := by rw [sum_deg_eq_incidence]; exact h S _
    omega

/-- A rooted forest on clauses `A`, sites `T` and roots `R` has the induced
edge bound even if vertices in `R` cannot be charged for an edge. -/
def RootBound (e : I → Finset V) (A : Finset I) (T R : Finset V) : Prop :=
  ∀ S ⊆ A, ∀ X : Finset V, (∑ i ∈ S, (e i ∩ X).card) + (R ∩ X).card ≤
    S.card + (T ∩ X).card

namespace RootBound
variable {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem empty (e : I → Finset V) : RootBound e ∅ ∅ ∅ := by
  intro S h _
  rw [subset_empty.mp h]
  simp

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem leaf (e : I → Finset V) (r : V) : RootBound e ∅ {r} {r} := by
  intro S h _
  rw [subset_empty.mp h]
  simp

omit [Fintype I] [Fintype V] in
theorem join (h₁ : RootBound e A T R) (h₂ : RootBound e B U Q)
    (hd : Disjoint A B) (ht : Disjoint T U) : RootBound e (A ∪ B) (T ∪ U) (R ∪ Q) := by
  intro S hs X
  have hA := h₁ (S ∩ A) inter_subset_right X
  have hB := h₂ (S ∩ B) inter_subset_right X
  have hdu : Disjoint (S ∩ A) (S ∩ B) :=
    hd.mono inter_subset_right inter_subset_right
  have hdv : Disjoint (T ∩ X) (U ∩ X) :=
    ht.mono inter_subset_left inter_subset_left
  have hsplit : S = (S ∩ A) ∪ (S ∩ B) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
  rw [hsplit, sum_union hdu, card_union_of_disjoint hdu, union_inter_distrib_right,
    union_inter_distrib_right, card_union_of_disjoint hdv]
  have hR := card_union_le (R ∩ X) (Q ∩ X)
  omega

omit [Fintype I] [Fintype V] in
/-- A new clause connects the retained root to all child roots. -/
theorem attach (h : RootBound e A T ({r} ∪ R)) (he : e i = insert r R) :
    RootBound e (insert i A) T {r} := by
  intro S hs X
  by_cases hi : i ∈ S
  · have h' := h _ (subset_insert_iff.mp hs) X
    have he' : e i = {r} ∪ R := by simpa using he
    have hsingle : (({r} : Finset V) ∩ X).card ≤ 1 :=
      (card_le_card inter_subset_left).trans_eq (card_singleton _)
    rw [← insert_erase hi, sum_insert (notMem_erase _ _),
      card_insert_of_notMem (notMem_erase _ _), he']
    omega
  · have h' := h S ((subset_insert_iff_of_notMem hi).mp hs) X
    have hsub : ({r} : Finset V) ∩ X ⊆ ({r} ∪ R) ∩ X :=
      inter_subset_inter (subset_union_left) (Subset.refl _)
    exact (Nat.add_le_add_left (card_le_card hsub) _).trans h'

omit [Fintype V] [DecidableEq I] in
theorem pseudoforest (h : RootBound e univ T R) : IncidencePseudoforest e := by
  intro S X
  have h' := h S (subset_univ _) X
  have hle : (T ∩ X).card ≤ X.card := card_le_card inter_subset_right
  omega

end RootBound
end Quantum3SAT
