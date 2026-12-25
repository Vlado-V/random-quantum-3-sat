/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeCounts

/-!
# Constructing the recursion from an incidence tree

Fix the desired root. Mark this site and all sites of degree at least two.
Counting incidences gives a clause meeting at most one marked site. By the
tree identity it meets exactly one site retained by the other clauses or
the root. Removing this clause and its private sites leaves a smaller tree.
We can attach it again at the retained site, regardless of the chosen root.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

namespace ForestMessage
variable {a : TreeMessage}

/-- Attach a clause with fresh sites at any existing site without changing
the designated roots. -/
theorem extend (h : ForestMessage e A T R a) (hi : i ∉ A) (hr : r ∈ T)
    (he : e i = insert r Q) (hne : Q.Nonempty) (hd : Disjoint T Q) :
    ∃ b, ForestMessage e (insert i A) (T ∪ Q) R b := by
  induction h with
  | leaf s =>
    obtain rfl : r = s := mem_singleton.mp hr
    obtain ⟨b, hb⟩ := isolated e Q hne
    exact ⟨_, by simpa using (leaf r).attach hb (by simp) hd (by simp) he⟩
  | @join A B T U R P a b left right hab htu ih₁ ih₂ =>
    obtain ⟨hdT, hdU⟩ := disjoint_union_left.mp hd
    have hiA : i ∉ A := fun h => hi (mem_union_left _ h)
    have hiB : i ∉ B := fun h => hi (mem_union_right _ h)
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨c, hc⟩ := ih₁ hiA hr hdT
      have h' := hc.join right (disjoint_insert_left.mpr ⟨hiB, hab⟩)
        (disjoint_union_left.mpr ⟨htu, hdU.symm⟩)
      rw [insert_union, union_right_comm T Q U] at h'
      exact ⟨_, h'⟩
    · obtain ⟨c, hc⟩ := ih₂ hiB hr hdU
      have h' := left.join hc (disjoint_insert_right.mpr ⟨hiA, hab⟩)
        (disjoint_union_right.mpr ⟨htu, hdT⟩)
      rw [union_insert, ← union_assoc T U Q] at h'
      exact ⟨_, h'⟩
  | @attach A B T U P s j a b parent children hab htu hj he' ih₁ ih₂ =>
    obtain ⟨hdT, hdU⟩ := disjoint_union_left.mp hd
    have hij : i ≠ j := fun h => hi (mem_insert.mpr (Or.inl h))
    have hiAB : i ∉ A ∪ B := fun h => hi (mem_insert_of_mem h)
    have hiA : i ∉ A := fun h => hiAB (mem_union_left _ h)
    have hiB : i ∉ B := fun h => hiAB (mem_union_right _ h)
    have hj' : j ∉ insert i (A ∪ B) := by simp [hj, hij.symm]
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨c, hc⟩ := ih₁ hiA hr hdT
      have h' := hc.attach children (disjoint_insert_left.mpr ⟨hiB, hab⟩)
        (disjoint_union_left.mpr ⟨htu, hdU.symm⟩) (by rwa [insert_union]) he'
      rw [insert_union, insert_comm j i, union_right_comm T Q U] at h'
      exact ⟨_, h'⟩
    · obtain ⟨c, hc⟩ := ih₂ hiB hr hdU
      have h' := parent.attach hc (disjoint_insert_right.mpr ⟨hiA, hab⟩)
        (disjoint_union_right.mpr ⟨htu, hdT⟩) (by rwa [union_insert]) he'
      rw [union_insert, insert_comm j i, ← union_assoc T U Q] at h'
      exact ⟨_, h'⟩

end ForestMessage

namespace IncidenceTree

omit [DecidableEq I] in
private theorem few_shared (h : IncidenceTree e A T) (hne : A.Nonempty) :
    (T.filter fun v => 2 ≤ deg e A v).card < A.card := by
  have hsum : T.card + (T.filter fun v => 2 ≤ deg e A v).card ≤
      ∑ v ∈ T, deg e A v := by
    have heq : T.card = ∑ _v ∈ T, 1 := by simp
    rw [heq, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have hpos : 0 < deg e A v := by
      rw [← h.union_eq hne] at hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hvi⟩⟩
    split <;> omega
  rw [sum_deg_eq_incidence] at hsum
  have heq : (∑ i ∈ A, (e i ∩ T).card) = ∑ i ∈ A, (e i).card :=
    sum_congr rfl fun i hi => by rw [inter_eq_left.mpr (h.covers i hi)]
  rw [heq] at hsum
  have := h.total
  omega

private theorem exists_leaf (h : IncidenceTree e A T) (hne : A.Nonempty) (r : V) :
    ∃ i ∈ A, (e i ∩ insert r ((A.erase i).biUnion e)).card ≤ 1 := by
  let M := insert r (T.filter fun v => 2 ≤ deg e A v)
  have hM : M.card ≤ A.card := (card_insert_le _ _).trans (h.few_shared hne)
  have hsum : (∑ i ∈ A, (e i ∩ M).card) < ∑ _i ∈ A, 2 := by
    have h' := h.induced (Subset.refl _) hne M
    rw [sum_const, smul_eq_mul]
    omega
  obtain ⟨i, hi, hlow⟩ := exists_lt_of_sum_lt hsum
  refine ⟨i, hi, le_trans (card_le_card ?_) (show (e i ∩ M).card ≤ 1 from Nat.le_of_lt_succ hlow)⟩
  intro v hv
  obtain ⟨hvi, hv⟩ := mem_inter.mp hv
  refine mem_inter.mpr ⟨hvi, ?_⟩
  rcases mem_insert.mp hv with hvr | hv
  · exact mem_insert.mpr (Or.inl hvr)
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  have hdeg : 1 < deg e A v := one_lt_card.mpr
    ⟨j, mem_filter.mpr ⟨hj, hvj⟩, i, mem_filter.mpr ⟨hi, hvi⟩, hne⟩
  exact mem_insert_of_mem (mem_filter.mpr ⟨h.covers i hi hvi, hdeg⟩)

private theorem prune (h : IncidenceTree e A T) (hr : r ∈ T) (hne : A.Nonempty) :
    ∃ (i : I) (U Q : Finset V) (s : V), i ∈ A ∧ r ∈ U ∧ s ∈ U ∧
      IncidenceTree e (A.erase i) U ∧ e i = insert s Q ∧ Q.Nonempty ∧
      Disjoint U Q ∧ U ∪ Q = T := by
  obtain ⟨i, hi, hlow⟩ := h.exists_leaf hne r
  let B := A.erase i
  let U := insert r (B.biUnion e)
  have hrU : r ∈ U := mem_insert_self _ _
  have hb : B ⊆ A := erase_subset _ _
  have hT : U ∪ e i = T := by
    unfold U B
    rw [insert_union, union_comm ((A.erase i).biUnion e), ← biUnion_insert,
      insert_erase hi, h.union_eq hne, insert_eq_of_mem hr]
  have hbound : (∑ j ∈ B, (e j).card) + 1 ≤ B.card + U.card := by
    rcases B.eq_empty_or_nonempty with hB | hB
    · rw [hB, sum_empty, card_empty, zero_add, zero_add]
      exact card_pos.mpr ⟨r, hrU⟩
    · exact le_trans (h.acyclic B hb hB)
        (Nat.add_le_add_left (card_le_card (subset_insert r (B.biUnion e))) _)
  have hsum : (e i).card + (∑ j ∈ B, (e j).card) = ∑ j ∈ A, (e j).card := by
    exact add_sum_erase A (fun j => (e j).card) hi
  have hbcard : B.card + 1 = A.card := card_erase_add_one hi
  have hinc : (e i ∩ U).card ≤ 1 := hlow
  have hcard := card_union_add_card_inter (e i) U
  rw [union_comm (e i) U, hT] at hcard
  have htotal := h.total
  have hsingle : (e i ∩ U).card = 1 := by omega
  have ht : IncidenceTree e B U := by
    refine ⟨?_, fun j hj => h.size j (hb hj), by omega, ?_⟩
    · exact fun _ hj => (subset_biUnion_of_mem e hj).trans (subset_insert _ _)
    · exact fun S hs => h.acyclic S (hs.trans hb)
  obtain ⟨s, hs⟩ := card_eq_one.mp hsingle
  have hsm : s ∈ e i ∩ U := hs.symm ▸ mem_singleton_self s
  obtain ⟨hsi, hsU⟩ := mem_inter.mp hsm
  refine ⟨i, U, (e i).erase s, s, hi, hrU, hsU, ht, (insert_erase hsi).symm,
    ?_, ?_, (union_erase_of_mem hsU (e i)).trans hT⟩
  · rw [← card_pos, card_erase_of_mem hsi]
    have := h.size i hi
    omega
  · apply disjoint_left.mpr
    intro v hv hv'
    have hmem : v ∈ e i ∩ U := mem_inter.mpr ⟨(mem_erase.mp hv').2, hv⟩
    rw [hs, mem_singleton] at hmem
    exact (mem_erase.mp hv').1 hmem

/-- The incidence-tree criterion gives a construction at *any* chosen root. -/
theorem construct (h : IncidenceTree e A T) (hr : r ∈ T) :
    ∃ a, ForestMessage e A T {r} a := by
  induction A using Finset.strongInductionOn generalizing T with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hsize : T.card = 1 := by simpa using h.total.symm
      have hT : {r} = T :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by simp [hsize])
      rw [← hT]
      exact ⟨_, ForestMessage.leaf _⟩
    · obtain ⟨i, U, Q, s, hi, hrU, hsU, ht, he, hQ, hd, hu⟩ := h.prune hr hne
      obtain ⟨a, ha⟩ := ih _ (erase_ssubset hi) ht hrU
      obtain ⟨b, hb⟩ := ha.extend (notMem_erase _ _) hsU he hQ hd
      rw [insert_erase hi, hu] at hb
      exact ⟨_, hb⟩

theorem iff_rooted (hr : r ∈ T) :
    IncidenceTree e A T ↔ ∃ a, ForestMessage e A T {r} a :=
  ⟨fun h => h.construct hr, fun ⟨_, h⟩ => h.counts⟩

end IncidenceTree
end Quantum3SAT
