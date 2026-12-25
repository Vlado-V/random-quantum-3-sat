/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairPartDisjoint
public import Mathlib.Combinatorics.Hall.Finite

/-!
# The tree-component count as a maximum deficiency

Every deficient set contains a minimal one. Removing it separates off
exactly one unit of deficiency. Conversely the union of all minimal parts
attains their count. Taking complements translates this statement into
the row-side criterion for distinct representatives.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [DecidableEq V] [Fintype I] [Fintype V]
  {e : I → Finset V} {S : Finset V}

omit [Fintype V] in
private theorem contains_treePart (hd : (touching e S).card < S.card) :
    ∃ T ⊆ S, TreePart e T := by
  let A := S.powerset.filter fun T => (touching e T).card < T.card
  have ha : A.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hd⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image A card ha
  obtain ⟨hT, ht⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hT
  refine ⟨T, hsub, ht, fun U hu => ?_⟩
  by_contra! h
  have hm : U ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hsub), h⟩
  exact (card_lt_card hu).not_ge (hmin U hm)

/-- Bound the deficiency of a site set by the number of parts it contains. -/
private theorem card_le_touching_add_inside (e : I → Finset V)
    (hpair : ∀ i, (e i).card ≤ 2) (S : Finset V) :
    S.card ≤ (touching e S).card + ((treeParts e).filter fun T => T ⊆ S).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hle : S.card ≤ (touching e S).card
    · exact hle.trans (Nat.le_add_right _ _)
    obtain ⟨T, hsub, ht⟩ := contains_treePart (lt_of_not_ge hle)
    have hlt : S \ T ⊂ S := sdiff_ssubset hsub ht.nonempty
    have hsmall := ih _ hlt
    have hparts : ((treeParts e).filter fun U => U ⊆ S \ T) ⊂
        ((treeParts e).filter fun U => U ⊆ S) := by
      apply (ssubset_iff_of_subset ?_).mpr
      · refine ⟨T, mem_filter.mpr ⟨mem_treeParts.mpr ht, hsub⟩, fun hm => ?_⟩
        obtain ⟨v, hv⟩ := ht.nonempty
        exact notMem_sdiff_of_mem_right hv ((mem_filter.mp hm).2 hv)
      · intro U hU
        obtain ⟨hU, hu⟩ := mem_filter.mp hU
        exact mem_filter.mpr ⟨hU, hu.trans sdiff_subset⟩
    have hd : Disjoint (touching e T) (touching e (S \ T)) :=
      ht.touching_disjoint hpair (Subset.refl _) disjoint_sdiff
    have hrows := card_le_card
      (union_subset (touching_mono e hsub) (touching_mono e (show S \ T ⊆ S from sdiff_subset)))
    rw [card_union_of_disjoint hd] at hrows
    have hsize := card_sdiff_add_card_eq_card hsub
    have hcount := card_lt_card hparts
    have hcard := ht.card
    omega

theorem card_le_touching_add_treeParts (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2)
    (S : Finset V) : S.card ≤ (touching e S).card + (treeParts e).card :=
  (card_le_touching_add_inside e hpair S).trans (Nat.add_le_add_left (card_filter_le _ _) _)

/-- The union of the tree parts attains the maximum deficiency. -/
theorem exists_treeParts_max (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2) :
    ∃ S : Finset V, S.card = (touching e S).card + (treeParts e).card := by
  classical
  let S := (treeParts e).biUnion id
  refine ⟨S, le_antisymm (card_le_touching_add_treeParts e hpair S) ?_⟩
  have hsub : touching e S ⊆ (treeParts e).biUnion (touching e) := by
    intro i hi
    obtain ⟨v, hv, hvs⟩ := mem_touching_iff.mp hi
    obtain ⟨T, ht, hvt⟩ := mem_biUnion.mp hvs
    exact mem_biUnion.mpr ⟨T, ht, mem_touching_iff.mpr ⟨v, hv, hvt⟩⟩
  calc
    _ ≤ (∑ T ∈ treeParts e, (touching e T).card) + (treeParts e).card :=
      Nat.add_le_add_right ((card_le_card hsub).trans card_biUnion_le) _
    _ = ∑ T ∈ treeParts e, ((touching e T).card + 1) := by simp [sum_add_distrib]
    _ = ∑ T ∈ treeParts e, T.card :=
      sum_congr rfl fun T hT => (mem_treeParts.mp hT).card
    _ = S.card := (card_biUnion (treeParts_pairwise e hpair)).symm

theorem card_le_card_add_treeParts (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2) :
    Fintype.card V ≤ Fintype.card I + (treeParts e).card := by
  have h := card_le_touching_add_treeParts e hpair univ
  rw [card_univ] at h
  exact h.trans (Nat.add_le_add_right (card_le_univ _) _)

/-- A choice of distinct representatives sends rows outside the touching
set into the complement of the maximizing site set. -/
theorem SDR.card_add_treeParts (h : SDR e) (hpair : ∀ i, (e i).card ≤ 2) :
    Fintype.card I + (treeParts e).card = Fintype.card V := by
  classical
  obtain ⟨a, hinj, ha⟩ := h
  obtain ⟨S, hs⟩ := exists_treeParts_max e hpair
  have hsub : (touching e S)ᶜ.image a ⊆ Sᶜ := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_compl.mpr fun hm => mem_compl.mp hi (mem_touching_iff.mpr ⟨_, ha i, hm⟩)
  have hle := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hle
  have h1 := card_compl_add_card (touching e S)
  have h2 := card_compl_add_card S
  have h3 := card_le_card_add_treeParts e hpair
  omega

/-- Hall's condition on rows is equivalent to the tree count attaining
its minimum possible value. -/
theorem sdr_iff_card_add_treeParts (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2) :
    SDR e ↔ Fintype.card I + (treeParts e).card = Fintype.card V := by
  classical
  refine ⟨fun h => h.card_add_treeParts hpair, fun h => ?_⟩
  apply (all_card_le_biUnion_card_iff_existsInjective' e).mp
  intro A
  have hsub : touching e (A.biUnion e)ᶜ ⊆ Aᶜ := by
    intro i hi
    obtain ⟨v, hv, hvS⟩ := mem_touching_iff.mp hi
    exact mem_compl.mpr fun hm => mem_compl.mp hvS (mem_biUnion.mpr ⟨i, hm, hv⟩)
  have hle := card_le_card hsub
  have h1 := card_compl_add_card A
  have h2 := card_compl_add_card (A.biUnion e)
  have h3 := card_le_touching_add_treeParts e hpair (A.biUnion e)ᶜ
  omega

end Quantum3SAT
