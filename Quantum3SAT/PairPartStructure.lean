/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairPartBasic

/-!
# Tree parts as connected components

For rows with at most two ends, a minimal deficient site set is precisely
the vertex set of a tree component. Connectivity is expressed by cuts,
so the statement also applies to isolated vertices and repeated rows.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [DecidableEq V] [Fintype I]
  {e : I → Finset V} {S T : Finset V}

/-- Every nontrivial cut inside a minimal deficient part has a crossing row. -/
theorem TreePart.crossing (h : TreePart e S) (hT : T ⊂ S) (hn : T.Nonempty) :
    ∃ i : I, ∃ x ∈ T, ∃ y ∈ S \ T, x ∈ e i ∧ y ∈ e i := by
  classical
  by_contra hcut
  have hd : Disjoint (touching e T) (touching e (S \ T)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x, hx, hxT⟩ := mem_touching_iff.mp hi
    obtain ⟨y, hy, hyT⟩ := mem_touching_iff.mp hj
    exact hcut ⟨i, x, hxT, y, hyT, hx, hy⟩
  have hsub : touching e T ∪ touching e (S \ T) ⊆ touching e S :=
    union_subset (touching_mono e hT.1) (touching_mono e sdiff_subset)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd] at hle
  have hsmall := h.2 T hT
  have hrest := h.2 _ (sdiff_ssubset hT.1 hn)
  have hsum := card_sdiff_add_card_eq_card hT.1
  have hdef := h.1
  omega

/-- Counting all rows meeting a component includes loops and repeated edges.
Thus a connected component on `t` sites with `t - 1` rows is a tree. -/
theorem treePart_iff_component (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2)
    (S : Finset V) : TreePart e S ↔
    (touching e S).card + 1 = S.card ∧
    (∀ i ∈ touching e S, e i ⊆ S) ∧
    ∀ T ⊂ S, T.Nonempty → ∃ i : I, ∃ x ∈ T, ∃ y ∈ S \ T, x ∈ e i ∧ y ∈ e i := by
  classical
  constructor
  · exact fun h => ⟨h.card, fun _ => h.ends_subset hpair, fun _ => h.crossing⟩
  rintro ⟨hcard, _, hcross⟩
  refine ⟨by omega, fun T => ?_⟩
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hsub
    by_cases hn : T.Nonempty
    · obtain ⟨i, x, hx, y, hy, hxi, hyi⟩ := hcross T hsub hn
      have hyt := (mem_sdiff.mp hy).2
      have hxy : x ≠ y := fun he => hyt (he ▸ hx)
      have he : {x, y} = e i := by
        apply eq_of_subset_of_card_le (insert_subset hxi (singleton_subset_iff.mpr hyi))
        rw [card_pair hxy]
        exact hpair i
      have hmem : i ∈ touching e T := mem_touching_iff.mpr ⟨x, hxi, hx⟩
      have hnot : i ∉ touching e (T.erase x) := by
        intro hm
        obtain ⟨v, hv, hvt⟩ := mem_touching_iff.mp hm
        rw [← he, mem_insert, mem_singleton] at hv
        obtain ⟨hvx, hvT⟩ := mem_erase.mp hvt
        exact hyt ((hv.resolve_left hvx) ▸ hvT)
      have hlt : touching e (T.erase x) ⊂ touching e T :=
        (ssubset_iff_of_subset (touching_mono e (erase_subset _ _))).mpr ⟨i, hmem, hnot⟩
      have hsmall := ih _ (erase_ssubset hx) ((erase_ssubset hx).trans hsub)
      have hle := card_lt_card hlt
      have hsum := card_erase_add_one hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _

end Quantum3SAT
