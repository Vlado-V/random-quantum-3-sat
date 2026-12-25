/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairPartStructure

/-!
# Distinct deficient parts do not intersect

No row crosses the boundary of a minimal deficient part. A second part
meeting both sides would split into two proper subsets with disjoint
row sets, contradicting its deficiency.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [DecidableEq V] [Fintype I]
  {e : I → Finset V} {S T U : Finset V}

/-- No row touching a tree part meets a site outside that part. -/
theorem TreePart.touching_disjoint (h : TreePart e S) (hpair : ∀ i, (e i).card ≤ 2)
    (hsub : T ⊆ S) (hd : Disjoint S U) :
    Disjoint (touching e T) (touching e U) := by
  refine disjoint_left.mpr fun i hi hu => ?_
  obtain ⟨x, hx, hxu⟩ := mem_touching_iff.mp hu
  exact disjoint_left.mp hd (h.ends_subset hpair (touching_mono e hsub hi) hx) hxu

theorem TreePart.disjoint (h : TreePart e S) (ht : TreePart e T)
    (hpair : ∀ i, (e i).card ≤ 2) (hne : S ≠ T) : Disjoint S T := by
  classical
  by_contra hn
  obtain ⟨x, hx, hxt⟩ := not_disjoint_iff.mp hn
  have hnot : ¬ S ⊆ T :=
    fun hsub => h.1.not_ge (ht.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
  have hleft : S ∩ T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he => hnot ?_⟩
    rw [← he]
    exact inter_subset_right
  obtain ⟨i, y, hy, z, hz, hyi, hzi⟩ :=
    h.crossing hleft ⟨x, mem_inter.mpr ⟨hx, hxt⟩⟩
  have hi : i ∈ touching e T := mem_touching_iff.mpr ⟨y, hyi, (mem_inter.mp hy).2⟩
  obtain ⟨hzS, hnz⟩ := mem_sdiff.mp hz
  exact hnz (mem_inter.mpr ⟨hzS, ht.ends_subset hpair hi hzi⟩)

variable [Fintype V]

theorem treeParts_pairwise (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2) :
    (↑(treeParts e) : Set (Finset V)).PairwiseDisjoint id := by
  intro S hS T hT hne
  exact (mem_treeParts.mp hS).disjoint (mem_treeParts.mp hT) hpair hne

theorem sum_card_treeParts_le (e : I → Finset V) (hpair : ∀ i, (e i).card ≤ 2) :
    ∑ S ∈ treeParts e, S.card ≤ Fintype.card V := by
  have h := card_le_univ ((treeParts e).biUnion id)
  rw [card_biUnion (treeParts_pairwise e hpair)] at h
  exact h

end Quantum3SAT
