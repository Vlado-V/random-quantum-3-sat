/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs

/-!
# Minimal deficient sets of sites

Each site set in the tree-component count has exactly one fewer incident
row than sites. Erasing any single site leaves all its incident rows.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [DecidableEq V]
  {e : I → Finset V} {S T : Finset V}

theorem card_pairEnds_le (w : I → Fin 2 → V) (i : I) : (pairEnds w i).card ≤ 2 := by
  unfold pairEnds
  exact card_image_le.trans (by simp)

variable [Fintype I]

theorem mem_touching_iff {i : I} : i ∈ touching e S ↔ ∃ v ∈ e i, v ∈ S := by
  simp only [touching, mem_filter, mem_univ, true_and, not_disjoint_iff]

theorem touching_mono (e : I → Finset V) (h : S ⊆ T) : touching e S ⊆ touching e T := by
  intro i hi
  obtain ⟨x, hx, hS⟩ := mem_touching_iff.mp hi
  exact mem_touching_iff.mpr ⟨x, hx, h hS⟩

theorem TreePart.nonempty (h : TreePart e S) : S.Nonempty :=
  card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.1)

/-- Minimality forces deficiency one. -/
theorem TreePart.card (h : TreePart e S) : (touching e S).card + 1 = S.card := by
  obtain ⟨v, hv⟩ := h.nonempty
  have hle := (h.2 _ (erase_ssubset hv)).trans
    (card_le_card (touching_mono e (erase_subset v S)))
  have := h.1
  have := card_erase_add_one hv
  omega

theorem TreePart.touching_erase (h : TreePart e S) {v : V} (hv : v ∈ S) :
    touching e (S.erase v) = touching e S := by
  apply eq_of_subset_of_card_le (touching_mono e (erase_subset _ _))
  have hmin := h.2 _ (erase_ssubset hv)
  have hcard := h.card
  have hdiff := card_erase_add_one hv
  omega

/-- In a graph with pairs and loops, a row meeting the part consists of two
different sites inside it. In particular, no edge crosses its boundary. -/
theorem TreePart.ends_subset (h : TreePart e S) (hpair : ∀ i, (e i).card ≤ 2)
    {i : I} (hi : i ∈ touching e S) : e i ⊆ S := by
  obtain ⟨x, hx, hxs⟩ := mem_touching_iff.mp hi
  rw [← h.touching_erase hxs] at hi
  obtain ⟨y, hy, hys⟩ := mem_touching_iff.mp hi
  obtain ⟨hyx, hyS⟩ := mem_erase.mp hys
  have he : {x, y} = e i := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (singleton_subset_iff.mpr hy)
    · rw [card_pair hyx.symm]
      exact hpair i
  rw [← he]
  exact insert_subset hxs (singleton_subset_iff.mpr hyS)

variable [Fintype V]

@[simp] theorem mem_treeParts : S ∈ treeParts e ↔ TreePart e S := by
  simp only [treeParts, mem_filter, mem_univ, true_and]

end Quantum3SAT
