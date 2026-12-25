/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelDefs

/-!
# Spanning trees in indexed multigraphs

Start at a root and add an edge across the cut of vertices already reached.
Each step adds a single new vertex, which is the forced representative of
the new edge in any system of distinct representatives avoiding the root.
The construction also records that the chosen edges connect all vertices.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
namespace PairConnected

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {r : V} {S : Finset V} {A : Finset I} {f : I → V}

/-- A partial rooted tree reaching exactly the vertices of `S`. Only the
values of `f` on the selected indices `A` are relevant. -/
private structure Rooted (e : I → Finset V) (r : V) (S : Finset V)
    (A : Finset I) (f : I → V) : Prop where
  root : r ∈ S
  count : A.card + 1 = S.card
  inside : ∀ i ∈ A, e i ⊆ S
  picks : ∀ i ∈ A, f i ∈ e i ∧ f i ≠ r
  covers : ∀ x ∈ S, x ≠ r → ∃ i ∈ A, f i = x
  forces : ∀ g : I → V, Function.Injective g → (∀ i, g i ∈ e i) →
    (∀ i, g i ≠ r) → ∀ i ∈ A, g i = f i
  spans : ∀ T : Finset V, r ∈ T →
    (∀ i ∈ A, ∀ x ∈ e i, x ∈ T → e i ⊆ T) → S ⊆ T

omit [Fintype I] [Fintype V] [DecidableEq V] in
private theorem rooted_singleton (e : I → Finset V) (r : V) :
    Rooted e r {r} ∅ (fun _ => r) := by
  refine ⟨mem_singleton_self _, by simp, by simp, by simp, ?_, by simp, ?_⟩
  · intro x hx hne
    exact (hne (mem_singleton.mp hx)).elim
  · intro T hr _
    exact singleton_subset_iff.mpr hr

omit [Fintype I] [Fintype V] in
private theorem Rooted.extend [DecidableEq I] (h : Rooted e r S A f)
    {i : I} {x y : V} (hp : (e i).card = 2) (hx : x ∈ S) (hy : y ∉ S)
    (hxi : x ∈ e i) (hyi : y ∈ e i) :
    Rooted e r (insert y S) (insert i A) (Function.update f i y) := by
  have hi : i ∉ A := fun ha => hy (h.inside i ha hyi)
  have hxy : x ≠ y := fun he => hy (he ▸ hx)
  have hyr : y ≠ r := fun he => hy (he.symm ▸ h.root)
  have he : e i = {x, y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hxi
      · exact hyi
    · rw [card_pair hxy, hp]
  have hu (j : I) (hj : j ∈ A) : Function.update f i y j = f j :=
    Function.update_of_ne (show j ≠ i from fun hji => hi (hji ▸ hj)) y f
  refine ⟨mem_insert_of_mem h.root, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hi, card_insert_of_notMem hy, h.count]
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [he]
      exact insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
    · exact (h.inside j hj).trans (subset_insert _ _)
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact ⟨hyi, hyr⟩
    · rw [hu j hj]
      exact h.picks j hj
  · intro v hv hvr
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨i, mem_insert_self _ _, Function.update_self _ _ _⟩
    · obtain ⟨j, hj, hjv⟩ := h.covers v hv hvr
      exact ⟨j, mem_insert_of_mem hj, (hu j hj).trans hjv⟩
  · intro g hg hge hgr j hj
    have hf := h.forces g hg hge hgr
    rcases mem_insert.mp hj with hji | hj
    · subst j
      rw [Function.update_self]
      have hgx : g i ≠ x := by
        intro hix
        obtain ⟨k, hk, hkx⟩ := h.covers x hx (hix ▸ hgr i)
        have hik := hg (hix.trans ((hf k hk).trans hkx).symm)
        exact hi (hik.symm ▸ hk)
      have hm := hge i
      rw [he, mem_insert, mem_singleton] at hm
      exact hm.resolve_left hgx
    · exact (hf j hj).trans (hu j hj).symm
  · intro T hr hc
    have hS := h.spans T hr fun j hj => hc j (mem_insert_of_mem hj)
    exact insert_subset (hc i (mem_insert_self _ _) x hxi (hS hx) hyi) hS

/-- A maximal partial tree reaches all vertices by connectedness. -/
private theorem rooted_univ (hc : PairConnected e) (hp : PairFamily e) (r : V) :
    ∃ A f, Rooted e r univ A f := by
  classical
  let P : Finset V → Prop := fun S => ∃ A f, Rooted e r S A f
  have hne : (univ.filter P).Nonempty :=
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, ∅, fun _ => r, rooted_singleton e r⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ card hne
  obtain ⟨A, f, h⟩ := (mem_filter.mp hS).2
  by_cases hs : S = univ
  · exact ⟨A, f, hs ▸ h⟩
  obtain ⟨i, x, y, hx, hy, hxi, hyi⟩ := hc.2 S ⟨r, h.root⟩ hs
  have hnew := h.extend (hp.1 i) hx hy hxi hyi
  have hle := hmax (insert y S) (mem_filter.mpr ⟨mem_univ _, _, _, hnew⟩)
  rw [card_insert_of_notMem hy] at hle
  omega

/-- A connected multigraph on `n` vertices has at least `n - 1` edges. -/
theorem card_le (hc : PairConnected e) (hp : PairFamily e) :
    Fintype.card V ≤ Fintype.card I + 1 := by
  obtain ⟨r⟩ := hc.1
  obtain ⟨A, f, h⟩ := rooted_univ hc hp r
  rw [← card_univ, ← h.count]
  exact Nat.add_le_add_right (card_le_univ A) 1

/-- In the unicyclic case, deleting an edge outside the spanning tree
preserves connectivity, including when the cycle consists of parallel edges. -/
theorem exists_delete (hc : PairConnected e) (hp : PairFamily e)
    (he : Fintype.card I = Fintype.card V) :
    ∃ i : I, PairConnected (fun j : {j : I // j ≠ i} => e j.val) := by
  obtain ⟨r⟩ := hc.1
  obtain ⟨A, f, h⟩ := rooted_univ hc hp r
  have hlt : A.card < (univ : Finset I).card := by
    rw [card_univ, he, ← card_univ, ← h.count]
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, hc.1, ?_⟩
  intro S hS hne
  by_contra hn
  have hji (j : I) (hj : j ∈ A) : j ≠ i := fun heq => hi (heq ▸ hj)
  by_cases hr : r ∈ S
  · have hall : univ ⊆ S := by
      apply h.spans S hr
      intro j hj x hx hxS y hy
      by_contra hyS
      exact hn ⟨⟨j, hji j hj⟩, x, y, hxS, hyS, hx, hy⟩
    exact hne (eq_univ_of_forall fun v => hall (mem_univ v))
  · have hall : univ ⊆ Sᶜ := by
      apply h.spans Sᶜ (mem_compl.mpr hr)
      intro j hj x hx hxS y hy
      apply mem_compl.mpr
      intro hyS
      exact hn ⟨⟨j, hji j hj⟩, y, x, hyS, mem_compl.mp hxS, hy, hx⟩
    obtain ⟨v, hv⟩ := hS
    exact mem_compl.mp (hall (mem_univ v)) hv

/-- Directing each tree edge away from a specified root gives the unique
system of distinct representatives that avoids the root. -/
theorem existsUnique_root (hc : PairConnected e) (hp : PairFamily e)
    (he : Fintype.card I + 1 = Fintype.card V) (v : V) :
    ∃! f : I → V, Function.Injective f ∧ (∀ i, f i ∈ e i) ∧ (∀ i, f i ≠ v) := by
  obtain ⟨A, f, h⟩ := rooted_univ hc hp v
  have hcard := h.count
  rw [card_univ, ← he] at hcard
  have hA : A = univ := eq_univ_of_card A (Nat.add_right_cancel hcard)
  subst A
  refine ⟨f, ⟨?_, fun i => (h.picks i (mem_univ _)).1,
    fun i => (h.picks i (mem_univ _)).2⟩, ?_⟩
  · have hsub : (univ : Finset V).erase v ⊆ univ.image f := by
      intro x hx
      obtain ⟨hxv, hx⟩ := mem_erase.mp hx
      exact mem_image.mpr (h.covers x hx hxv)
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ, ← he, Nat.add_sub_cancel] at hle
    have hinj := card_image_iff.mp
      (card_image_le.antisymm (show (univ : Finset I).card ≤ (univ.image f).card by rwa [card_univ]))
    exact fun i j hij => hinj (mem_univ i) (mem_univ j) hij
  · rintro g ⟨hg, hge, hgr⟩
    exact funext fun i => h.forces g hg hge hgr i (mem_univ _)

end PairConnected
end Quantum3SAT
