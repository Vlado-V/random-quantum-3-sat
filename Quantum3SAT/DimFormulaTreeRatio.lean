/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Simultaneous form of the tree recursion

At a root, attaching a new child clause multiplies the difference `D - C`
and adds the ratio `C / (D - C)`. This gives the product and sum formulas
for all children, with strictly positive denominators.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

namespace TreeMessage
variable {a b : TreeMessage}

def gap (a : TreeMessage) : ℚ := a.D - (a.C : ℚ)

def ratio (a : TreeMessage) : ℚ := (a.C : ℚ) / a.gap

theorem Positive.gap_pos (ha : a.Positive) : 0 < a.gap := by
  unfold gap
  exact sub_pos.mpr (by exact_mod_cast ha.2)

theorem gap_attach (a b : TreeMessage) : (a.attach b).gap = a.gap * b.gap := by
  simp only [gap, TreeMessage.attach, Int.cast_add, Int.cast_mul, Int.cast_sub]
  ring

theorem Positive.ratio_attach (ha : a.Positive) (hb : b.Positive) :
    (a.attach b).ratio = a.ratio + b.ratio := by
  have h₁ := ha.gap_pos.ne'
  have h₂ := hb.gap_pos.ne'
  rw [ratio, ratio, ratio, gap_attach]
  field_simp
  simp only [gap, TreeMessage.attach, Int.cast_add, Int.cast_mul, Int.cast_sub]
  ring

theorem Positive.recover (ha : a.Positive) :
    (a.D : ℚ) = a.gap * (1 + a.ratio) ∧ (a.C : ℚ) = a.gap * a.ratio := by
  have h : (a.C : ℚ) = a.gap * a.ratio := by
    rw [ratio, mul_div_cancel₀ _ ha.gap_pos.ne']
  refine ⟨?_, h⟩
  rw [mul_add, mul_one, ← h, gap]
  ring

end TreeMessage

/-- The full forest growing from `R` inside `A` and `T`. Every remaining
clause touching a chosen site is included. This closure makes the branch
unique, even though the order of its construction need not be unique. -/
def HasSubforest (e : I → Finset V) (A : Finset I) (T R : Finset V) (a : TreeMessage) : Prop :=
  ∃ B ⊆ A, ∃ U ⊆ T, ForestMessage e B U R a ∧
    ∀ i ∈ A, i ∉ B → Disjoint (e i) U

variable {a : TreeMessage}

theorem HasSubforest.mono (h : HasSubforest e A T R a) (ha : A ⊆ B) (ht : T ⊆ U)
    (hn : ∀ i ∈ B, i ∉ A → Disjoint (e i) T) :
    HasSubforest e B U R a := by
  obtain ⟨B', hB', U', hU', hw, hc⟩ := h
  refine ⟨B', hB'.trans ha, U', hU'.trans ht, hw, ?_⟩
  intro i hi hni
  by_cases hai : i ∈ A
  · exact hc i hai hni
  · exact (hn i hi hai).mono_right hU'

theorem HasSubforest.positive (h : HasSubforest e A T R a) : a.Positive := by
  obtain ⟨_, _, _, _, hw, _⟩ := h
  exact hw.positive

/-- A set of sites containing the roots and closed under the forest clauses
contains the entire forest. -/
theorem ForestMessage.minimal (h : ForestMessage e A T R a) (hr : R ⊆ U)
    (hc : ∀ i ∈ A, ∀ v ∈ e i, v ∈ U → i ∈ B ∧ e i ⊆ U) :
    A ⊆ B ∧ T ⊆ U := by
  induction h with
  | leaf => exact ⟨empty_subset _, hr⟩
  | join _ _ _ _ ih₁ ih₂ =>
    obtain ⟨ha, ht⟩ := ih₁ (subset_union_left.trans hr) (fun i hi => hc i (mem_union_left _ hi))
    obtain ⟨hb, hu⟩ := ih₂ (subset_union_right.trans hr) (fun i hi => hc i (mem_union_right _ hi))
    exact ⟨union_subset ha hb, union_subset ht hu⟩
  | @attach A D T W Q s i a b _ _ _ _ _ he ih₁ ih₂ =>
    obtain ⟨hi, hs⟩ := hc i (mem_insert_self _ _) s (by simp [he]) (singleton_subset_iff.mp hr)
    have hq : Q ⊆ U := (show Q ⊆ e i by rw [he]; exact subset_insert _ _).trans hs
    obtain ⟨ha, ht⟩ := ih₁ hr (fun j hj => hc j (mem_insert_of_mem (mem_union_left _ hj)))
    obtain ⟨hd, hw⟩ := ih₂ hq (fun j hj => hc j (mem_insert_of_mem (mem_union_right _ hj)))
    exact ⟨insert_subset hi (union_subset ha hd), union_subset ht hw⟩

private theorem component_subset {A' B' : Finset I} {T' U' : Finset V} {b : TreeMessage}
    (h : ForestMessage e A' T' R a) (k : ForestMessage e B' U' R b) (ha : A' ⊆ A)
    (hc : ∀ i ∈ A, i ∉ B' → Disjoint (e i) U') : A' ⊆ B' ∧ T' ⊆ U' := by
  refine h.minimal k.roots_subset ?_
  intro i hi v hv hv'
  have hb : i ∈ B' := by
    by_contra hn
    exact disjoint_left.mp (hc i (ha hi) hn) hv hv'
  exact ⟨hb, k.covers i hb⟩

/-- At fixed roots the complete child forest has a unique message. -/
theorem HasSubforest.unique {b : TreeMessage} (h : HasSubforest e A T R a)
    (k : HasSubforest e A T R b) : a = b := by
  obtain ⟨A', ha, T', _, hm, hc⟩ := h
  obtain ⟨B', hb, U', _, km, kc⟩ := k
  obtain ⟨hab, htu⟩ := component_subset hm km ha kc
  obtain ⟨hba, hut⟩ := component_subset km hm hb hc
  obtain rfl : A' = B' := Subset.antisymm hab hba
  obtain rfl : T' = U' := Subset.antisymm htu hut
  exact TreeMessage.ext (hm.values.1.trans km.values.1.symm)
    (hm.values.2.trans km.values.2.symm)

namespace ForestMessage

theorem subforest (h : ForestMessage e A T R a) : HasSubforest e A T R a :=
  ⟨_, Subset.refl _, _, Subset.refl _, h, fun _ hi hn => (hn hi).elim⟩

/-- For a child clause this computes `M` and `L` by multiplying the corresponding
entries from the trees rooted at its child sites. -/
theorem components (h : ForestMessage e A T R a) :
    ∃ f : V → TreeMessage, (∀ v ∈ R, HasSubforest e A T {v} (f v)) ∧
      a.D = ∏ v ∈ R, (f v).D ∧ a.C = ∏ v ∈ R, (f v).C := by
  induction h with
  | leaf r =>
    exact ⟨fun _ => TreeMessage.leaf, by simpa using (leaf (e := e) r).subforest,
      by simp, by simp⟩
  | @attach A B T U Q r i a b parent children hd ht hi he _ _ =>
    have hw := parent.attach children hd ht hi he
    exact ⟨fun _ => a.attach b, by simpa using hw.subforest, by simp, by simp⟩
  | @join A B T U R Q a b left right hd ht ih₁ ih₂ =>
    obtain ⟨f, hf, hfd, hfc⟩ := ih₁
    obtain ⟨g, hg, hgd, hgc⟩ := ih₂
    have hr := ht.mono left.roots_subset right.roots_subset
    let m (v) := if v ∈ R then f v else g v
    have hprod (k : TreeMessage → ℤ) :
        (∏ v ∈ R ∪ Q, k (m v)) = (∏ v ∈ R, k (f v)) * ∏ v ∈ Q, k (g v) := by
      rw [prod_union hr]
      congr 1
      · exact prod_congr rfl fun v hv => by simp [m, hv]
      · exact prod_congr rfl fun v hv => by simp [m, disjoint_left.mp hr.symm hv]
    refine ⟨m, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · rw [show m v = f v by simp [m, hv]]
        refine (hf v hv).mono subset_union_left subset_union_left ?_
        intro i hi hn
        exact ht.symm.mono_left (right.covers i ((mem_union.mp hi).resolve_left hn))
      · rw [show m v = g v by simp [m, disjoint_left.mp hr.symm hv]]
        refine (hg v hv).mono subset_union_right subset_union_right ?_
        intro i hi hn
        exact ht.mono_left (left.covers i ((mem_union.mp hi).resolve_right hn))
    · rw [hprod TreeMessage.D, ← hfd, ← hgd]; rfl
    · rw [hprod TreeMessage.C, ← hfc, ← hgc]; rfl

private theorem branches (h : ForestMessage e A T R a) (hr : R = {r}) :
    let S := A.filter fun i => r ∈ e i
    ∃ f : I → TreeMessage,
      (∀ i ∈ S, HasSubforest e (A.erase i) (T.erase r) ((e i).erase r) (f i)) ∧
      a.gap = (∏ i ∈ S, (f i).gap) ∧ a.ratio = 1 + ∑ i ∈ S, (f i).ratio := by
  induction h with
  | leaf =>
    refine ⟨fun _ => TreeMessage.leaf, ?_, ?_, ?_⟩ <;>
      norm_num [TreeMessage.leaf, TreeMessage.gap, TreeMessage.ratio]
  | join left right _ ht _ _ =>
    have h₁ := left.roots_nonempty.card_pos
    have h₂ := right.roots_nonempty.card_pos
    have hcard := congrArg Finset.card hr
    rw [card_union_of_disjoint (ht.mono left.roots_subset right.roots_subset),
      card_singleton] at hcard
    omega
  | @attach A B T U Q r' i a b parent children hd ht hi he ih _ =>
    obtain rfl : r' = r := singleton_inj.mp hr
    obtain ⟨f, hf, hfprod, hfsum⟩ := ih rfl
    let S := A.filter fun j => r' ∈ e j
    have hrT := singleton_subset_iff.mp parent.roots_subset
    have hrU : r' ∉ U := disjoint_left.mp ht hrT
    have hq : r' ∉ Q := fun h => hrU (children.roots_subset h)
    have hB : (B.filter fun j => r' ∈ e j) = ∅ :=
      filter_eq_empty_iff.mpr fun j hj h => hrU (children.covers j hj h)
    have hS : ((insert i (A ∪ B)).filter fun j => r' ∈ e j) = insert i S := by
      rw [filter_insert, filter_union, hB, union_empty, ite_eq_left (by simp [he])]
    have hiS : i ∉ S := fun h => hi (mem_union_left _ (mem_filter.mp h).1)
    let g := Function.update f i b
    have hgi : g i = b := Function.update_self _ _ _
    have hg (j) (hj : j ∈ S) : g j = f j :=
      Function.update_of_ne (fun h : j = i => hiS (h ▸ hj)) _ _
    dsimp only
    rw [hS]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hgi, he, erase_insert hq, erase_insert hi]
        refine children.subforest.mono subset_union_right ?_ ?_
        · intro v hv
          exact mem_erase.mpr ⟨fun h => hrU (h ▸ hv), mem_union_right _ hv⟩
        · intro k hk hn
          exact ht.mono_left (parent.covers k ((mem_union.mp hk).resolve_right hn))
      · rw [hg j hj]
        refine (hf j hj).mono
          (erase_subset_erase _ (subset_union_left.trans (subset_insert _ _)))
          (erase_subset_erase _ subset_union_left) ?_
        intro k hk hn
        obtain ⟨hne, hk⟩ := mem_erase.mp hk
        rcases mem_insert.mp hk with rfl | hk
        · rw [he]
          exact disjoint_insert_left.mpr ⟨notMem_erase _ _,
            ht.symm.mono children.roots_subset (erase_subset _ _)⟩
        have hb := (mem_union.mp hk).resolve_left (fun hk => hn (mem_erase.mpr ⟨hne, hk⟩))
        exact ht.symm.mono (children.covers k hb) (erase_subset _ _)
    · have heq : (∏ j ∈ S, (g j).gap) = ∏ j ∈ S, (f j).gap :=
        prod_congr rfl fun j hj => by rw [hg j hj]
      rw [prod_insert hiS, hgi, heq, TreeMessage.gap_attach, hfprod, mul_comm]
    · have heq : (∑ j ∈ S, (g j).ratio) = ∑ j ∈ S, (f j).ratio :=
        sum_congr rfl fun j hj => by rw [hg j hj]
      rw [sum_insert hiS, hgi, heq, parent.positive.ratio_attach children.positive, hfsum]
      ring

/-- Simultaneous child recurrence at one root. For each child clause `i` the
pair `f i` is the product pair on the forest rooted at the other sites of `i`.
All of the denominators in the two sums are strictly positive. -/
theorem recursion (h : ForestMessage e A T {r} a) :
    let S := A.filter fun i => r ∈ e i
    ∃ f : I → TreeMessage,
      (∀ i ∈ S, HasSubforest e (A.erase i) (T.erase r) ((e i).erase r) (f i)) ∧
      (∀ i ∈ S, 0 < (f i).gap) ∧
      (a.D : ℚ) = (∏ i ∈ S, (f i).gap) * (2 + ∑ i ∈ S, (f i).ratio) ∧
      (a.C : ℚ) = (∏ i ∈ S, (f i).gap) * (1 + ∑ i ∈ S, (f i).ratio) := by
  obtain ⟨f, hf, hp, hs⟩ := h.branches rfl
  refine ⟨f, hf, fun i hi => (hf i hi).positive.gap_pos, ?_, ?_⟩
  · rw [h.positive.recover.1, hp, hs]
    ring
  · rw [h.positive.recover.2, hp, hs]

end ForestMessage
end Quantum3SAT
