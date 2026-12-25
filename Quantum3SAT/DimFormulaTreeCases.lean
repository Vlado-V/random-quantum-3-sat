/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeRatio

/-! # Two-site trees and uniform stars -/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

namespace ForestMessage
variable {a : TreeMessage}

/-- A graph tree on `t` sites sends the pair `(t + 1, t)`. -/
theorem graph_tree (h : ForestMessage e A T R a)
    (hr : R.card = 1) (h₂ : ∀ i ∈ A, (e i).card = 2) :
    a.D = (T.card : ℤ) + 1 ∧ a.C = (T.card : ℤ) := by
  induction h with
  | leaf => simp [TreeMessage.leaf]
  | join left right _ ht _ _ =>
    have h₁ := left.roots_nonempty.card_pos
    have h₂ := right.roots_nonempty.card_pos
    rw [card_union_of_disjoint (ht.mono left.roots_subset right.roots_subset)] at hr
    omega
  | @attach A B T U Q r i a b parent children _ ht _ he ih₁ ih₂ =>
    have hrT := singleton_subset_iff.mp parent.roots_subset
    have hrQ : r ∉ Q := fun hv => disjoint_left.mp ht hrT (children.roots_subset hv)
    have hQ : Q.card = 1 := by
      have h' := h₂ i (mem_insert_self _ _)
      rw [he, card_insert_of_notMem hrQ] at h'
      omega
    obtain ⟨hd, hc⟩ := ih₁ (card_singleton _)
      (fun i hi => h₂ i (mem_insert_of_mem (mem_union_left _ hi)))
    obtain ⟨hd', hc'⟩ := ih₂ hQ
      (fun i hi => h₂ i (mem_insert_of_mem (mem_union_right _ hi)))
    simp only [card_union_of_disjoint ht, Nat.cast_add, TreeMessage.attach, hd, hc, hd', hc']
    constructor <;> ring

private theorem isolated_sites (h : ForestMessage e A T R a) (ha : A = ∅) : T = R := by
  induction h with
  | leaf => rfl
  | join _ _ _ _ ih₁ ih₂ =>
    rw [union_eq_empty] at ha
    rw [ih₁ ha.1, ih₂ ha.2]
  | attach => simp at ha

/-- A forest of isolated sites is assembled by disjoint union. -/
theorem isolated (e : I → Finset V) (R : Finset V) (hr : R.Nonempty) :
    ∃ b, ForestMessage e ∅ R R b := by
  induction R using Finset.induction_on with
  | empty => simp at hr
  | insert v R hv ih =>
    rcases R.eq_empty_or_nonempty with rfl | h
    · exact ⟨_, leaf v⟩
    obtain ⟨b, hb⟩ := ih h
    exact ⟨_, by simpa using (leaf v).join hb (by simp) (disjoint_singleton_left.mpr hv)⟩

/-- Construct the rooted incidence tree for a family of clauses which meet
only at the common site `r`. -/
theorem star (e : I → Finset V) (r : V) (A : Finset I)
    (hr : ∀ i ∈ A, r ∈ e i) (hc : ∀ i ∈ A, 2 ≤ (e i).card)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint ((e i).erase r) ((e j).erase r)) :
    ∃ a, ForestMessage e A (insert r (A.biUnion fun i => (e i).erase r)) {r} a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨TreeMessage.leaf, by simpa using leaf (e := e) r⟩
  | insert i A hi ih =>
    have hri := hr i (mem_insert_self _ _)
    have he : ((e i).erase r).Nonempty := by
      rw [← card_pos, card_erase_of_mem hri]
      have := hc i (mem_insert_self _ _)
      omega
    obtain ⟨a, ha⟩ := ih (fun j hj => hr j (mem_insert_of_mem hj))
      (fun j hj => hc j (mem_insert_of_mem hj))
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    obtain ⟨b, hb⟩ := isolated e _ he
    have ht : Disjoint (insert r (A.biUnion fun i => (e i).erase r)) ((e i).erase r) := by
      rw [disjoint_insert_left, disjoint_biUnion_left]
      exact ⟨notMem_erase _ _, fun j hj => hd j (mem_insert_of_mem hj)
        i (mem_insert_self _ _) (fun h => hi (h ▸ hj))⟩
    refine ⟨a.attach b, ?_⟩
    rw [biUnion_insert, union_comm ((e i).erase r), ← insert_union]
    simpa only [union_empty] using
      ha.attach hb (by simp) ht (by simpa using hi) (insert_erase hri).symm

/-- In a uniform star with `k` leaves per clause, the child forest of each
clause sends `(2^k, 1)`. -/
theorem uniform_star (h : ForestMessage e A T {r} a) {k : ℕ}
    (hr : ∀ i ∈ A, r ∈ e i) (hk : ∀ i ∈ A, (e i).card = k + 1) :
    (a.D : ℚ) = (2 ^ k - 1) ^ A.card * (2 + (A.card : ℚ) / (2 ^ k - 1)) := by
  obtain ⟨f, hf, _, hd, _⟩ := h.recursion
  rw [filter_true_of_mem hr] at hf hd
  have hpair (i) (hi : i ∈ A) : (f i).D = 2 ^ k ∧ (f i).C = 1 := by
    obtain ⟨B, hB, U, hU, hm, _⟩ := hf i hi
    have hb : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hrU := hm.covers j hj (hr j (mem_erase.mp (hB hj)).2)
      exact notMem_erase _ _ (hU hrU)
    have hu := hm.isolated_sites hb
    have hc : ((e i).erase r).card = k := by
      rw [card_erase_of_mem (hr i hi), hk i hi]
      omega
    rw [hb, hu] at hm
    refine ⟨by simpa [rootSum, deg, hc] using hm.values.1, ?_⟩
    rw [hm.values.2]
    simp only [rootSum, powerset_empty, sum_singleton, card_empty, pow_zero, one_mul]
    exact prod_eq_one fun v hv => by rw [ite_eq_left hv]; simp [deg]
  have hgap (i) (hi : i ∈ A) : (f i).gap = 2 ^ k - 1 := by
    simp [TreeMessage.gap, (hpair i hi).1, (hpair i hi).2]
  have hratio (i) (hi : i ∈ A) : (f i).ratio = 1 / (2 ^ k - 1) := by
    simp [TreeMessage.ratio, hgap i hi, (hpair i hi).2]
  rw [hd, prod_eq_pow_card hgap, sum_eq_card_nsmul hratio, nsmul_eq_mul, mul_one_div]

end ForestMessage
end Quantum3SAT
