/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbBasic

/-! # Counting triples that contain a prescribed pair -/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n : ℕ} {P : Finset (Fin n)}

/-- The third site uniquely specifies a triple containing a given pair. -/
theorem card_triple_pair (hP : P.card = 2) :
    Fintype.card {w : Triple n // P ⊆ w.1} = n-2 := by
  let f : (Pᶜ : Finset (Fin n)) → {w : Triple n // P ⊆ w.1} :=
    fun a => ⟨⟨insert a.val P, by
      rw [card_insert_of_notMem (mem_compl.mp a.property), hP]⟩, subset_insert _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext ((insert_inj (mem_compl.mp a.property)).mp
        (congrArg (fun w => w.val.val) h))
    · intro w
      obtain ⟨x, hx⟩ := card_eq_one.mp (show (w.val.val \ P).card = 1 by
        rw [card_sdiff_of_subset w.property, w.val.property, hP])
      have hmem : x ∈ w.val.val \ P := by rw [hx]; exact mem_singleton_self _
      refine ⟨⟨x, mem_compl.mpr (mem_sdiff.mp hmem).2⟩, Subtype.ext (Subtype.ext ?_)⟩
      change insert x P = w.val.val
      rw [← singleton_union, ← hx, sdiff_union_of_subset w.property]
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe, card_compl,
    Fintype.card_fin, hP]

theorem pr_triple_pair (hP : P.card = 2) :
    pr (fun w : Triple n => P ⊆ w.1) = ((n-2:ℕ):ℝ) / n.choose 3 := by
  rw [pr_eq_card, card_triple_pair hP, triple_card]

/-- Two distinct triples containing a pair intersect exactly in that pair. -/
theorem triple_pair_eq_inter (hP : P.card = 2) {u v : Triple n}
    (hu : P ⊆ u.val) (hv : P ⊆ v.val) (hne : u ≠ v) : P = u.val ∩ v.val := by
  apply eq_of_subset_of_card_le (subset_inter hu hv)
  rw [hP]
  by_contra! h
  have h₁ := eq_of_subset_of_card_le (inter_subset_left (s₁ := u.val) (s₂ := v.val))
    (show u.val.card ≤ (u.val ∩ v.val).card by rw [u.property]; exact h)
  have h₂ := eq_of_subset_of_card_le (inter_subset_right (s₁ := u.val) (s₂ := v.val))
    (show v.val.card ≤ (u.val ∩ v.val).card by rw [v.property]; exact h)
  exact hne (Subtype.ext (h₁.symm.trans h₂))

end Quantum3SAT
