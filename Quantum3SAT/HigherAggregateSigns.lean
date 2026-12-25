/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherAggregateDefs

/-! # Orientation after a monotone map

An injective face keeps its sign. If a projected face contains the same
owner twice, deleting either of the two flags gives the same owner set.
The resulting two terms have opposite signs whenever they contribute.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
noncomputable section

variable {J I A : Type} [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  [AddCommGroup A] [Module ℂ A]


namespace Aggregate
variable {p : J → I} {T : Finset J} {a b : J}

omit [Fintype J] [Fintype I] in
theorem image_erase_inj (hi : Set.InjOn p T) (ha : a ∈ T) :
    (T.erase a).image p = (T.image p).erase (p a) := by
  ext j
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x,⟨hne,hx⟩,rfl⟩
    exact ⟨fun he => hne (hi hx ha he), x, hx, rfl⟩
  · rintro ⟨hne,x,hx,rfl⟩
    exact ⟨x,⟨fun h => hne (congrArg p h),hx⟩,rfl⟩

omit [Fintype J] [Fintype I] in
theorem image_erase_repeat (hb : b ∈ T) (hne : a ≠ b) (he : p a = p b) :
    (T.erase a).image p = T.image p := by
  refine Subset.antisymm (image_mono p (show T.erase a ≤ T from erase_subset _ _)) ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases h : x = a
  · subst x
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hne.symm,hb⟩,he.symm⟩
  · exact mem_image_of_mem p (mem_erase.mpr ⟨h,hx⟩)

omit [Fintype J] [Fintype I] in
theorem sign_image (hp : Monotone p) (hi : Set.InjOn p T) (ha : a ∈ T) :
    signAt (T.image p) (p a) = signAt T a := by
  have hf : T.filter (fun x => p x < p a) = T.filter (· < a) := by
    refine filter_congr fun x hx => ?_
    exact ⟨fun h => lt_of_not_ge fun he => h.not_ge (hp he),
      fun h => lt_of_le_of_ne (hp h.le) (fun he => h.ne (hi hx ha he))⟩
  unfold signAt
  rw [filter_image, hf, card_image_of_injOn]
  exact hi.mono (filter_subset _ _)

omit [Fintype J] [Fintype I] in
theorem sign_cancel (hp : Monotone p) (ha : a ∈ T) (hb : b ∈ T) (hlt : a < b)
    (he : p a = p b) (hi : Set.InjOn p (T.erase a)) (hj : Set.InjOn p (T.erase b)) :
    signAt T a = -signAt T b := by
  have hx := sign_image hp hi (mem_erase.mpr ⟨hlt.ne', hb⟩)
  have hy := sign_image hp hj (mem_erase.mpr ⟨hlt.ne, ha⟩)
  rw [image_erase_repeat hb hlt.ne he, signAt_erase_lt ha hlt] at hx
  rw [image_erase_repeat ha hlt.ne' he.symm, signAt_erase_ge T hlt.le, he] at hy
  exact hy.symm.trans hx

omit [Fintype J] [Fintype I] in
theorem degenerate_aux (hp : Monotone p) (ha : a ∈ T) (hb : b ∈ T) (hlt : a < b)
    (he : p a = p b) (F : Finset I) (x : A) :
    (∑ i ∈ T, if (T.erase i).image p = F ∧ (T.erase i).card = F.card
      then signAt T i • x else 0) = 0 := by
  have hsub : ({a,b} : Finset J) ⊆ T := by
    intro i h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  rw [← sum_subset hsub, sum_pair hlt.ne]
  · rw [image_erase_repeat hb hlt.ne he, image_erase_repeat ha hlt.ne' he.symm,
      card_erase_of_mem ha, card_erase_of_mem hb]
    split
    · rename_i h
      have hi : Set.InjOn p (T.erase a) := by
        rw [← card_image_iff, image_erase_repeat hb hlt.ne he, card_erase_of_mem ha, h.1, h.2]
      have hj : Set.InjOn p (T.erase b) := by
        rw [← card_image_iff, image_erase_repeat ha hlt.ne' he.symm, card_erase_of_mem hb, h.1, h.2]
      rw [sign_cancel hp ha hb hlt he hi hj, neg_smul, neg_add_cancel]
    · exact add_zero _
  · intro i _ hi
    split
    · rename_i h
      have hinj : Set.InjOn p (T.erase i) := card_image_iff.mp (by rw [h.1,h.2])
      have ha' : a ∈ T.erase i := mem_erase.mpr
        ⟨fun e => hi (mem_insert.mpr (Or.inl e.symm)),ha⟩
      have hb' : b ∈ T.erase i := mem_erase.mpr
        ⟨fun e => hi (mem_insert.mpr (Or.inr (mem_singleton.mpr e.symm))),hb⟩
      exact (hlt.ne (hinj ha' hb' he)).elim
    · rfl

omit [Fintype J] [Fintype I] in
theorem degenerate (hp : Monotone p) (hi : ¬ Set.InjOn p T) (F : Finset I) (x : A) :
    (∑ i ∈ T, if (T.erase i).image p = F ∧ (T.erase i).card = F.card
      then signAt T i • x else 0) = 0 := by
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨a,ha,b,hb,he,hne⟩ := hi
  rcases hne.lt_or_gt with h|h
  · exact degenerate_aux hp ha hb h he F x
  · exact degenerate_aux hp hb ha h he.symm F x

end Aggregate
end
end Quantum3SAT.LocalDim
