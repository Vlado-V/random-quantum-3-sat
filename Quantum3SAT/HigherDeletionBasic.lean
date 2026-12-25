/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherChainDefs

/-! # Coefficient spaces under deletion, links, and cones -/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

variable {J A : Type} [LinearOrder J] [AddCommGroup A] [Module ℂ A]
  {W : Finset J → Submodule ℂ A} {D L M : Finset J} {d : ℕ} {i j : J}
  {a c : Finset J → A}

theorem OnFaces.zero : OnFaces W D L d (0 : Finset J → A) where
  support _ h := (h rfl).elim
  local_mem T := (W (D ∪ T)).zero_mem

theorem OnFaces.add (ha : OnFaces W D L d a) (hc : OnFaces W D L d c) :
    OnFaces W D L d (a + c) where
  support T h := by
    by_cases h₁ : a T = 0
    · apply hc.support T
      intro h₂
      exact h (by simp [h₁, h₂])
    · exact ha.support T h₁
  local_mem T := (W (D ∪ T)).add_mem (ha.local_mem T) (hc.local_mem T)

theorem OnFaces.sub (ha : OnFaces W D L d a) (hc : OnFaces W D L d c) :
    OnFaces W D L d (a - c) where
  support T h := by
    by_cases h₁ : a T = 0
    · apply hc.support T
      intro h₂
      exact h (by simp [h₁, h₂])
    · exact ha.support T h₁
  local_mem T := (W (D ∪ T)).sub_mem (ha.local_mem T) (hc.local_mem T)

theorem OnFaces.weaken (hc : OnFaces W D L d c) (hLM : L ⊆ M) :
    OnFaces W D M d c where
  support T h := ⟨(hc.support T h).1.trans hLM, (hc.support T h).2⟩
  local_mem := hc.local_mem

theorem OnFaces.erase (hc : OnFaces W D L d c) (hz : ∀ T, i ∈ T → c T = 0) :
    OnFaces W D (L.erase i) d c where
  support T h := ⟨subset_erase.mpr ⟨(hc.support T h).1, fun hi => h (hz T hi)⟩,
    (hc.support T h).2⟩
  local_mem := hc.local_mem

/-- Coning turns a mandatory flag into an active flag, with the same local
constraint attached to its coefficient. -/
theorem OnFaces.cone (hc : OnFaces W (insert i D) L d c) (hi : i ∈ L) :
    OnFaces W D L (d + 1) (cone i c) where
  support T h := by
    by_cases hiT : i ∈ T
    · have he : c (T.erase i) ≠ 0 := by
        intro he
        exact h (by simp [LocalDim.cone, he])
      obtain ⟨hT, hcard⟩ := hc.support _ he
      rw [card_erase_of_mem hiT] at hcard
      have hp := card_pos.mpr (show T.Nonempty from ⟨i, hiT⟩)
      have hsub := insert_subset_iff.mpr ⟨hi, hT⟩
      rw [insert_erase hiT] at hsub
      exact ⟨hsub, by omega⟩
    · exact (h (by simp [LocalDim.cone, hiT])).elim
  local_mem T := by
    by_cases hiT : i ∈ T
    · have hx := hc.local_mem (T.erase i)
      rw [insert_union, ← union_insert, insert_erase hiT] at hx
      rw [LocalDim.cone, ite_eq_left hiT]
      exact (W _).smul_mem _ hx
    · rw [LocalDim.cone, ite_eq_right hiT]
      exact (W _).zero_mem

/-- The converse operation reads the coefficients containing a specified
flag and makes that flag mandatory. -/
theorem OnFaces.linkAt (hc : OnFaces W D L d c) (i : J) :
    OnFaces W (insert i D) (L.erase i) (d - 1) (linkAt i c) where
  support T h := by
    by_cases hi : i ∈ T
    · exact (h (by simp [LocalDim.linkAt, hi])).elim
    · have he : c (insert i T) ≠ 0 := by
        intro he
        exact h (by simp [LocalDim.linkAt, he])
      obtain ⟨hT, hcard⟩ := hc.support _ he
      rw [card_insert_of_notMem hi] at hcard
      exact ⟨subset_erase.mpr ⟨(insert_subset_iff.mp hT).2, hi⟩, by omega⟩
  local_mem T := by
    by_cases hi : i ∈ T
    · rw [LocalDim.linkAt, ite_eq_left hi]
      exact (W _).zero_mem
    · rw [LocalDim.linkAt, ite_eq_right hi, insert_union, ← union_insert]
      exact (W _).smul_mem _ (hc.local_mem _)

/-- Apply a fixed linear map to every coefficient. The range condition is
needed only on faces contained in the active set. -/
theorem OnFaces.map (hc : OnFaces W D L d c) (P : A →ₗ[ℂ] A)
    (hP : ∀ T ⊆ L, ∀ x ∈ W (D ∪ T), P x ∈ W (M ∪ T)) :
    OnFaces W M L d (fun T => P (c T)) where
  support T h := hc.support T (fun he => h (by simp [he]))
  local_mem T := by
    by_cases he : c T = 0
    · simp [he]
    · exact hP T (hc.support T he).1 _ (hc.local_mem T)

variable [Fintype J]

/-- The boundary respects a decreasing family of local coefficient spaces. -/
theorem OnFaces.boundary (hc : OnFaces W D L (d + 1) c) (hW : Antitone W) :
    OnFaces W D L d (bd c) where
  support T h := by
    rw [bd] at h
    obtain ⟨a, ha, he⟩ := exists_ne_zero_of_sum_ne_zero h
    have hne : c (insert a T) ≠ 0 := by
      intro hz
      exact he (by rw [hz, smul_zero])
    obtain ⟨hT, hcard⟩ := hc.support _ hne
    rw [card_insert_of_notMem (mem_compl.mp ha)] at hcard
    exact ⟨(insert_subset_iff.mp hT).2, Nat.succ.inj hcard⟩
  local_mem T := by
    apply (W _).sum_mem
    intro a _
    exact (W _).smul_mem _ (hW (union_subset_union_right (subset_insert a T)) (hc.local_mem _))

theorem bd_linearMap (P : A →ₗ[ℂ] A) (c : Finset J → A) :
    bd (fun T => P (c T)) = fun T => P (bd c T) := by
  funext T
  simp only [bd, map_sum, map_smul]

end Quantum3SAT.LocalDim
