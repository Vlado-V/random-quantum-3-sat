/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSpanBasic

/-! # Simultaneously filling all clause subsets

At a given level all proper faces are already fixed. Their alternating sum is
a cycle because the old boundary equations identify its boundary with the
second alternating sum. Choices of fillings can therefore be made independently
across the level.
-/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

namespace Filling

variable {I J A : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    [AddCommGroup A] [Module ℂ A]

private structure Level (P : Finset J → Submodule ℂ A) (L : Finset I → Finset J)
    (x : A) (n : ℕ) (c : Finset I → Finset J → A) : Prop where
  bottom : c ∅ = base x
  support : ∀ F : Finset I, F.card ≤ n → OnFaces P ∅ (L F) F.card (c F)
  boundary : ∀ F : Finset I, F.card ≤ n → bd (c F) = faces c F

variable {P : Finset J → Submodule ℂ A} {L : Finset I → Finset J}
    {x : A} {n : ℕ} {c : Finset I → Finset J → A}

omit [Fintype I] [Fintype J] [LinearOrder J] in
private theorem faces_congr {a b : Finset I → Finset J → A} {F : Finset I}
    (hle : F.card ≤ n+1) (h : ∀ G : Finset I, G.card ≤ n → a G = b G) :
    faces a F = faces b F := by
  unfold faces
  refine sum_congr rfl fun i hi => ?_
  rw [h _ (show (F.erase i).card ≤ n by rw [card_erase_of_mem hi]; omega)]

private theorem Level.cycle (h : Level P L x n c) {F : Finset I}
    (hle : F.card ≤ n+1) : bd (faces c F) = 0 := by
  rw [bd_faces, faces_congr (b := faces c) hle h.boundary, faces_faces]
  rfl

omit [Fintype I] in
private theorem Level.support_faces (h : Level P L x n c) (hL : Monotone L)
    {F : Finset I} (hle : F.card ≤ n+1) :
    OnFaces P ∅ (L F) (F.card-1) (faces c F) := by
  apply sum_onFaces
  intro i hi
  have he := card_erase_of_mem hi
  have hs := (h.support (F.erase i) (by omega)).weaken (hL (erase_subset _ _))
  rw [he] at hs
  exact smul_onFaces hs _

variable (hL : Monotone L)
    (h₁ : ∀ i : I, ∃ a : Finset J → A, OnFaces P ∅ (L {i}) 1 a ∧ bd a = base x)
    (hf : ∀ F : Finset I, 2 ≤ F.card → Fills P ∅ (L F) (F.card - 1))

include hL h₁ hf

private theorem Level.next (h : Level P L x n c) (F : Finset I) :
    ∃ a : Finset J → A, F.card = n+1 →
      OnFaces P ∅ (L F) F.card a ∧ bd a = faces c F := by
  by_cases hF : F.card = n+1
  · by_cases hsmall : F.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hsmall
      obtain ⟨a, ha, hb⟩ := h₁ i
      have hsign : signAt ({i} : Finset I) i = 1 := by
        rw [← signAt_erase_self, erase_singleton]
        simp [signAt]
      exact ⟨a, fun _ => ⟨by simpa using ha, by simp [hb, faces, hsign, h.bottom]⟩⟩
    · obtain ⟨a, ha, hb⟩ := hf F (by omega) _ (h.support_faces hL hF.le) (h.cycle hF.le)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ F.card)] at ha
      exact ⟨a, fun _ => ⟨ha, hb⟩⟩
  · exact ⟨0, fun he => (hF he).elim⟩

private theorem build_levels (hx : x ∈ P ∅) (k : ℕ) :
    ∃ c : Finset I → Finset J → A, Level P L x k c := by
  induction k with
  | zero =>
    refine ⟨fun _ => base x, rfl, ?_, ?_⟩
    · intro F hF
      rw [Nat.eq_zero_of_le_zero hF]
      exact base_onFaces hx
    · intro F hF
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
      simp [he, faces, bd_base]
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    choose a ha using hc.next hL h₁ hf
    let b := fun F : Finset I => if F.card = k+1 then a F else c F
    have hsmall (F : Finset I) (hF : F.card ≤ k) : b F = c F :=
      ite_eq_right (by omega)
    refine ⟨b, (hsmall ∅ (by simp)).trans hc.bottom, ?_, ?_⟩
    · intro F hF
      by_cases he : F.card = k+1
      · rw [show b F = a F from ite_eq_left he]
        exact (ha F he).1
      · rw [hsmall _ (by omega)]
        exact hc.support _ (by omega)
    · intro F hF
      rw [faces_congr hF hsmall]
      by_cases he : F.card = k+1
      · rw [show b F = a F from ite_eq_left he]
        exact (ha F he).2
      · rw [hsmall _ (by omega)]
        exact hc.boundary _ (by omega)

/-- One coherent family of chains, including all lower-dimensional faces. -/
theorem coherent_chains (hx : x ∈ P ∅) :
    ∃ c : Finset I → Finset J → A,
      c ∅ ∅ = x ∧ (∀ F, OnFaces P ∅ (L F) F.card (c F)) ∧
        ∀ F, bd (c F) = faces c F := by
  obtain ⟨c, hc⟩ := build_levels hL h₁ hf hx (Fintype.card I)
  exact ⟨c, by simp [hc.bottom, base], fun F => hc.support F (card_le_univ F),
    fun F => hc.boundary F (card_le_univ F)⟩

end Filling
end Quantum3SAT.LocalDim
