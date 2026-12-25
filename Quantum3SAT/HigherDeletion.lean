/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDeletionBasic
public import Quantum3SAT.HigherBoundary

/-! # Deletion and projection for subspace-valued simplicial chains -/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

variable {J A : Type} [LinearOrder J] [AddCommGroup A] [Module ℂ A]
  {W : Finset J → Submodule ℂ A} {D L M : Finset J} {d : ℕ} {i j : J}
  {a c : Finset J → A}

variable [Fintype J]

private theorem fill_link (hc : OnFaces W D L d c) (hcycle : bd c = 0)
    (hl : 0 < d → Fills W (insert i D) (L.erase i) (d - 1)) :
    ∃ b, OnFaces W (insert i D) (L.erase i) d b ∧ bd b = linkAt i c := by
  by_cases hd : 0 < d
  · obtain ⟨b, hb, he⟩ := hl hd _ (hc.linkAt i) (bd_linkAt_of_bd_eq_zero i hcycle)
    rw [Nat.sub_add_cancel hd] at hb
    exact ⟨b, hb, he⟩
  refine ⟨0, .zero, ?_⟩
  rw [bd_zero]
  funext T
  have hT : c (insert i T) = 0 := by
    by_contra hne
    apply hd
    rw [← (hc.support (insert i T) hne).2]
    exact card_pos.mpr ⟨i, mem_insert_self i T⟩
  simp [linkAt, hT]

/-- Fill the link first. Adding the boundary of the resulting cone cancels
every face through the deleted flag, leaving a cycle on the deletion.
Degree zero needs no link hypothesis. -/
theorem fills_of_link (hW : Antitone W) (hi : i ∈ L)
    (hd : Fills W D (L.erase i) d)
    (hl : 0 < d → Fills W (insert i D) (L.erase i) (d - 1)) :
    Fills W D L d := by
  intro c hc hcycle
  obtain ⟨b, hb, hb'⟩ := fill_link hc hcycle hl
  have ha := (hb.weaken (erase_subset _ _)).cone hi
  have hr := hc.add (ha.boundary hW)
  have hz : ∀ T, i ∈ T → (c + bd (cone i b)) T = 0 := by
    intro T hiT
    have hbT : b T = 0 := by
      by_contra hne
      exact (subset_erase.mp (hb.support T hne).1).2 hiT
    have he := congrFun (bd_cone i b) T
    rw [Pi.add_apply, hb', cone_linkAt i c hiT, hbT] at he
    rw [Pi.add_apply, add_comm]
    exact he
  obtain ⟨u, hu, hu'⟩ := hd _ (hr.erase hz) (by rw [bd_add, hcycle, bd_bd, zero_add])
  refine ⟨u - cone i b, (hu.weaken (erase_subset _ _)).sub ha, ?_⟩
  rw [bd_sub, hu', add_sub_cancel_right]

/-- If the mandatory constraints force zero, the zero chain fills every cycle. -/
theorem fills_of_bot (hW : Antitone W) (h₀ : W D = ⊥) : Fills W D L d := by
  intro c hc _
  refine ⟨0, .zero, ?_⟩
  rw [bd_zero]
  funext T
  have he : c T ∈ W D := hW subset_union_left (hc.local_mem T)
  rw [h₀, Submodule.mem_bot] at he
  exact he.symm

/-- When activating a flag forces a zero coefficient, no homology can
come from its link. -/
theorem fills_of_zero (hW : Antitone W) (hi : i ∈ L)
    (hz : W (insert i D) = ⊥)
    (hd : Fills W D (L.erase i) d) :
    Fills W D L d := by
  exact fills_of_link hW hi hd (fun _ => fills_of_bot hW hz)

omit [Fintype J] in
private theorem coextended (hc : OnFaces W D L d c)
    (hm : ∀ T ⊆ L, c T ∈ W (insert i (D ∪ T))) :
    OnFaces W (insert i D) L d c where
  support := hc.support
  local_mem T := by
    rw [insert_union]
    by_cases he : c T = 0
    · simp [he]
    · exact hm T (hc.support T he).1

/-- Split off the part of a cycle filling by a cone over `i`. The
complementary chain remains a cycle in the original coefficient spaces. -/
private theorem cone_projection (hW : Antitone W) (hi : i ∈ L)
    (P : A →ₗ[ℂ] A)
    (hP : ∀ T ⊆ L, ∀ x ∈ W (D ∪ T), P x ∈ W (insert i (D ∪ T)))
    (hc : OnFaces W D L d c) (hcycle : bd c = 0) :
    ∃ u, OnFaces W D L (d+1) u ∧ bd u = (fun T => P (c T)) ∧
      OnFaces W D L d (c - bd u) ∧ bd (c - bd u) = 0 := by
  let a : Finset J → A := fun T => P (c T)
  have ha : OnFaces W (insert i D) L d a := hc.map P (by
    intro T hT x hx
    rw [insert_union]
    exact hP T hT x hx)
  have hz : bd a = 0 := by
    unfold a
    rw [bd_linearMap, hcycle]
    funext T
    exact map_zero P
  have hu := ha.cone hi
  exact ⟨_, hu, bd_cone_of_bd_eq_zero i hz, hc.sub (hu.boundary hW),
    by rw [bd_sub, hcycle, bd_bd, sub_zero]⟩

/-- A projection which fixes the coefficients of faces through `i` reduces
the filling problem to deletion of `i`. -/
theorem fills_of_projection (hW : Antitone W) (hi : i ∈ L)
    (P : A →ₗ[ℂ] A)
    (hP : ∀ T ⊆ L, ∀ x ∈ W (D ∪ T), P x ∈ W (insert i (D ∪ T)))
    (hfix : ∀ T ⊆ L, i ∈ T → ∀ x ∈ W (D ∪ T), P x = x)
    (hd : Fills W D (L.erase i) d) :
    Fills W D L d := by
  intro c hc hcycle
  obtain ⟨u, hu, hu', hr, hr'⟩ := cone_projection hW hi P hP hc hcycle
  have hz : ∀ T, i ∈ T → (c - bd u) T = 0 := by
    intro T hiT
    rw [Pi.sub_apply, hu']
    by_cases he : c T = 0
    · simp [he]
    · exact sub_eq_zero.mpr (hfix T (hc.support _ he).1 hiT _ (hc.local_mem T)).symm
  obtain ⟨v, hv, hv'⟩ := hd _ (hr.erase hz) hr'
  refine ⟨v + u, (hv.weaken (erase_subset _ _)).add hu, ?_⟩
  rw [bd_add, hv', sub_add_cancel]

/-- Two complementary ranges supported by two cones fill every cycle. -/
theorem fills_of_projections (hW : Antitone W) (hi : i ∈ L) (hj : j ∈ L)
    (P : A →ₗ[ℂ] A)
    (hP : ∀ T ⊆ L, ∀ x ∈ W (D ∪ T), P x ∈ W (insert i (D ∪ T)))
    (hQ : ∀ T ⊆ L, ∀ x ∈ W (D ∪ T), x - P x ∈ W (insert j (D ∪ T))) :
    Fills W D L d := by
  intro c hc hcycle
  obtain ⟨u, hu, hu', hr, hr'⟩ := cone_projection hW hi P hP hc hcycle
  have he : OnFaces W (insert j D) L d (c - bd u) := by
    apply coextended hr
    intro T hT
    rw [Pi.sub_apply, hu']
    exact hQ T hT _ (hc.local_mem T)
  refine ⟨cone j (c - bd u) + u, (he.cone hj).add hu, ?_⟩
  rw [bd_add, bd_cone_of_bd_eq_zero j hr', sub_add_cancel]

end Quantum3SAT.LocalDim
