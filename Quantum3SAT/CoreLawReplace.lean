/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoreLawBasic

/-!
# Resampling the two-core

If the surviving labels and bins are fixed, we can replace the surviving
allocation by any allocation with all loads at least two. Indeed, the new
allocation gives an internally stable set. Any enlargement to a bigger
stable set would also have been an enlargement before resampling, since
the degrees at outside bins are unchanged.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT

variable {I V : Type} [DecidableEq V] {S : Finset I} {B : Finset V}

/-- The labelled allocations to the designated core bins. -/
abbrev CoreDraw (S : Finset I) (B : Finset V) :=
  {a : ↥S → Fin 3 → ↥B // coreAlloc a}

theorem tossLoad_eq_allocLoad {w : I → Fin 3 → V} {a : ↥S → Fin 3 → ↥B}
    (h : ∀ (i : ↥S) (k : Fin 3), w i.val k = (a i k).val) (b : ↥B) :
    tossLoad w S b.val = allocLoad (Function.uncurry a) b := by
  symm
  unfold allocLoad tossLoad
  apply card_bij (fun (p : ↥S × Fin 3) _ => (p.1.val,p.2))
  · intro p hp
    refine mem_tossSlots.mpr ⟨p.1.property, (h p.1 p.2).trans ?_⟩
    exact congrArg Subtype.val (mem_filter.mp hp).2
  · rintro ⟨i,k⟩ _ ⟨j,l⟩ _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : I × Fin 3 => p.snd) he)
  · rintro ⟨i,k⟩ hp
    obtain ⟨hi, hv⟩ := mem_tossSlots.mp hp
    refine ⟨(⟨i,hi⟩,k), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact Subtype.ext ((h ⟨i,hi⟩ k).symm.trans hv)

theorem stable_of_coreDraw {w : I → Fin 3 → V} (a : CoreDraw S B)
    (h : ∀ (i : ↥S) (k : Fin 3), w i.val k = (a.val i k).val) :
    IsStable w S ∧ S.biUnion (allocEnds w) = B := by
  have sub : S.biUnion (allocEnds w) ⊆ B := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨k,rfl⟩ := mem_allocEnds_iff.mp hvi
    rw [h ⟨i,hi⟩ k]
    exact (a.val _ _).property
  have two (v : V) (hv : v ∈ B) : 2 ≤ tossLoad w S v := by
    rw [tossLoad_eq_allocLoad h ⟨v,hv⟩]
    exact a.property _
  constructor
  · intro v hv
    have hp := tossLoad_pos_iff.mp (show 0 < tossLoad w S v by omega)
    have := two v (sub hp)
    omega
  · exact Subset.antisymm sub (fun v hv => tossLoad_pos_iff.mp (Nat.zero_lt_of_lt (two v hv)))

variable [Fintype I] [DecidableEq I]

/-- The event that exactly the prescribed rows and bins survive. -/
abbrev CoreFiber (S : Finset I) (B : Finset V) :=
  {w : I → Fin 3 → V // coreRows w = S ∧ coreBins w = B}

theorem CoreFiber.slot_mem (w : CoreFiber S B) (i : ↥S) (k : Fin 3) :
    w.val i.val k ∈ B := by
  have hi : i.val ∈ coreRows w.val := by rw [w.property.1]; exact i.property
  have hm := mem_coreBins_of_row hi k
  rw [w.property.2] at hm
  exact hm

/-- Restrict to the surviving rows and bins, retaining the load constraint. -/
noncomputable def CoreFiber.draw (w : CoreFiber S B) : CoreDraw S B := by
  let a : ↥S → Fin 3 → ↥B := fun i k => ⟨w.val i.val k, w.slot_mem i k⟩
  refine ⟨a, fun b => ?_⟩
  rw [← tossLoad_eq_allocLoad (w := w.val) (a := a) (fun _ _ => rfl)]
  have hm : b.val ∈ coreBins w.val := by rw [w.property.2]; exact b.property
  have hh := (coreRows_stable w.val).two_le hm
  rw [w.property.1] at hh
  exact hh

theorem CoreFiber.draw_val (w : CoreFiber S B) (i : ↥S) (k : Fin 3) :
    (w.draw.val i k).val = w.val i.val k := rfl

/-- Replacing the internal rows preserves exactly the core. -/
theorem CoreFiber.replace_preserves (w : CoreFiber S B) (a : CoreDraw S B)
    {u : I → Fin 3 → V}
    (h : ∀ (i : ↥S) (k : Fin 3), u i.val k = (a.val i k).val)
    (hout : ∀ i ∉ S, u i = w.val i) :
    coreRows u = S ∧ coreBins u = B := by
  obtain ⟨hs,hb⟩ := stable_of_coreDraw a h
  have hsub := hs.subset_coreRows
  have hstable : IsStable w.val (coreRows u) := by
    intro v
    by_cases hv : v ∈ B
    · have hm : v ∈ coreBins w.val := by rw [w.property.2]; exact hv
      have h₂ := ((coreRows_stable w.val).two_le hm).trans
        (tossLoad_mono w.val v (show coreRows w.val ⊆ coreRows u by rw [w.property.1]; exact hsub))
      omega
    · have he : tossSlots w.val (coreRows u) v = tossSlots u (coreRows u) v := by
        ext ⟨i,k⟩
        rw [mem_tossSlots, mem_tossSlots]
        change i ∈ coreRows u ∧ w.val i k = v ↔ i ∈ coreRows u ∧ u i k = v
        by_cases hi : i ∈ S
        · have h₁ : w.val i k ≠ v := fun e => hv (e ▸ w.slot_mem ⟨i,hi⟩ k)
          have h₂ : u i k ≠ v := by
            rw [h ⟨i,hi⟩ k]
            exact fun e => hv (e ▸ (a.val ⟨i,hi⟩ k).property)
          simp [h₁,h₂]
        · rw [hout i hi]
      unfold tossLoad
      rw [he]
      exact coreRows_stable u v
  have hrows : coreRows u = S :=
    Subset.antisymm (w.property.1 ▸ hstable.subset_coreRows) hsub
  exact ⟨hrows, by rw [coreBins, hrows, hb]⟩

noncomputable def CoreFiber.replace (w : CoreFiber S B) (a : CoreDraw S B) : CoreFiber S B := by
  let u : I → Fin 3 → V := fun i k => if hi : i ∈ S then (a.val ⟨i,hi⟩ k).val else w.val i k
  refine ⟨u, w.replace_preserves a ?_ ?_⟩
  · intro i k
    simp [u, i.property]
  · intro i hi
    funext k
    simp [u, hi]

theorem CoreFiber.replace_val (w : CoreFiber S B) (a : CoreDraw S B) (i : I) (k : Fin 3) :
    (w.replace a).val i k =
      if hi : i ∈ S then (a.val ⟨i,hi⟩ k).val else w.val i k := rfl

@[simp] theorem CoreFiber.draw_replace (w : CoreFiber S B) (a : CoreDraw S B) :
    (w.replace a).draw = a := by
  apply Subtype.ext
  funext i k
  apply Subtype.ext
  simp [draw_val, replace_val, i.property]

@[simp] theorem CoreFiber.replace_draw (w : CoreFiber S B) : w.replace w.draw = w := by
  apply Subtype.ext
  funext i k
  rw [replace_val]
  split
  · rfl
  · rfl

@[simp] theorem CoreFiber.replace_replace (w : CoreFiber S B) (a b : CoreDraw S B) :
    (w.replace a).replace b = w.replace b := by
  apply Subtype.ext
  funext i k
  by_cases hi : i ∈ S <;> simp [replace_val, hi]

/-- A bijection between allocations with the same surviving sets but
potentially different internal allocations. -/
noncomputable def CoreFiber.equiv (a b : CoreDraw S B) :
    {w : CoreFiber S B // w.draw = a} ≃ {w : CoreFiber S B // w.draw = b} where
  toFun w := ⟨w.val.replace b, w.val.draw_replace b⟩
  invFun w := ⟨w.val.replace a, w.val.draw_replace a⟩
  left_inv w := by
    apply Subtype.ext
    change (w.val.replace b).replace a = w.val
    rw [CoreFiber.replace_replace]
    exact (congrArg w.val.replace w.property.symm).trans w.val.replace_draw
  right_inv w := by
    apply Subtype.ext
    change (w.val.replace a).replace b = w.val
    rw [CoreFiber.replace_replace]
    exact (congrArg w.val.replace w.property.symm).trans w.val.replace_draw

end Quantum3SAT
