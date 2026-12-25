/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Quantum3SAT.CoreLaw

/-!
# Binary dependences are carried by the core

Every row set having even multiplicities is stable under deletion of
singletons. Restriction to the surviving rows and bins therefore preserves
every nonempty dependent row set.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

variable {I V : Type} [DecidableEq V] {S T : Finset I} {B : Finset V}

theorem tossLoad_eq_restricted_load (w : I → Fin 3 → V) (S : Finset I) (v : V) :
    tossLoad w S v = allocLoad (Function.uncurry (fun i : S => w i.val)) v := by
  symm
  unfold allocLoad tossLoad
  apply card_bij (fun (p : ↥S × Fin 3) _ => (p.1.val,p.2))
  · intro p hp
    exact mem_tossSlots.mpr ⟨p.1.property,(mem_filter.mp hp).2⟩
  · rintro ⟨i,k⟩ _ ⟨j,l⟩ _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : I × Fin 3 => p.snd) he)
  · rintro ⟨i,k⟩ hp
    obtain ⟨hi,hv⟩ := mem_tossSlots.mp hp
    exact ⟨(⟨i,hi⟩,k),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem evenRows_iff_even_load {w : I → Fin 3 → V} :
    evenRows w S ↔ ∀ v, Even (tossLoad w S v) := by
  simp only [evenRows, tossLoad_eq_restricted_load]

theorem evenRows.stable {w : I → Fin 3 → V} (he : evenRows w S) : IsStable w S := by
  intro v h
  obtain ⟨k,hk⟩ := evenRows_iff_even_load.mp he v
  omega

variable [Fintype I] [DecidableEq I]

theorem CoreFiber.restrict_load (w : CoreFiber S B) (hT : T ⊆ S) (b : ↥B) :
    tossLoad w.draw.val (univ.filter fun i : ↥S => i.val ∈ T) b = tossLoad w.val T b.val := by
  unfold tossLoad
  apply card_bij (fun (p : ↥S × Fin 3) _ => (p.1.val,p.2))
  · intro p hp
    obtain ⟨hi,hv⟩ := mem_tossSlots.mp hp
    exact mem_tossSlots.mpr ⟨(mem_filter.mp hi).2,congrArg Subtype.val hv⟩
  · rintro ⟨i,k⟩ _ ⟨j,l⟩ _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : I × Fin 3 => p.snd) he)
  · rintro ⟨i,k⟩ hp
    obtain ⟨hi,hv⟩ := mem_tossSlots.mp hp
    refine ⟨(⟨i,hT hi⟩,k), mem_tossSlots.mpr ⟨?_,Subtype.ext hv⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,hi⟩

theorem CoreFiber.xorBad_draw (w : CoreFiber S B) (h : xorBad w.val) : xorBad w.draw.val := by
  obtain ⟨T,⟨i,hi⟩,he⟩ := h
  have ht : T ⊆ S := he.stable.subset_coreRows.trans w.property.1.subset
  refine ⟨univ.filter fun i : ↥S => i.val ∈ T,
    ⟨⟨i,ht hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,evenRows_iff_even_load.mpr ?_⟩
  intro b
  rw [w.restrict_load ht]
  exact evenRows_iff_even_load.mp he _

variable [Fintype V]

theorem pr_xorBad_core_le [Nonempty (CoreFiber S B)] :
    pr (fun w : CoreFiber S B => xorBad w.val) ≤
      pr (fun a : CoreDraw S B => xorBad a.val) := by
  rw [← pr_coreDraw]
  exact pr_mono fun w => w.xorBad_draw

end Quantum3SAT
