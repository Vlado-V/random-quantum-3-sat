/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoreDefs
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Peeling and distinct representatives

Every stable subsystem lies inside the core. A singleton slot belongs to
no stable subsystem of the current rows, so deleting its row preserves
the core. The same deletion can be reversed when building a matching.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT

variable {I V : Type} [DecidableEq V] {w : I → Fin 3 → V} {S T : Finset I} {v : V}

@[simp] theorem mem_tossSlots {p : I × Fin 3} :
    p ∈ tossSlots w S v ↔ p.1 ∈ S ∧ w p.1 p.2 = v := by
  simp [tossSlots]

theorem mem_allocEnds_iff {i : I} : v ∈ allocEnds w i ↔ ∃ k, w i k = v := by
  simp [allocEnds]

theorem tossLoad_mono (w : I → Fin 3 → V) (v : V) (h : S ⊆ T) :
    tossLoad w S v ≤ tossLoad w T v := by
  refine card_le_card fun p hp => ?_
  obtain ⟨hi, hv⟩ := mem_tossSlots.mp hp
  exact mem_tossSlots.mpr ⟨h hi, hv⟩

theorem tossLoad_pos_iff :
    0 < tossLoad w S v ↔ v ∈ S.biUnion (allocEnds w) := by
  rw [tossLoad, card_pos, mem_biUnion]
  constructor
  · rintro ⟨⟨i,k⟩, h⟩
    obtain ⟨hi, hv⟩ := mem_tossSlots.mp h
    exact ⟨i, hi, mem_allocEnds_iff.mpr ⟨k, hv⟩⟩
  · rintro ⟨i, hi, hv⟩
    obtain ⟨k, hk⟩ := mem_allocEnds_iff.mp hv
    exact ⟨(i,k), mem_tossSlots.mpr ⟨hi, hk⟩⟩

theorem tossLoad_pos (w : I → Fin 3 → V) {i : I} (hi : i ∈ S) (k : Fin 3) :
    0 < tossLoad w S (w i k) :=
  card_pos.mpr ⟨(i,k), mem_tossSlots.mpr ⟨hi,rfl⟩⟩

theorem IsStable.two_le (h : IsStable w S) {v : V} (hv : v ∈ S.biUnion (allocEnds w)) :
    2 ≤ tossLoad w S v := by
  have := tossLoad_pos_iff.mpr hv
  exact (Nat.lt_of_le_of_ne this (h v).symm)

variable [Fintype I] [DecidableEq I]

theorem mem_coreRows_iff {i : I} : i ∈ coreRows w ↔ ∃ S, i ∈ S ∧ IsStable w S := by
  simp [coreRows]

theorem IsStable.subset_coreRows (h : IsStable w S) : S ⊆ coreRows w :=
  fun _ hi => mem_coreRows_iff.mpr ⟨S, hi, h⟩

theorem coreRows_stable (w : I → Fin 3 → V) : IsStable w (coreRows w) := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (tossLoad_pos_iff.mp (show
    0 < tossLoad w (coreRows w) v by omega))
  obtain ⟨S, hiS, hS⟩ := mem_coreRows_iff.mp hi
  have h₂ := (hS.two_le (mem_biUnion.mpr ⟨i, hiS, hvi⟩)).trans
    (tossLoad_mono w v hS.subset_coreRows)
  omega

theorem coreRows_avoid_singleton (w : I → Fin 3 → V) {S : Finset I}
    (hS : coreRows w ⊆ S) {i : I} {k : Fin 3} (h : tossLoad w S (w i k) = 1) :
    coreRows w ⊆ S.erase i := by
  intro j hj
  refine mem_erase.mpr ⟨?_, hS hj⟩
  rintro rfl
  have hl := tossLoad_mono w (w j k) hS
  have hp := tossLoad_pos w hj k
  exact coreRows_stable w (w j k) (by omega)

theorem mem_coreBins_iff : v ∈ coreBins w ↔ 0 < tossLoad w (coreRows w) v :=
  tossLoad_pos_iff.symm

theorem mem_coreBins_of_row {i : I} (hi : i ∈ coreRows w) (k : Fin 3) :
    w i k ∈ coreBins w :=
  mem_coreBins_iff.mpr (tossLoad_pos w hi k)

theorem sdr_core_le {n m : ℕ} (w : Toss n m) (h : SDR (ends w)) : coreM w ≤ coreN w :=
  (all_card_le_biUnion_card_iff_existsInjective' (ends w)).mpr h (coreRows w)

omit [Fintype I] in
private theorem erase_singleton_lt {i : I} {k : Fin 3}
    (h : tossSlots w S v = {(i,k)}) :
    ((S.erase i).biUnion (allocEnds w)).card < (S.biUnion (allocEnds w)).card := by
  apply card_lt_card
  have hsub : (S.erase i).biUnion (allocEnds w) ⊆ S.biUnion (allocEnds w) := by
    intro u hu
    obtain ⟨j,hj,huj⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨j, mem_of_mem_erase hj, huj⟩
  refine (ssubset_iff_of_subset hsub).mpr ⟨v, tossLoad_pos_iff.mp ?_, ?_⟩
  · simp [tossLoad,h]
  · intro hv
    obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp hv
    obtain ⟨l,hl⟩ := mem_allocEnds_iff.mp hvj
    have hm : (j,l) ∈ tossSlots w S v := mem_tossSlots.mpr ⟨mem_of_mem_erase hj, hl⟩
    rw [h, mem_singleton] at hm
    exact (mem_erase.mp hj).1 (congrArg Prod.fst hm)

/-- To match all rows it suffices to match the core rows to the original bins. -/
theorem sdr_of_coreRows (h : SDR (fun i : ↥(coreRows w) => allocEnds w i)) :
    SDR (allocEnds w) := by
  obtain ⟨f, hf, hmem⟩ := h
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : IsStable w S
    · let g : ↥S → ↥(S.biUnion (allocEnds w)) :=
        fun i => ⟨f ⟨i.1, hS.subset_coreRows i.2⟩, mem_biUnion.mpr ⟨i.1,i.2,hmem _⟩⟩
      have hg : Function.Injective g := by
        intro i j hij
        have h := hf (congrArg Subtype.val hij)
        exact Subtype.ext (congrArg (fun p : ↥(coreRows w) => p.val) h)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
    · unfold IsStable at hS
      push Not at hS
      obtain ⟨v,hv⟩ := hS
      obtain ⟨⟨i,k⟩,h⟩ := card_eq_one.mp hv
      have hi : i ∈ S := (mem_tossSlots.mp (show (i,k) ∈ tossSlots w S v by simp [h])).1
      rw [← card_erase_add_one hi]
      exact (Nat.succ_le_succ (ih _ (erase_ssubset hi))).trans (erase_singleton_lt h)

end Quantum3SAT
