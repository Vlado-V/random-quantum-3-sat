/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaFactor

/-!
# Representatives across a square subsystem

The representatives of the square subsystem exhaust the sites in that
subsystem. Thus every SDR is uniquely assembled from one SDR of the square
subsystem and one of the residual supports.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

open scoped Classical

private abbrev Representatives (e : I → Finset V) :=
  {a : I → V // Function.Injective a ∧ ∀ i, a i ∈ e i}

private def innerReps {J : Finset I} {U : Finset V} (hs : ∀ i ∈ J, e i ⊆ U)
    (a : Representatives e) : Representatives (blockSupports e J U) :=
  ⟨fun i => ⟨a.val i.val, hs i.val i.property (a.property.2 i.val)⟩,
    fun _ _ h => Subtype.ext (a.property.1 (congrArg Subtype.val h)),
    fun i => mem_subtype.mpr (a.property.2 i.val)⟩

omit [Fintype I] [Fintype V] [DecidableEq I] in
private theorem outside_reps {J : Finset I} {U : Finset V} (hs : ∀ i ∈ J, e i ⊆ U)
    (hc : J.card = U.card) (a : Representatives e) {i : I} (hi : i ∉ J) : a.val i ∉ U := by
  have hbij : Function.Bijective (innerReps hs a).val :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(innerReps hs a).property.1, by simpa using hc⟩
  intro h
  obtain ⟨j, hj⟩ := hbij.2 ⟨a.val i, h⟩
  have heq : j.val = i := a.property.1 (congrArg Subtype.val hj)
  exact hi (heq ▸ j.property)

private def outerReps {J : Finset I} {U : Finset V} (hs : ∀ i ∈ J, e i ⊆ U)
    (hc : J.card = U.card) (a : Representatives e) :
    Representatives (blockSupports e Jᶜ Uᶜ) :=
  ⟨fun i => ⟨a.val i.val, mem_compl.mpr (outside_reps hs hc a (mem_compl.mp i.property))⟩,
    fun _ _ h => Subtype.ext (a.property.1 (congrArg Subtype.val h)),
    fun i => mem_subtype.mpr (a.property.2 i.val)⟩

private def glueReps (e : I → Finset V) (J : Finset I) (U : Finset V)
    (a : Representatives (blockSupports e J U)) (b : Representatives (blockSupports e Jᶜ Uᶜ)) :
    Representatives e := by
  refine ⟨fun i => if h : i ∈ J then (a.val ⟨i, h⟩).val
    else (b.val ⟨i, mem_compl.mpr h⟩).val, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    split at hij <;> split at hij
    · exact congrArg Subtype.val (a.property.1 (Subtype.ext hij))
    · rename_i hi hj
      exact ((mem_compl.mp (b.val ⟨j, mem_compl.mpr hj⟩).property)
        (hij ▸ (a.val ⟨i, hi⟩).property)).elim
    · rename_i hi hj
      exact ((mem_compl.mp (b.val ⟨i, mem_compl.mpr hi⟩).property)
        (hij.symm ▸ (a.val ⟨j, hj⟩).property)).elim
    · exact congrArg Subtype.val (b.property.1 (Subtype.ext hij))
  · intro i
    dsimp only
    split
    · rename_i hi
      exact mem_subtype.mp (a.property.2 ⟨i, hi⟩)
    · rename_i hi
      exact mem_subtype.mp (b.property.2 ⟨i, mem_compl.mpr hi⟩)

private def splitReps {J : Finset I} {U : Finset V} (hs : ∀ i ∈ J, e i ⊆ U)
    (hc : J.card = U.card) : Representatives e ≃
    Representatives (blockSupports e J U) × Representatives (blockSupports e Jᶜ Uᶜ) where
  toFun a := (innerReps hs a, outerReps hs hc a)
  invFun p := glueReps e J U p.1 p.2
  left_inv := by
    intro a
    apply Subtype.ext
    funext i
    simp [glueReps, innerReps, outerReps]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Subtype.ext (by simp [innerReps, glueReps])
    · apply Subtype.ext
      funext i
      exact Subtype.ext (by simp [outerReps, glueReps, mem_compl.mp i.property])

/-- A square subsystem also factors the count of matchings of the whole family. -/
theorem sdrCount_square_factor (e : I → Finset V) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    sdrCount e = sdrCount (blockSupports e J U) * sdrCount (blockSupports e Jᶜ Uᶜ) := by
  simpa only [Fintype.card_prod, Representatives, Fintype.card_subtype, sdrCount] using
    Fintype.card_congr (splitReps hs hc)

/-- The two systems of distinct representatives can be chosen independently. -/
theorem sdr_iff_square (e : I → Finset V) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    SDR e ↔ SDR (blockSupports e J U) ∧ SDR (blockSupports e Jᶜ Uᶜ) := by
  simp only [← sdrCount_pos_iff, sdrCount_square_factor e J U hs hc, Nat.pos_iff_ne_zero,
    mul_ne_zero_iff]

end Quantum3SAT
