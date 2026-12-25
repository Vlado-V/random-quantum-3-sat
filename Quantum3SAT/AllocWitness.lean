/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs
public import Quantum3SAT.ProbBasic
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Minimal deficient sets of rows in an allocation

A smallest Hall obstruction on `l` rows uses `l - 1` bins. Deleting any row
leaves its set of bins unchanged. Thus on the selected rows every selected
bin receives at least two slots. On the remaining rows all unselected bins
must receive at least two slots by the minimum-load constraint.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT

namespace Allocation

variable {I V : Type} [DecidableEq I] [DecidableEq V]

/-- The part of minimality needed when counting allocations. -/
def Witness (e : I → Finset V) (S : Finset I) (T : Finset V) : Prop :=
  S.biUnion e = T ∧ ∀ i ∈ S, (S.erase i).biUnion e = T

variable [Fintype I] [Fintype V]

/-- An allocation with minimum load two, in row-major order. -/
abbrev Core (I V : Type) [Fintype I] [DecidableEq V] :=
  {w : I → Fin 3 → V // coreAlloc w}

omit [DecidableEq I] in
theorem core_covers (w : Core I V) : univ.biUnion (allocEnds w.val) = univ := by
  refine eq_univ_iff_forall.mpr fun v => ?_
  obtain ⟨⟨i, j⟩, h⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (w.property v))
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp h).2⟩⟩

omit [Fintype V] in
/-- A cardinal-minimal Hall obstruction uses one fewer bin than its row count.
Deleting any single row leaves the union unchanged. -/
theorem hall_witness {e : I → Finset V} (hfail : ¬ SDR e) :
    ∃ (S : Finset I) (T : Finset V), T.card + 1 = S.card ∧ Witness e S T := by
  have hbad : ¬∀ S : Finset I, S.card ≤ (S.biUnion e).card :=
    fun h => hfail ((all_card_le_biUnion_card_iff_existsInjective' e).mp h)
  push Not at hbad
  obtain ⟨A, hA⟩ := hbad
  let bad := univ.filter fun S : Finset I => (S.biUnion e).card < S.card
  obtain ⟨S, hS, hmin⟩ := exists_min_image bad card
    ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
  have hdef := (mem_filter.mp hS).2
  have hpos : 0 < S.card := (Nat.zero_le _).trans_lt hdef
  have herase (i : I) (hi : i ∈ S) : S.card - 1 ≤ ((S.erase i).biUnion e).card := by
    rw [← card_erase_of_mem hi]
    by_contra! h
    exact (card_erase_lt_of_mem hi).not_ge
      (hmin (S.erase i) (mem_filter.mpr ⟨mem_univ _, h⟩))
  have heq (i : I) (hi : i ∈ S) : (S.erase i).biUnion e = S.biUnion e :=
    eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
      ((Nat.le_sub_one_of_lt hdef).trans (herase i hi))
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  have hlo := herase i hi
  rw [heq i hi] at hlo
  exact ⟨S, S.biUnion e, by omega, rfl, heq⟩

/-- Union bound over the row set and the bin set of a Hall obstruction of given size. -/
theorem witness_level_le {Ω : Type} [Fintype Ω] (e : Ω → I → Finset V) {l : ℕ} {p : ℝ}
    (hp : ∀ S : Finset I, S.card = l → ∀ T : Finset V, T.card = l-1 →
      pr (fun w : Ω => Witness (e w) S T) ≤ p) :
    pr (fun w : Ω => ∃ S ∈ powersetCard l (univ : Finset I),
      ∃ T ∈ powersetCard (l-1) (univ : Finset V), Witness (e w) S T) ≤
      ((Fintype.card I).choose l : ℝ) * (Fintype.card V).choose (l-1) * p := by
  refine le_trans (pr_exists_mem_le _ (fun S (w : Ω) =>
      ∃ T ∈ powersetCard (l-1) (univ : Finset V), Witness (e w) S T)) ?_
  have hS (S : Finset I) (hS : S ∈ powersetCard l univ) :
      pr (fun w : Ω => ∃ T ∈ powersetCard (l-1) (univ : Finset V),
        Witness (e w) S T) ≤ ((Fintype.card V).choose (l-1) : ℝ) * p := by
    refine le_trans (pr_exists_mem_le _ fun T (w : Ω) =>
      Witness (e w) S T) ?_
    simpa only [card_powersetCard, card_univ, nsmul_eq_mul] using
      (sum_le_card_nsmul (powersetCard (l-1) (univ : Finset V))
        (fun T => pr (fun w : Ω => Witness (e w) S T)) p
        (fun T hT => hp S (mem_powersetCard.mp hS).2 T (mem_powersetCard.mp hT).2))
  simpa only [card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc] using
    (sum_le_card_nsmul (powersetCard l (univ : Finset I)) _ _ hS)

/-- In a core below balance the obstruction cannot use all rows. -/
theorem exists_witness (w : Core I V) (hMN : Fintype.card I ≤ Fintype.card V)
    (hfail : ¬ SDR (allocEnds w.val)) :
    ∃ l ∈ Ico 1 (Fintype.card I), ∃ S ∈ powersetCard l (univ : Finset I),
      ∃ T ∈ powersetCard (l-1) (univ : Finset V), Witness (allocEnds w.val) S T := by
  obtain ⟨S, T, hsize, h⟩ := hall_witness hfail
  have hlt : S.card < Fintype.card I := by
    refine (card_lt_iff_ne_univ S).mpr fun heq => ?_
    have hT : T = univ := h.1.symm.trans (by rw [heq, core_covers])
    rw [heq, hT, card_univ, card_univ] at hsize
    omega
  exact ⟨S.card, mem_Ico.mpr ⟨by omega, hlt⟩, S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    T, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, h⟩

variable {S : Finset I} {T : Finset V}

/-- Separate selected and unselected rows while retaining the slot labels. -/
def left (w : Core I V) (h : Witness (allocEnds w.val) S T) (a : S × Fin 3) : T :=
  ⟨w.val a.1 a.2, by
    rw [← h.1]
    exact mem_biUnion.mpr ⟨_, a.1.property, mem_image.mpr ⟨a.2, mem_univ _, rfl⟩⟩⟩

def right (w : Core I V) (a : (Sᶜ : Finset I) × Fin 3) : V :=
  w.val a.1 a.2

omit [Fintype V] in
theorem left_load (w : Core I V) (h : Witness (allocEnds w.val) S T) (b : T) :
    2 ≤ allocLoad (left w h) b := by
  obtain ⟨b, hb₀⟩ := b
  have hv := hb₀
  rw [← h.1] at hv
  obtain ⟨i, hi, hb⟩ := mem_biUnion.mp hv
  obtain ⟨j, _, hj⟩ := mem_image.mp hb
  have hv' := hb₀
  rw [← h.2 i hi] at hv'
  obtain ⟨i', hi', hb'⟩ := mem_biUnion.mp hv'
  obtain ⟨hne, hi'⟩ := mem_erase.mp hi'
  obtain ⟨j', _, hj'⟩ := mem_image.mp hb'
  apply one_lt_card.mpr
  refine ⟨(⟨i', hi'⟩, j'), mem_filter.mpr ⟨mem_univ _, Subtype.ext hj'⟩,
    (⟨i, hi⟩, j), mem_filter.mpr ⟨mem_univ _, Subtype.ext hj⟩, ?_⟩
  exact fun he => hne (congrArg (fun a : S × Fin 3 => a.1.val) he)

theorem right_load (w : Core I V) (h : Witness (allocEnds w.val) S T) (v : V) (hv : v ∈ Tᶜ) :
    2 ≤ allocLoad (right (S := S) w) v := by
  have out (i : I) (j : Fin 3) (he : w.val i j = v) : i ∈ Sᶜ := by
    refine mem_compl.mpr fun hi => (mem_compl.mp hv) ?_
    rw [← h.1]
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, mem_univ _, he⟩⟩
  obtain ⟨⟨i, j⟩, hi, ⟨i', j'⟩, hi', hne⟩ := one_lt_card.mp (w.property v)
  have he := (mem_filter.mp hi).2
  have he' := (mem_filter.mp hi').2
  apply one_lt_card.mpr
  refine ⟨(⟨i, out i j he⟩, j), mem_filter.mpr ⟨mem_univ _, he⟩,
    (⟨i', out i' j' he'⟩, j'), mem_filter.mpr ⟨mem_univ _, he'⟩, ?_⟩
  exact fun h' => hne (congrArg (fun a : (Sᶜ : Finset I) × Fin 3 => (a.1.val, a.2)) h')

/-- Splitting a witness gives an injection into two allocation spaces. -/
theorem witness_card_le (S : Finset I) (T : Finset V) :
    Fintype.card {w : Core I V // Witness (allocEnds w.val) S T} ≤
      Fintype.card {f : S × Fin 3 → T // ∀ v, 2 ≤ allocLoad f v} *
      Fintype.card {g : (Sᶜ : Finset I) × Fin 3 → V // ∀ v ∈ Tᶜ, 2 ≤ allocLoad g v} := by
  rw [← Fintype.card_prod]
  let splitRows : {w : Core I V // Witness (allocEnds w.val) S T} →
      {f : S × Fin 3 → T // ∀ v, 2 ≤ allocLoad f v} ×
        {g : (Sᶜ : Finset I) × Fin 3 → V // ∀ v ∈ Tᶜ, 2 ≤ allocLoad g v} :=
    fun w => (⟨left w.val w.property, left_load w.val w.property⟩,
      ⟨right w.val, right_load w.val w.property⟩)
  apply Fintype.card_le_of_injective splitRows
  intro w w' h
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  by_cases hi : i ∈ S
  · exact congrArg (fun a => (a.1.val (⟨i, hi⟩, j)).val) h
  · exact congrArg (fun a => a.2.val (⟨i, mem_compl.mpr hi⟩, j)) h

/-- Forgetting the row grouping preserves the minimum-load event exactly. -/
def coreEquiv (I V : Type) [Fintype I] [DecidableEq V] :
    Core I V ≃ {w : I × Fin 3 → V // ∀ v, 2 ≤ allocLoad w v} :=
  (Equiv.curry I (Fin 3) V).symm.subtypeEquiv fun _ => Iff.rfl

end Allocation

end Quantum3SAT
