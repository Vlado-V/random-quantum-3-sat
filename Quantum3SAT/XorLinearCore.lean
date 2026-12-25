/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorLinearDual
public import Quantum3SAT.XorCoreRows

/-!
# Exact preservation under peeling

The surviving rows carry the entire space of binary dependences. Restriction
to the core preserves consistency for each fixed right-hand side, and it
preserves the row-rank deficit exactly.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    {S : Finset I} {B : Finset V}

namespace CoreFiber

private def restrictSet (S T : Finset I) := univ.filter fun i : ↥S => i.val ∈ T
private def liftSet (T : Finset ↥S) := T.map (Function.Embedding.subtype (· ∈ S))

omit [Fintype I] [DecidableEq I] in
private theorem liftSet_subset (T : Finset ↥S) : liftSet T ⊆ S := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact j.property

omit [Fintype I] in
private theorem liftSet_restrictSet {T : Finset I} (hT : T ⊆ S) :
    liftSet (restrictSet S T) = T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  · intro hi
    exact mem_map.mpr ⟨⟨i, hT hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

omit [Fintype I] in
private theorem restrictSet_liftSet (T : Finset ↥S) : restrictSet S (liftSet T) = T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := mem_map.mp (mem_filter.mp hi).2
    exact (show j = i from Subtype.ext he) ▸ hj
  · intro hi
    exact mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨i, hi, rfl⟩⟩

private theorem evenRows_iff_restrictSet (w : CoreFiber S B) {T : Finset I} (hT : T ⊆ S) :
    evenRows w.val T ↔ evenRows w.draw.val (restrictSet S T) := by
  rw [evenRows_iff_even_load, evenRows_iff_even_load]
  simp only [restrictSet, w.restrict_load hT]
  refine ⟨fun h v => h v.val, fun h v => ?_⟩
  by_cases hv : v ∈ B
  · exact h ⟨v, hv⟩
  have hz : tossLoad w.val T v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    apply hv
    rw [← w.property.2, mem_coreBins_iff]
    exact hp.trans_le (tossLoad_mono w.val v (hT.trans w.property.1.symm.subset))
  rw [hz]
  exact Even.zero

private noncomputable def evenRowsEquiv (w : CoreFiber S B) :
    {T : Finset I // evenRows w.val T} ≃ {T : Finset ↥S // evenRows w.draw.val T} where
  toFun T := ⟨restrictSet S T.val, (w.evenRows_iff_restrictSet
    (T.property.stable.subset_coreRows.trans w.property.1.subset)).mp T.property⟩
  invFun T := ⟨liftSet T.val, (w.evenRows_iff_restrictSet (liftSet_subset T.val)).mpr
    (by rw [restrictSet_liftSet]; exact T.property)⟩
  left_inv T := Subtype.ext (liftSet_restrictSet
    (T.property.stable.subset_coreRows.trans w.property.1.subset))
  right_inv T := Subtype.ext (restrictSet_liftSet T.val)

theorem card_evenRows_eq_draw (w : CoreFiber S B) :
    Fintype.card {T : Finset I // evenRows w.val T} =
      Fintype.card {T : Finset ↥S // evenRows w.draw.val T} :=
  Fintype.card_congr w.evenRowsEquiv

variable [Fintype V]

theorem xorSolvable_iff_draw (w : CoreFiber S B) (b : I → ZMod 2) :
    xorSolvable w.val b ↔ xorSolvable w.draw.val (fun i => b i.val) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun v => x v.val, fun i => hx i.val⟩
  · rw [xorSolvable_iff_forall_evenRows, xorSolvable_iff_forall_evenRows]
    intro h T ht
    have hT := ht.stable.subset_coreRows.trans w.property.1.subset
    have he := h _ ((w.evenRows_iff_restrictSet hT).mp ht)
    rw [← liftSet_restrictSet hT, liftSet, sum_map]
    exact he

theorem xor_rank_deficit (w : CoreFiber S B) :
    Fintype.card I - (Matrix.of (xorRow w.val)).rank =
      S.card - (Matrix.of (xorRow w.draw.val)).rank := by
  have he := w.card_evenRows_eq_draw
  rw [card_evenRows_eq_pow, card_evenRows_eq_pow, Fintype.card_coe] at he
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he.ge)

theorem pr_xorSolvable_eq_draw (w : CoreFiber S B) :
    pr (xorSolvable w.val) = pr (xorSolvable w.draw.val) := by
  rw [pr_xorSolvable_eq, pr_xorSolvable_eq, w.xor_rank_deficit, Fintype.card_coe]

end CoreFiber

theorem xor_core_deficit_le [Fintype V] (w : I → Fin 3 → V) :
    coreM w - coreN w ≤ Fintype.card I - (Matrix.of (xorRow w)).rank :=
  xor_rank_deficit_ge w (coreRows w)

end Quantum3SAT
