/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Even row sets, full row rank, and matching

An entry is the parity of its multiplicity in the three slots. This includes
repetitions within a row. Over the binary field a dependence is exactly a
nonempty even row set. Surjectivity on right-hand sides gives Hall's
inequalities by restricting the system to each subfamily.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Quantum3SAT

variable {I V : Type} [DecidableEq V]

/-- Binary incidence row counting repeated endpoints with multiplicity. -/
def xorRow (w : I → Fin 3 → V) (i : I) (v : V) : ZMod 2 :=
  (allocLoad (w i) v : ZMod 2)

theorem xorRow_eq_sum (w : I → Fin 3 → V) (i : I) (v : V) :
    xorRow w i v = ∑ j : Fin 3, if w i j = v then (1 : ZMod 2) else 0 := by
  simp only [xorRow, allocLoad, sum_boole]

theorem sum_xorRow_apply (w : I → Fin 3 → V) (S : Finset I) (v : V) :
    (∑ i ∈ S, xorRow w i) v =
      (allocLoad (Function.uncurry (fun i : S => w i.val)) v : ZMod 2) := by
  simp only [Finset.sum_apply]
  rw [← S.sum_attach]
  simp only [xorRow_eq_sum]
  have hh : (∑ t : ↥S × Fin 3, if w t.1.val t.2 = v then (1 : ZMod 2) else 0) =
      (allocLoad (Function.uncurry (fun i : S => w i.val)) v : ZMod 2) := by
    rw [sum_boole]
    rfl
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem evenRows_iff_sum_xorRow_eq_zero (w : I → Fin 3 → V) (S : Finset I) :
    evenRows w S ↔ ∑ i ∈ S, xorRow w i = 0 := by
  rw [funext_iff]
  simp only [evenRows, sum_xorRow_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

variable [Fintype I]

theorem not_xorBad_iff_linearIndependent (w : I → Fin 3 → V) :
    ¬ xorBad w ↔ LinearIndependent (ZMod 2) (xorRow w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    by_contra hi
    let S := univ.filter fun j => c j ≠ 0
    refine h ⟨S, ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩,
      (evenRows_iff_sum_xorRow_eq_zero w S).mpr ?_⟩
    unfold S
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) hc
    by_cases hj : c j = 0
    · simp [hj]
    have hone : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    simp [hone _ hj]
  · rintro h ⟨S, ⟨i, hi⟩, he⟩
    let c := fun j => if j ∈ S then (1 : ZMod 2) else 0
    have hc : ∑ j, c j • xorRow w j = 0 := by
      simpa only [c, ite_smul, one_smul, zero_smul, ← sum_filter, filter_mem_eq_inter,
        univ_inter] using (evenRows_iff_sum_xorRow_eq_zero w S).mp he
    simpa [c, hi] using h c hc i

variable [Fintype V]

omit [Fintype I] in
theorem xorRow_mulVec (w : I → Fin 3 → V) (x : V → ZMod 2) (i : I) :
    (Matrix.of (xorRow w)).mulVec x i = ∑ j, x (w i j) := by
  change (∑ v, xorRow w i v * x v) = _
  simp only [xorRow_eq_sum, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype I] in
theorem xorSolvable_iff_mulVec (w : I → Fin 3 → V) (b : I → ZMod 2) :
    xorSolvable w b ↔ ∃ x, (Matrix.of (xorRow w)).mulVec x = b := by
  simp only [xorSolvable, funext_iff, xorRow_mulVec]

theorem not_xorBad_iff_rank_eq_card (w : I → Fin 3 → V) :
    ¬ xorBad w ↔ (Matrix.of (xorRow w)).rank = Fintype.card I := by
  rw [not_xorBad_iff_linearIndependent, linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_row]
  exact eq_comm

theorem not_xorBad_iff_forall_xorSolvable (w : I → Fin 3 → V) :
    ¬ xorBad w ↔ ∀ b : I → ZMod 2, xorSolvable w b := by
  rw [not_xorBad_iff_rank_eq_card, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  simp only [Function.Surjective, xorSolvable_iff_mulVec]

theorem xorSolvable_of_not_xorBad {w : I → Fin 3 → V} (h : ¬ xorBad w)
    (b : I → ZMod 2) : xorSolvable w b :=
  (not_xorBad_iff_forall_xorSolvable w).mp h b

omit [Fintype V] in
/-- A subsystem on rows `S` can realize all its right-hand sides using
only the vertices in the union of its supports. -/
theorem sdr_of_forall_xorSolvable {w : I → Fin 3 → V}
    (h : ∀ b : I → ZMod 2, xorSolvable w b) : SDR (allocEnds w) := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  let U := S.biUnion (allocEnds w)
  let j (i : ↥S) (k : Fin 3) : U := ⟨w i.val k,
    mem_biUnion.mpr ⟨i.val, i.property, mem_image.mpr ⟨k, mem_univ k, rfl⟩⟩⟩
  let F : (↥U → ZMod 2) → ↥S → ZMod 2 := fun x i => ∑ k, x (j i k)
  have hs : Function.Surjective F := by
    intro b
    obtain ⟨x, hx⟩ := h (Function.extend Subtype.val b 0)
    refine ⟨fun v => x v.val, funext fun i => ?_⟩
    exact (hx i.val).trans (Subtype.val_injective.extend_apply _ _ i)
  have hc := Fintype.card_le_of_surjective F hs
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem sdr_of_not_xorBad {w : I → Fin 3 → V} (h : ¬ xorBad w) : SDR (allocEnds w) :=
  sdr_of_forall_xorSolvable ((not_xorBad_iff_forall_xorSolvable w).mp h)

end Quantum3SAT
