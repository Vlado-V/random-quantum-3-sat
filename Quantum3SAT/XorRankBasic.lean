/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorRankDefs
public import Mathlib.Algebra.Field.ZMod

/-! # Unordered triples and ordered endpoint equations

The endpoint map forgets the ordering within each row. Equality with a
three-element support ensures that none of the endpoints was repeated.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {n m : ℕ} {u : Toss n m} {w : Fin m → Triple n}

theorem binaryIncidence_mulVec (w : Fin m → Triple n) (x : Fin n → ZMod 2) (i : Fin m) :
    (binaryIncidence w).mulVec x i = ∑ v ∈ supports w i, x v := by
  change (∑ v, (if v ∈ supports w i then (1 : ZMod 2) else 0) * x v) = _
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem fullBinaryRank_iff_linearIndependent :
    FullBinaryRank w ↔ LinearIndependent (ZMod 2) (binaryIncidence w).row := by
  rw [FullBinaryRank, Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin]
  exact eq_comm

theorem fullBinaryRank_iff_forall_xorConsistent :
    FullBinaryRank w ↔ ∀ b, XorConsistent w b := by
  simpa only [Fintype.card_fin, FullBinaryRank, Function.Surjective, XorConsistent] using
    (Matrix.mulVec_surjective_iff_rank_eq_card (M := binaryIncidence w)).symm

theorem FullBinaryRank.xorConsistent (hw : FullBinaryRank w) (b : Fin m → ZMod 2) :
    XorConsistent w b := fullBinaryRank_iff_forall_xorConsistent.mp hw b

/-- Every list of triples has an ordered representative. -/
theorem supports_eq_ends (w : Fin m → Triple n) : ∃ u : Toss n m, supports w = ends u := by
  let a (i : Fin m) : Fin 3 ≃ (supports w i) := (equivFinOfCardEq (w i).2).symm
  refine ⟨fun i j => (a i j).1, ?_⟩
  funext i
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := (a i).surjective ⟨v, hv⟩
    exact mem_image.mpr ⟨j, mem_univ j, congrArg Subtype.val hj⟩
  · intro hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (a i j).2

theorem sum_supports_eq_endpoints (h : supports w = ends u)
    {A : Type} [AddCommMonoid A] (x : Fin n → A) (i : Fin m) :
    ∑ v ∈ supports w i, x v = ∑ j, x (u i j) := by
  rw [h, ends]
  apply sum_image
  apply card_image_iff.mp
  change (ends u i).card = _
  rw [← h, (w i).2, card_univ, Fintype.card_fin]

theorem xorConsistent_iff (h : supports w = ends u) (b : Fin m → ZMod 2) :
    XorConsistent w b ↔ xorSolvable u b := by
  unfold XorConsistent xorSolvable
  apply exists_congr
  intro x
  rw [funext_iff]
  simp only [binaryIncidence_mulVec, sum_supports_eq_endpoints h]

/-- Restrict an independent family of rows to a prefix. -/
theorem FullBinaryRank.prefix {k : ℕ} (h : k ≤ m) (hw : FullBinaryRank w) :
    FullBinaryRank (fun i => w (Fin.castLE h i)) := by
  apply fullBinaryRank_iff_linearIndependent.mpr
  exact (fullBinaryRank_iff_linearIndependent.mp hw).comp (Fin.castLE h) (Fin.castLE_injective h)

/-- A solution for the full list also solves every prefix. -/
theorem XorConsistent.prefix {k : ℕ} {b : Fin m → ZMod 2} (h : k ≤ m) (hw : XorConsistent w b) :
    XorConsistent (fun i => w (Fin.castLE h i)) (fun i => b (Fin.castLE h i)) := by
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, funext fun i => congrFun hx (Fin.castLE h i)⟩

end Quantum3SAT
