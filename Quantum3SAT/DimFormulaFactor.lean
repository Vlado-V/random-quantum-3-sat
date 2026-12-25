/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaSquare

/-!
# Splitting off a square subsystem

Suppose the clauses in `J` only use sites in `U`, and the two sets have the
same cardinality. For fixed choices of clauses outside `J`, their degrees
on `U` simply change the weights of the square subsystem. The identity
`weighted_square` shows that these weights disappear in the alternating sum.
The remaining factor is the formula for the residual family on `Uᶜ`.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

/-- Retain the clauses indexed by `J` and shorten them to the sites in `U`. -/
def blockSupports (e : I → Finset V) (J : Finset I) (U : Finset V) : J → Finset U :=
  fun i => (e i.val).subtype (· ∈ U)

private def untag {J : Finset I} (A : Finset J) : Finset I :=
  A.map (Function.Embedding.subtype (· ∈ J))

omit [Fintype I] [DecidableEq I] in
private theorem untag_subset {J : Finset I} (A : Finset J) : untag A ⊆ J := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact j.property

omit [Fintype I] [DecidableEq I] in
private theorem untag_card {J : Finset I} (A : Finset J) : (untag A).card = A.card :=
  card_map _

omit [Fintype I] [Fintype V] [DecidableEq I] in
private theorem deg_block (e : I → Finset V) {J : Finset I} {U : Finset V}
    (A : Finset J) (v : U) :
    deg e (untag A) v.val = deg (blockSupports e J U) A v := by
  simp only [deg, untag, filter_map, card_map, blockSupports, Function.comp_def,
    Function.Embedding.subtype_apply, mem_subtype]
  rfl

private theorem untag_disjoint {J : Finset I} (A : Finset J) (B : Finset ↥(Jᶜ)) :
    Disjoint (untag A) (untag B) := by
  exact disjoint_left.mpr fun _ hi hj =>
    (mem_compl.mp (untag_subset B hj)) (untag_subset A hi)

/-- A subset of all clauses is exactly a pair of subsets on the two sides. -/
private def partitionClauses (J : Finset I) : Finset J × Finset ↥(Jᶜ) ≃ Finset I where
  toFun p := untag p.1 ∪ untag p.2
  invFun S := (S.subtype (· ∈ J), S.subtype (· ∈ Jᶜ))
  left_inv := by
    rintro ⟨A, B⟩
    apply Prod.ext
    · ext i
      rw [mem_subtype, mem_union, or_iff_left
        (fun hi => (mem_compl.mp (untag_subset B hi)) i.property)]
      exact mem_map' (Function.Embedding.subtype (· ∈ J))
    · ext i
      rw [mem_subtype, mem_union, or_iff_right
        (fun hi => (mem_compl.mp i.property) (untag_subset A hi))]
      exact mem_map' (Function.Embedding.subtype (· ∈ Jᶜ))
  right_inv := by
    intro S
    simp only [untag, subtype_map, mem_compl]
    exact filter_union_filter_not_eq (· ∈ J) S

omit [Fintype V] in
private theorem split_degrees (e : I → Finset V) {J : Finset I} (A : Finset J)
    (B : Finset ↥(Jᶜ)) (v : V) :
    deg e (untag A ∪ untag B) v = deg e (untag A) v + deg e (untag B) v := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (untag_disjoint A B))]

omit [Fintype I] [DecidableEq I] in
private theorem outside_degree (e : I → Finset V) {J : Finset I} {U : Finset V}
    (hs : ∀ i ∈ J, e i ⊆ U) (A : Finset J) (v : ↥(Uᶜ)) :
    deg e (untag A) v.val = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr fun i hi hv =>
    (mem_compl.mp v.property) (hs i (untag_subset A hi) hv)

private theorem split_summand (e : I → Finset V) {J : Finset I} {U : Finset V}
    (hs : ∀ i ∈ J, e i ⊆ U) (A : Finset J) (B : Finset ↥(Jᶜ)) :
    (-1 : ℤ) ^ ((partitionClauses J) (A, B)).card *
        (∏ v, (2 - (deg e ((partitionClauses J) (A, B)) v : ℤ))) =
      ((-1 : ℤ) ^ A.card * ∏ v : U,
        ((2 - (deg e (untag B) v.val : ℤ)) - deg (blockSupports e J U) A v)) *
      ((-1 : ℤ) ^ B.card * ∏ v : ↥(Uᶜ), (2 - (deg (blockSupports e Jᶜ Uᶜ) B v : ℤ))) := by
  have hinside :
      (∏ v ∈ U, (2 - (deg e (untag A ∪ untag B) v : ℤ))) =
        ∏ v : U, ((2 - (deg e (untag B) v.val : ℤ)) - deg (blockSupports e J U) A v) := by
    rw [← prod_coe_sort U]
    apply prod_congr rfl
    intro v _
    rw [split_degrees, deg_block, Nat.cast_add]
    ring
  have houtside :
      (∏ v ∈ Uᶜ, (2 - (deg e (untag A ∪ untag B) v : ℤ))) =
        ∏ v : ↥(Uᶜ), (2 - (deg (blockSupports e Jᶜ Uᶜ) B v : ℤ)) := by
    rw [← prod_coe_sort Uᶜ]
    apply prod_congr rfl
    intro v _
    rw [split_degrees, outside_degree e hs A v, zero_add, deg_block]
  change (-1 : ℤ) ^ (untag A ∪ untag B).card *
    (∏ v, (2 - (deg e (untag A ∪ untag B) v : ℤ))) = _
  rw [card_union_of_disjoint (untag_disjoint A B), untag_card, untag_card, pow_add,
    ← prod_mul_prod_compl U, hinside, houtside, mul_mul_mul_comm]

/-- A square subsystem contributes its number of SDRs as a factor. The
complement retains precisely the sites outside this subsystem. -/
theorem formula_square_factor (e : I → Finset V) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    formula e = (sdrCount (blockSupports e J U) : ℤ) * formula (blockSupports e Jᶜ Uᶜ) := by
  have hc' : Fintype.card J = Fintype.card U := by simpa using hc
  unfold formula
  rw [← (partitionClauses J).sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
  apply sum_congr rfl
  intro B _
  simp only [split_summand e hs]
  rw [← sum_mul, weighted_square (blockSupports e J U) hc'
    (fun v => 2 - (deg e (untag B) v.val : ℤ))]

omit [Fintype I] [DecidableEq I] in
/-- Simultaneous restriction of the index and site sets preserves sparsity. -/
theorem Sparse.blockSupports (h : Sparse e) (J : Finset I) (U : Finset V) :
    Sparse (Quantum3SAT.blockSupports e J U) := by
  intro A hA
  have hincl : untag (heavy (Quantum3SAT.blockSupports e J U) A) ⊆ heavy e (untag A) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (deg_block e A w).symm ▸ (mem_filter.mp hw).2⟩
  have hbound := h (untag A) (by rwa [untag_card])
  rw [untag_card] at hbound
  have hle := card_le_card hincl
  rw [untag_card] at hle
  exact le_trans (Nat.add_le_add_right hle 2) hbound

end Quantum3SAT
