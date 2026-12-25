/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeSum
public import Quantum3SAT.DimFormulaFactor

/-!
# Multiplication of the alternating formula across components

Both clause indices and sites can be partitioned into corresponding blocks.
As long as every support lies in the corresponding site block, the formula
factors, without any sparsity or connectedness hypothesis.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]

/-- Rewrite the alternating sum over subsets of a block as a sum with
the restricted clause and site types. -/
theorem rootSum_block (e : I → Finset V) (B : Finset I) (T : Finset V) :
    rootSum e B T ∅ 2 = formula (blockSupports e B T) := by
  unfold rootSum formula
  symm
  let f := Function.Embedding.subtype (· ∈ B)
  refine sum_nbij' (fun S => S.map f) (fun X => X.subtype (· ∈ B)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · exact fun _ _ => mem_univ _
  · intro S _
    ext i
    rw [mem_subtype]
    exact mem_map' f
  · intro X hX
    rw [show f = Function.Embedding.subtype (· ∈ B) from rfl,
      subtype_map, filter_mem_eq_inter, inter_eq_left.mpr (mem_powerset.mp hX)]
  · intro S _
    rw [card_map, ← prod_coe_sort T]
    apply congrArg ((-1 : ℤ) ^ S.card * ·)
    apply prod_congr rfl
    intro v _
    simp only [deg, f, filter_map, card_map, blockSupports, Function.comp_def,
      Function.Embedding.subtype_apply, mem_subtype, ite_self]
    rfl

theorem rootSum_components {A : Type} [DecidableEq A] (C : Finset A) (e : I → Finset V)
    (B : A → Finset I) (T : A → Finset V)
    (he : ∀ a ∈ C, ∀ i ∈ B a, e i ⊆ T a)
    (hB : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (B a) (B b))
    (hT : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (T a) (T b)) :
    rootSum e (C.biUnion B) (C.biUnion T) ∅ 2 =
      ∏ a ∈ C, formula (blockSupports e (B a) (T a)) := by
  induction C using Finset.induction_on with
  | empty => simp [rootSum]
  | @insert a C ha ih =>
    have hin : C ⊆ insert a C := subset_insert _ _
    have hx : a ∈ insert a C := mem_insert_self _ _
    have hdis (b : A) (hb : b ∈ C) : a ≠ b := fun heq => ha (heq ▸ hb)
    have hb : Disjoint (B a) (C.biUnion B) := (disjoint_biUnion_right _ _ _).mpr
      fun b hb => hB a hx b (hin hb) (hdis b hb)
    have ht : Disjoint (T a) (C.biUnion T) := (disjoint_biUnion_right _ _ _).mpr
      fun b hb => hT a hx b (hin hb) (hdis b hb)
    have he' : ∀ i ∈ C.biUnion B, e i ⊆ C.biUnion T := by
      intro i hi
      obtain ⟨b, hb, hi⟩ := mem_biUnion.mp hi
      exact (he b (hin hb) i hi).trans (subset_biUnion_of_mem T hb)
    have hu := rootSum_union (he a hx) he' hb ht (empty_subset _) (empty_subset _) 2
    rw [union_empty] at hu
    rw [prod_insert ha, biUnion_insert, biUnion_insert, hu, rootSum_block e (B a),
      ih (fun b h => he b (hin h)) (fun b h c k => hB b (hin h) c (hin k))
        (fun b h c k => hT b (hin h) c (hin k))]

/-- The product formula for a disjoint decomposition, including isolated sites. -/
theorem formula_components [Fintype I] [Fintype V] {A : Type} [DecidableEq A]
    (C : Finset A) (e : I → Finset V) (B : A → Finset I) (T : A → Finset V)
    (he : ∀ a ∈ C, ∀ i ∈ B a, e i ⊆ T a)
    (hBC : C.biUnion B = univ) (hTC : C.biUnion T = univ)
    (hB : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (B a) (B b))
    (hT : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (T a) (T b)) :
    formula e = ∏ a ∈ C, formula (blockSupports e (B a) (T a)) := by
  rw [← rootSum_components C e B T he hB hT, hBC, hTC, rootSum_two]

end Quantum3SAT
