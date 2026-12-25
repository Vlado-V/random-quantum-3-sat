/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherAggregateSigns

/-! # The simplicial projection is a chain map -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
noncomputable section

variable {J I A : Type} [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  [AddCommGroup A] [Module ℂ A]

namespace Aggregate

theorem projected_sum (F G : Finset I) (x : A) :
    (∑ j ∈ Fᶜ, if G = insert j F ∧ G.card = (insert j F).card
      then signAt F j • x else 0) =
    ∑ j ∈ G, if G.erase j = F ∧ (G.erase j).card = F.card
      then signAt G j • x else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ ?_
  · ext j
    simp only [mem_filter, mem_compl]
    constructor
    · rintro ⟨hj,rfl,_⟩
      exact ⟨mem_insert_self _ _, erase_insert hj, by rw [erase_insert hj]⟩
    · rintro ⟨hj,rfl,_⟩
      exact ⟨notMem_erase _ _, (insert_erase hj).symm, by rw [insert_erase hj]⟩
  · intro j hj
    have he := (mem_filter.mp hj).2.1
    rw [← he, signAt_erase_self]

omit [Fintype J] in
theorem owner_face_sum {p : J → I} (hp : Monotone p) (F : Finset I) (T : Finset J)
    (x : A) :
    (∑ i ∈ T, if (T.erase i).image p = F ∧ (T.erase i).card = F.card
      then signAt T i • x else 0) =
    ∑ j ∈ Fᶜ, if T.image p = insert j F ∧ T.card = (insert j F).card
      then signAt F j • x else 0 := by
  by_cases hi : Set.InjOn p T
  · conv_rhs => rw [← card_image_of_injOn hi, projected_sum, sum_image hi]
    refine sum_congr rfl fun i hi' => ?_
    rw [image_erase_inj hi hi', sign_image hp hi hi', card_erase_of_mem hi',
      card_erase_of_mem (mem_image_of_mem p hi'), card_image_of_injOn hi]
  · rw [degenerate hp hi F x]
    symm
    refine sum_eq_zero fun j _ => ?_
    split
    · rename_i he
      exact (hi (card_image_iff.mp (by rw [he.1,he.2]))).elim
    · rfl

omit [Module ℂ A] in
theorem reindex (g : Finset J → J → A) :
    ∑ U : Finset J, ∑ i ∈ Uᶜ, g U i =
    ∑ T : Finset J, ∑ i ∈ T, g (T.erase i) i := by
  rw [sum_sigma', sum_sigma' (univ : Finset (Finset J)) (fun T => T)
    (fun (T : Finset J) (i : J) => g (T.erase i) i)]
  refine sum_nbij' (fun x => ⟨insert x.2 x.1,x.2⟩) (fun x => ⟨x.1.erase x.2,x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    have hi := mem_compl.mp (mem_sigma.mp hx).2
    simp [erase_insert hi]
  · intro x hx
    have hi := (mem_sigma.mp hx).2
    simp [insert_erase hi]
  · intro x hx
    have hi := mem_compl.mp (mem_sigma.mp hx).2
    simp [erase_insert hi]

omit [Fintype I] in
theorem bd_expansion (p : J → I) (c : Finset J → A) (F : Finset I) :
    aggregate p (bd c) F =
      ∑ T : Finset J, ∑ i ∈ T, if (T.erase i).image p = F ∧ (T.erase i).card = F.card
        then signAt T i • c T else 0 := by
  rw [aggregate, sum_filter]
  refine Eq.trans ?_ ((reindex (fun U i => if U.image p = F ∧ U.card = F.card
    then signAt U i • c (insert i U) else 0)).trans ?_)
  · refine sum_congr rfl fun U _ => ?_
    by_cases h : U.image p = F ∧ U.card = F.card <;> simp [bd,h]
  · refine sum_congr rfl fun T _ => sum_congr rfl fun i hi => ?_
    rw [signAt_erase_self, insert_erase hi]

end Aggregate

/-- Summing a chain along a monotone map, omitting the faces which collapse,
commutes with the boundary. -/
theorem aggregate_bd {p : J → I} (hp : Monotone p) (c : Finset J → A) :
    aggregate p (bd c) = bd (aggregate p c) := by
  funext F
  rw [Aggregate.bd_expansion, bd]
  simp_rw [aggregate, sum_filter, Finset.smul_sum]
  rw [sum_comm (s := Fᶜ)]
  refine sum_congr rfl fun T _ => (Aggregate.owner_face_sum hp F T (c T)).trans ?_
  refine sum_congr rfl fun j _ => ?_
  split <;> simp only [smul_zero]

end
end Quantum3SAT.LocalDim
