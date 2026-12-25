/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairLocalDefs
public import Quantum3SAT.ProbProduct

/-!
# Restricting the rows of a pair allocation

Only rows meeting a given set of sites can affect its tree-component
criterion. Uniformly sampled rows outside a specified index set miss the
sites independently of the sample on that index set.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT.PairLocal

variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq V]

private theorem touching_pull_card (e : I → Finset V) {S : Finset V}
    {φ : J → I} (hi : Function.Injective φ)
    (ht : ∀ i ∈ touching e S, ∃ j, φ j = i) (X : Finset V) (hx : X ⊆ S) :
    (touching (fun j => e (φ j)) X).card = (touching e X).card := by
  apply card_bij (fun j _ => φ j)
  · intro j hj
    simpa [touching] using hj
  · exact fun _ _ _ _ h => hi h
  · intro i h
    have hi' : i ∈ touching e S := by
      simp only [touching, mem_filter, mem_univ, true_and] at h ⊢
      exact fun he => h (he.mono_right hx)
    obtain ⟨j,rfl⟩ := ht i hi'
    exact ⟨j, by simpa [touching] using h, rfl⟩

theorem treePart_pull_iff (e : I → Finset V) {S : Finset V}
    {φ : J → I} (hi : Function.Injective φ)
    (ht : ∀ i ∈ touching e S, ∃ j, φ j = i) :
    TreePart (fun j => e (φ j)) S ↔ TreePart e S := by
  unfold TreePart
  rw [touching_pull_card e hi ht S Subset.rfl]
  apply and_congr_right
  intro _
  exact forall_congr' fun X => forall_congr' fun hx => by
    rw [touching_pull_card e hi ht X hx.1]

variable {n m t : ℕ}

theorem pr_treePart_reindex [DecidableEq I] (hcard : Fintype.card I = t)
    (S : Finset (Fin n)) :
    pr (fun w : I → Fin 2 → Fin n => TreePart (pairEnds w) S) =
      pr (fun w : PairDraw n t => TreePart (pairEnds w) S) := by
  let e := Fintype.equivFinOfCardEq hcard
  rw [← pr_equiv (e.arrowCongr (Equiv.refl (Fin 2 → Fin n)))
    (fun w : PairDraw n t => TreePart (pairEnds w) S)]
  refine pr_congr fun w => ?_
  exact (treePart_pull_iff (pairEnds w) e.symm.injective (fun i _ => e.symm.surjective i)).symm

theorem touching_subset_iff (w : PairDraw n m) (T : Finset (Fin m)) (S : Finset (Fin n)) :
    touching (pairEnds w) S ⊆ T ↔ ∀ i : {i : Fin m // i ∉ T}, ∀ j, w i.val j ∉ S := by
  constructor
  · intro h i j hj
    apply i.property
    refine h (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    exact fun hd => (disjoint_left.mp hd (mem_image_of_mem _ (mem_univ j))) hj
  · intro ihi i hi
    by_contra h
    apply (mem_filter.mp hi).2
    refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ihi ⟨i,h⟩ j

private theorem pr_pair_and {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    pr (fun x : A × B => P x.1 ∧ Q x.2) = pr P * pr Q := by
  rw [pr_eq_sum, pr_eq_sum, pr_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_mul_div_comm, sum_mul]
  refine congrArg (· / ((Fintype.card A : ℝ) * Fintype.card B)) (sum_congr rfl fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hp : P a <;> simp [hp]

private theorem pr_avoid (hn : 0 < n) (T : Finset (Fin m)) (S : Finset (Fin n)) :
    pr (fun w : {i : Fin m // i ∉ T} → Fin 2 → Fin n => ∀ i j, w i j ∉ S) =
      (1 - (S.card : ℝ)/n)^(2*(m-T.card)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hs : pr (fun x : Fin n => x ∉ S) = 1 - (S.card : ℝ)/n := by
    rw [pr_not (fun x : Fin n => x ∈ S), pr_eq_card_filter, filter_mem_eq_inter, univ_inter,
      Fintype.card_fin]
  have ht : Fintype.card {i : Fin m // i ∉ T} = m - T.card := by
    simp
  rw [pr_pi (fun (_ : {i : Fin m // i ∉ T}) (u : Fin 2 → Fin n) => ∀ j, u j ∉ S)]
  simp only [pr_pi (fun (_ : Fin 2) (x : Fin n) => x ∉ S), hs, prod_const, card_univ, ht,
    Fintype.card_fin, pow_mul]

theorem pr_treePart_subset (hn : 0 < n) (S : Finset (Fin n)) (T : Finset (Fin m))
    (hT : T.card = t) :
    pr (fun w : PairDraw n m => TreePart (pairEnds w) S ∧ touching (pairEnds w) S ⊆ T) =
      pr (fun w : PairDraw n t => TreePart (pairEnds w) S) *
        (1 - (S.card : ℝ)/n)^(2*(m-t)) := by
  let P := fun w : T → Fin 2 → Fin n => TreePart (pairEnds w) S
  let Q := fun w : {i : Fin m // i ∉ T} → Fin 2 → Fin n => ∀ i j, w i j ∉ S
  let E := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ T) (fun _ => Fin 2 → Fin n)
  calc
    _ = pr (fun w : PairDraw n m => P (E w).1 ∧ Q (E w).2) := by
      refine pr_congr fun w => ?_
      have hh : Q (E w).2 ↔ touching (pairEnds w) S ⊆ T := (touching_subset_iff w T S).symm
      rw [hh]
      apply and_congr_left
      intro ht
      exact (treePart_pull_iff (pairEnds w) (φ := fun i : T => i.val)
        Subtype.val_injective (fun i hi => ⟨⟨i, ht hi⟩, rfl⟩)).symm
    _ = pr P * pr Q := (pr_equiv E (fun x => P x.1 ∧ Q x.2)).trans (pr_pair_and P Q)
    _ = _ := by
      dsimp only [P, Q]
      rw [pr_treePart_reindex ((Fintype.card_coe T).trans hT), pr_avoid hn, hT]

end Quantum3SAT.PairLocal
