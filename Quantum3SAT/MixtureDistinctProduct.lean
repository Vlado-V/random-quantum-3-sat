/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob

/-! # A lower bound for distinct labels with nonidentical alphabets

At each position the new label is a uniformly sampled support of the
prescribed size. Resampling just that coordinate rules out at most one
support for each previous label.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace MixtureBound
variable {I E : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)]

private theorem resample (i : I) [Nonempty (A i)] (P : (∀ j, A j) → Prop) :
    pr P = (∑ w, pr (fun a : A i => P (Function.update w i a))) / Fintype.card (∀ j, A j) := by
  let swap : ((∀ j, A j) × A i) → ((∀ j, A j) × A i) :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hswap : Function.Involutive swap := by
    intro z
    simp [swap, Function.update_idem, Function.update_eq_self]
  let f (z : (∀ j, A j) × A i) := if P z.1 then (1 : ℝ) else 0
  have h := Equiv.sum_comp (hswap.toPerm swap) f
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, f, swap] at h
  change (∑ w, ∑ a : A i, if P (Function.update w i a) then (1 : ℝ) else 0) =
    ∑ w, ∑ _ : A i, if P w then (1 : ℝ) else 0 at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  simp_rw [pr_eq_sum, ← Finset.sum_div]
  rw [h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [Fintype I] [DecidableEq I] in
private theorem avoid (S : Finset I) (label : ∀ i, A i → E)
    (hinj : ∀ i, Function.Injective (label i)) (i : I) [Nonempty (A i)] (w : ∀ j, A j) :
    1 - S.card / (Fintype.card (A i) : ℝ) ≤
      pr (fun a : A i => label i a ∉ S.image (fun j => label j (w j))) := by
  rw [pr_not, sub_le_sub_iff_left, pr_eq_card_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine le_trans ?_ (card_image_le (s := S) (f := fun j => label j (w j)))
  exact card_le_card_of_injOn (label i) (fun _ ha => (mem_filter.mp ha).2)
    (hinj i).injOn

omit [Fintype I] [∀ i, Fintype (A i)] in
private theorem injOn_update (label : ∀ i, A i → E)
    {S : Finset I} {i : I} (hi : i ∉ S) (w : ∀ j, A j)
    (hw : Set.InjOn (fun j => label j (w j)) S) (a : A i)
    (ha : label i a ∉ S.image (fun j => label j (w j))) :
    Set.InjOn (fun j => label j (Function.update w i a j)) (insert i S : Finset I) := by
  have hne (j : I) (hj : j ∈ S) : j ≠ i := fun h => hi (h ▸ hj)
  rw [coe_insert, Set.injOn_insert (show i ∉ (S : Set I) from hi)]
  constructor
  · intro j hj k hk h
    simp only [Function.update_of_ne (hne j hj), Function.update_of_ne (hne k hk)] at h
    exact hw hj hk h
  · rintro ⟨j,hj,h⟩
    simp only [Function.update_self, Function.update_of_ne (hne j hj)] at h
    exact ha (mem_image.mpr ⟨j,hj,h⟩)

private theorem step (label : ∀ i, A i → E)
    (hinj : ∀ i, Function.Injective (label i))
    {S : Finset I} {i : I} (hi : i ∉ S) [Nonempty (A i)] :
    (1 - S.card / (Fintype.card (A i) : ℝ)) *
      pr (fun w : ∀ j, A j => Set.InjOn (fun j => label j (w j)) S) ≤
    pr (fun w : ∀ j, A j => Set.InjOn (fun j => label j (w j)) (insert i S : Finset I)) := by
  rw [resample i (fun w : ∀ j, A j =>
    Set.InjOn (fun j => label j (w j)) (insert i S : Finset I)), pr_eq_sum, ← mul_div_assoc,
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun w _ => ?_
  split
  · rename_i hw
    rw [mul_one]
    exact (avoid S label hinj i w).trans (pr_mono (injOn_update label hi w hw))
  · rw [mul_zero]
    exact pr_nonneg _

theorem prob_product (label : ∀ i, A i → E)
    (hinj : ∀ i, Function.Injective (label i))
    {B : ℕ} (hpos : 0 < B) (hB : ∀ i, B ≤ Fintype.card (A i))
    (hI : Fintype.card I ≤ B) :
    (∏ j ∈ range (Fintype.card I), (1 - (j : ℝ) / B)) ≤
      pr (fun w : ∀ j, A j => Function.Injective (fun j => label j (w j))) := by
  have hn : ∀ i, Nonempty (A i) := fun i => Fintype.card_pos_iff.mp (hpos.trans_le (hB i))
  suffices ∀ S : Finset I, (∏ j ∈ range S.card, (1 - (j : ℝ) / B)) ≤
      pr (fun w : ∀ j, A j => Set.InjOn (fun j => label j (w j)) S) by
    simpa only [card_univ, coe_univ, Set.injOn_univ] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, prod_range_succ, mul_comm]
    have h₁ : (0 : ℝ) < B := Nat.cast_pos.mpr hpos
    have h₂ : (S.card : ℝ) ≤ B := Nat.cast_le.mpr ((card_le_univ S).trans hI)
    have h₃ : (B : ℝ) ≤ Fintype.card (A i) := Nat.cast_le.mpr (hB i)
    refine le_trans ?_ (step label hinj hi)
    have hnon : 0 ≤ 1 - (S.card : ℝ) / B := sub_nonneg.mpr ((div_le_one h₁).mpr h₂)
    exact (mul_le_mul_of_nonneg_left ih hnon).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h₁ h₃) 1) (pr_nonneg _))

end MixtureBound

end
end Quantum3SAT
