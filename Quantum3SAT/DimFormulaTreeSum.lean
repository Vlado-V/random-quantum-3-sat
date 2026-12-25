/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaPseudoforest
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# Local identities for the rooted forest recursion

The site weight is normally two. At a root it drops to one when the incident
parent clause is selected. We keep this weight explicit to make the effect of
attaching one new clause an integer identity with no division.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

private def siteSum (e : I → Finset V) (A : Finset I) (T : Finset V) (w : V → ℤ) : ℤ :=
  ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card * ∏ v ∈ T, (w v - (deg e S v : ℤ))

/-- The alternating sum on a rooted forest, with common root weight `q`. -/
def rootSum (e : I → Finset V) (A : Finset I) (T R : Finset V) (q : ℤ) : ℤ :=
  ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card *
    ∏ v ∈ T, ((if v ∈ R then q else 2) - (deg e S v : ℤ))

omit [DecidableEq I] in
theorem rootSum_two [Fintype I] [Fintype V] (e : I → Finset V) (R : Finset V) :
    rootSum e univ univ R 2 = formula e := by
  simp [rootSum, formula]

private theorem sum_disjoint_powersets (hd : Disjoint A B) (F : Finset I → ℤ) :
    (∑ S ∈ (A ∪ B).powerset, F S) =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, F (X ∪ Y) := by
  rw [← sum_product']
  refine sum_nbij' (fun S => (S ∩ A, S ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨X, Y⟩ h
    obtain ⟨hX, hY⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hX) (mem_powerset.mp hY))
  · intro S h
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp h)]
  · rintro ⟨X, Y⟩ h
    obtain ⟨hX, hY⟩ := mem_product.mp h
    have hXA : X ⊆ A := mem_powerset.mp hX
    have hYB : Y ⊆ B := mem_powerset.mp hY
    have hXB : X ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp (hd.mono_left hXA)
    have hYA : Y ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hYB)
    simp [union_inter_distrib_right, inter_eq_left.mpr hXA, inter_eq_left.mpr hYB, hXB, hYA]
  · intro S h
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp h)]

private theorem deg_union_left {X Y : Finset I} (hY : ∀ i ∈ Y, e i ⊆ U)
    (ht : Disjoint T U) {v : V} (hv : v ∈ T) : deg e (X ∪ Y) v = deg e X v := by
  have h0 : (Y.filter fun i => v ∈ e i) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi h => disjoint_left.mp ht hv (hY i hi h)
  rw [deg, deg, filter_union, h0, union_empty]

private theorem siteSum_union {w w₁ w₂ : V → ℤ}
    (ha : ∀ i ∈ A, e i ⊆ T) (hb : ∀ i ∈ B, e i ⊆ U)
    (hd : Disjoint A B) (ht : Disjoint T U)
    (hw₁ : ∀ v ∈ T, w v = w₁ v) (hw₂ : ∀ v ∈ U, w v = w₂ v) :
    siteSum e (A ∪ B) (T ∪ U) w = siteSum e A T w₁ * siteSum e B U w₂ := by
  unfold siteSum
  rw [sum_disjoint_powersets hd, sum_mul_sum]
  apply sum_congr rfl
  intro X hX
  apply sum_congr rfl
  intro Y hY
  have hx := mem_powerset.mp hX
  have hy := mem_powerset.mp hY
  have hxy := hd.mono hx hy
  rw [prod_union ht, card_union_of_disjoint hxy, pow_add, mul_mul_mul_comm]
  congr 1
  · apply congrArg ((-1 : ℤ) ^ X.card * ·)
    apply prod_congr rfl
    intro v hv
    rw [hw₁ v hv, deg_union_left (Y := Y) (fun i hi => hb i (hy hi)) ht hv]
  · apply congrArg ((-1 : ℤ) ^ Y.card * ·)
    apply prod_congr rfl
    intro v hv
    rw [hw₂ v hv, union_comm X Y, deg_union_left (Y := X) (fun i hi => ha i (hx hi)) ht.symm hv]

private theorem siteSum_insert (hi : i ∉ A) (T : Finset V) (w : V → ℤ) :
    siteSum e (insert i A) T w =
      siteSum e A T w - siteSum e A T (fun v => w v - if v ∈ e i then 1 else 0) := by
  unfold siteSum
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro S hs
  have hiS : i ∉ S := fun h => hi ((mem_powerset.mp hs) h)
  rw [card_insert_of_notMem hiS, pow_succ, mul_neg_one, neg_mul]
  apply congrArg Neg.neg
  apply congrArg ((-1 : ℤ) ^ S.card * ·)
  apply prod_congr rfl
  intro v _
  have hn : i ∉ S.filter (fun j => v ∈ e j) := fun h => hiS (mem_filter.mp h).1
  unfold deg
  rw [filter_insert]
  by_cases hv : v ∈ e i
  · simp only [ite_eq_left hv, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hv]

/-- Independent components multiply, for every choice of the common root weight. -/
theorem rootSum_union (ha : ∀ i ∈ A, e i ⊆ T) (hb : ∀ i ∈ B, e i ⊆ U)
    (hd : Disjoint A B) (ht : Disjoint T U) (hr : R ⊆ T) (hq : Q ⊆ U) (q : ℤ) :
    rootSum e (A ∪ B) (T ∪ U) (R ∪ Q) q =
      rootSum e A T R q * rootSum e B U Q q := by
  apply siteSum_union (w := fun v => if v ∈ R ∪ Q then q else 2)
    (w₁ := fun v => if v ∈ R then q else 2)
    (w₂ := fun v => if v ∈ Q then q else 2) ha hb hd ht
  · intro v hv
    have hn : v ∉ Q := fun h => disjoint_left.mp ht hv (hq h)
    simp [hn]
  · intro v hv
    have hn : v ∉ R := fun h => disjoint_left.mp ht (hr h) hv
    simp [hn]

/-- Splitting on whether the new clause is selected gives the two contributions
at the root. A selected clause lowers the weight at every site it touches. -/
theorem rootSum_attach (ha : ∀ i ∈ A, e i ⊆ T) (hb : ∀ i ∈ B, e i ⊆ U)
    (hd : Disjoint A B) (ht : Disjoint T U) (hr : r ∈ T) (hq : Q ⊆ U)
    (hi : i ∉ A ∪ B) (he : e i = insert r Q) (q : ℤ) :
    rootSum e (insert i (A ∪ B)) (T ∪ U) {r} q =
      rootSum e A T {r} q * rootSum e B U Q 2 -
      rootSum e A T {r} (q - 1) * rootSum e B U Q 1 := by
  let w (v : V) : ℤ := if v ∈ ({r} : Finset V) then q else 2
  change siteSum e (insert i (A ∪ B)) (T ∪ U) w = _
  rw [siteSum_insert hi]
  congr 1
  · apply siteSum_union (w₁ := w) (w₂ := fun v => if v ∈ Q then 2 else 2) ha hb hd ht
    · exact fun _ _ => rfl
    · intro v hv
      have hn : v ≠ r := fun h => disjoint_left.mp ht (h ▸ hr) hv
      simp [w, hn]
  · apply siteSum_union (w₁ := fun v => if v ∈ ({r} : Finset V) then q - 1 else 2)
      (w₂ := fun v => if v ∈ Q then 1 else 2) ha hb hd ht
    · intro v hv
      have hn : v ∉ Q := fun h => disjoint_left.mp ht hv (hq h)
      by_cases hv' : v = r <;> simp [w, he, hn, hv']
    · intro v hv
      have hn : v ≠ r := fun h => disjoint_left.mp ht (h ▸ hr) hv
      by_cases hv' : v ∈ Q <;> simp [w, he, hn, hv']

omit [DecidableEq I] in
/-- Only one factor involves the weight of a single root. Its value at zero is
therefore already determined by the values at one and two. -/
theorem rootSum_zero (e : I → Finset V) (A : Finset I) (hr : r ∈ T) :
    rootSum e A T {r} 0 = 2 * rootSum e A T {r} 1 - rootSum e A T {r} 2 := by
  unfold rootSum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  have h (q : ℤ) :
      (∏ v ∈ T, ((if v ∈ ({r} : Finset V) then q else 2) - (deg e S v : ℤ))) =
        (q - (deg e S r : ℤ)) * ∏ v ∈ T.erase r, (2 - (deg e S v : ℤ)) := by
    rw [← mul_prod_erase _ _ hr, ite_eq_left (mem_singleton_self r)]
    apply congrArg ((q - (deg e S r : ℤ)) * ·)
    apply prod_congr rfl
    intro v hv
    simp [(mem_erase.mp hv).1]
  rw [h, h, h]
  ring

end Quantum3SAT
