/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Surjections in the alternating dimension formula

Choosing the degree term at the sites in `T` produces an incident map from
`T` into a set of clauses `S`. Summing with alternating signs over `S` keeps
exactly the maps onto the entire set of clauses. Any one of these maps gives
a system of distinct representatives by taking a section.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

open scoped Classical

/-- The number of surjections from the chosen sites onto the clauses that
assign each site to a clause containing it. -/
noncomputable def surjectionCount (e : I → Finset V) (T : Finset V) : ℕ :=
  (univ.filter fun f : T → I => Function.Surjective f ∧ ∀ v, v.val ∈ e (f v)).card

/-- A clause omitted by `f` contributes a factor `-1 + 1` to the product. -/
private theorem alternating_image_sum {X : Type} [Fintype X] (f : X → I) :
    (∑ S : Finset I, (-1 : ℤ) ^ S.card * (if ∀ x, f x ∈ S then 1 else 0)) =
      if Function.Surjective f then (-1 : ℤ) ^ Fintype.card I else 0 := by
  calc
    _ = ∏ i : I, ((-1 : ℤ) + (if ∀ x, f x ≠ i then 1 else 0)) := by
      rw [prod_add (fun _ => (-1 : ℤ)) (fun i => if ∀ x, f x ≠ i then 1 else 0),
        powerset_univ]
      apply sum_congr rfl
      intro S _
      have heq : (∀ i ∈ univ \ S, ∀ x, f x ≠ i) ↔ ∀ x, f x ∈ S := by
        constructor
        · intro h x
          by_contra hn
          exact h _ (mem_sdiff.mpr ⟨mem_univ _, hn⟩) x rfl
        · intro h i hi x hxi
          exact (mem_sdiff.mp hi).2 (hxi ▸ h x)
      simp only [prod_const, prod_boole, heq]
    _ = _ := by
      by_cases hf : Function.Surjective f
      · rw [ite_eq_left hf]
        have hm (i : I) : ¬ ∀ x, f x ≠ i := by
          obtain ⟨x, hx⟩ := hf i
          exact fun h => h x hx
        simp [hm]
      · rw [ite_eq_right hf]
        obtain ⟨i, hi⟩ := not_forall.mp hf
        apply prod_eq_zero (mem_univ i)
        rw [ite_eq_left (show ∀ x, f x ≠ i from fun x hx => hi ⟨x, hx⟩)]
        exact neg_add_cancel _

omit [Fintype V] in
private theorem deg_product (e : I → Finset V) (S : Finset I) (T : Finset V) :
    (∏ v ∈ T, (deg e S v : ℤ)) = ∑ f : T → I,
      if (∀ v, f v ∈ S) ∧ (∀ v, v.val ∈ e (f v)) then 1 else 0 := by
  calc
    _ = ∏ v : T, ∑ i : I, if i ∈ S ∧ v.val ∈ e i then (1 : ℤ) else 0 := by
      rw [← prod_coe_sort T]
      apply prod_congr rfl
      intro v _
      rw [sum_boole, ← filter_filter]
      simp [deg]
    _ = _ := by
      rw [Fintype.prod_sum (fun (v : T) (i : I) =>
        if i ∈ S ∧ v.val ∈ e i then (1 : ℤ) else 0)]
      apply sum_congr rfl
      intro f _
      simp only [Fintype.prod_boole, forall_and]

omit [Fintype V] in
private theorem alternating_degree_sum (e : I → Finset V) (T : Finset V) :
    (∑ S : Finset I, (-1 : ℤ) ^ S.card * ∏ v ∈ T, (deg e S v : ℤ)) =
      (-1 : ℤ) ^ Fintype.card I * surjectionCount e T := by
  simp only [deg_product, mul_sum]
  rw [sum_comm, surjectionCount, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro f _
  by_cases hf : ∀ v, v.val ∈ e (f v)
  · simp only [hf, forall_true_iff, and_true]
    rw [alternating_image_sum]
    split <;> simp
  · simp only [hf, and_false, ite_false, mul_zero, sum_const_zero]

omit [Fintype I] [DecidableEq I] in
private theorem expand_sites (e : I → Finset V) (w : V → ℤ) (S : Finset I) :
    (∏ v, (w v - (deg e S v : ℤ))) =
      ∑ T : Finset V, (-1 : ℤ) ^ T.card * (∏ v ∈ univ \ T, w v) *
        ∏ v ∈ T, (deg e S v : ℤ) := by
  calc
    _ = ∏ v, (- (deg e S v : ℤ) + w v) := by
      apply prod_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [prod_add (fun v => - (deg e S v : ℤ)) w, powerset_univ]
      apply sum_congr rfl
      intro T _
      rw [prod_neg]
      ring

omit [Fintype V] in
/-- No set of fewer than `|I|` sites admits a surjection onto the clauses. -/
theorem surjectionCount_zero_of_lt (e : I → Finset V) {T : Finset V}
    (h : T.card < Fintype.card I) : surjectionCount e T = 0 := by
  apply card_filter_eq_zero_iff.mpr
  intro f _ hf
  exact h.not_ge (by simpa using Fintype.card_le_of_surjective f hf.1)

private theorem sign_product {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ a * (-1) ^ b = (-1) ^ (a - b) := by
  calc
    _ = ((-1 : ℤ) ^ (a - b) * (-1) ^ b) * (-1) ^ b := by
      rw [← pow_add _ (a - b), Nat.sub_add_cancel h]
    _ = _ := by rw [mul_assoc, ← mul_pow]; simp

/-- The same local expansion works with an arbitrary integer at each site.
This is useful when some of the clauses have already been fixed. -/
theorem weighted_surjections (e : I → Finset V) (w : V → ℤ) :
    (∑ S : Finset I, (-1 : ℤ) ^ S.card * ∏ v, (w v - (deg e S v : ℤ))) =
      ∑ T : Finset V, (-1 : ℤ) ^ (T.card - Fintype.card I) *
        (∏ v ∈ univ \ T, w v) * surjectionCount e T := by
  simp only [expand_sites, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  calc
    _ = (-1 : ℤ) ^ T.card * (∏ v ∈ univ \ T, w v) *
        (∑ S : Finset I, (-1 : ℤ) ^ S.card * ∏ v ∈ T, (deg e S v : ℤ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by
      rw [alternating_degree_sum]
      rcases lt_or_ge T.card (Fintype.card I) with h | h
      · simp [surjectionCount_zero_of_lt e h]
      · rw [← sign_product h]
        ring

/-- The alternating dimension formula as a weighted sum of incident surjections.
Terms with fewer sites than clauses vanish, so truncated subtraction is harmless. -/
theorem formula_surjections (e : I → Finset V) :
    formula e = ∑ T : Finset V, (-1 : ℤ) ^ (T.card - Fintype.card I) *
      2 ^ (Fintype.card V - T.card) * surjectionCount e T := by
  simpa only [formula, prod_const, card_sdiff, inter_univ, card_univ] using
    weighted_surjections e (fun _ => 2)

omit [Fintype V] in
/-- The image of a section consists of distinct representatives. -/
theorem surjectionCount_zero_of_not_sdr (h : ¬ SDR e) (T : Finset V) :
    surjectionCount e T = 0 := by
  apply card_filter_eq_zero_iff.mpr
  rintro f _ ⟨hf, hi⟩
  apply h
  refine ⟨fun i => (Function.surjInv hf i).val, ?_, ?_⟩
  · intro i j hij
    have heq : Function.surjInv hf i = Function.surjInv hf j := Subtype.ext hij
    simpa only [Function.surjInv_eq] using congrArg f heq
  · intro i
    simpa only [Function.surjInv_eq] using hi (Function.surjInv hf i)

/-- The alternating formula vanishes whenever no SDR exists. -/
theorem formula_zero_of_not_sdr (h : ¬ SDR e) : formula e = 0 := by
  rw [formula_surjections]
  simp [surjectionCount_zero_of_not_sdr h]

end Quantum3SAT
