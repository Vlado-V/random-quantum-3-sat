/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs
public import Mathlib.Data.Fintype.Perm

/-! # From endpoint throws to independent unordered pairs

Each list of unordered pairs lifts to exactly two orderings per row.
The resulting injection into unrestricted endpoint draws preserves every
event depending on the support list. Its image has positive relative size
uniformly for all lengths up to the number of vertices.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace PairCondition
variable {n m : ℕ}

abbrev Samples (n m : ℕ) := Mixture n (fun _ : Fin m => 2)
abbrev Orders (m : ℕ) := Fin m → Equiv.Perm (Fin 2)

def listPair (t : SizedEdge n 2) : Fin 2 ≃ t.val := (equivFinOfCardEq t.property).symm

def order (t : Samples n m) (σ : Orders m) : PairDraw n m :=
  fun i j => (listPair (t i) (σ i j)).val

theorem support_order (t : Samples n m) (σ : Orders m) :
    pairEnds (order t σ) = mixSupports t := by
  funext i
  ext v
  simp only [pairEnds, mixSupports, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact (listPair (t i) (σ i j)).property
  · intro hv
    obtain ⟨j,hj⟩ := ((σ i).trans (listPair (t i))).surjective ⟨v,hv⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem order_inj {t u : Samples n m} {σ τ : Orders m}
    (h : order t σ = order u τ) : t = u ∧ σ = τ := by
  have he := congrArg pairEnds h
  rw [support_order, support_order] at he
  have ht : t = u := funext fun i => Subtype.ext (congrFun he i)
  subst u
  refine ⟨rfl, funext fun i => Equiv.ext fun j => ?_⟩
  exact (listPair (t i)).injective (Subtype.ext (congrFun (congrFun h i) j))

theorem ordered_count (P : (Fin m → Finset (Fin n)) → Prop) :
    Fintype.card {w : Samples n m // P (mixSupports w)} * Fintype.card (Orders m) ≤
      Fintype.card {w : PairDraw n m // P (pairEnds w)} := by
  let f : {w : Samples n m // P (mixSupports w)} × Orders m →
      {w : PairDraw n m // P (pairEnds w)} :=
    fun z => ⟨order z.1.val z.2, by rw [support_order]; exact z.1.property⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : order a.1.val a.2 = order b.1.val b.2 := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (order_inj he).1) (order_inj he).2
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective f hf

theorem relative_size (hn : 2 ≤ n) (hm : m ≤ n) :
    1 / 10 ≤ (Fintype.card (Samples n m) : ℝ) * Fintype.card (Orders m) /
      Fintype.card (PairDraw n m) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have he : 2 * (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) := by
    have hc := congrArg (fun k : ℕ => (k : ℝ)) (MixtureBound.pairs_twice n)
    simpa [Nat.cast_sub (show 1 ≤ n by omega)] using hc
  have hrow : Real.exp (-(2 * (1 / (n : ℝ)))) ≤ (n.choose 2 : ℝ) * 2 / (n : ℝ)^2 := by
    have hsmall : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
    refine (MixtureBound.two_exp (by positivity) hsmall).trans ?_
    rw [mul_comm (n.choose 2 : ℝ), he]
    field_simp
    exact le_rfl
  calc
    _ ≤ Real.exp (-2) := by
      rw [one_div, Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have hx := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
      rw [← Real.exp_nat_mul] at hx
      norm_num at hx
      linarith
    _ ≤ Real.exp ((m : ℝ) * (-(2 * (1 / (n : ℝ))))) := by
      rw [Real.exp_le_exp]
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
      field_simp
      linarith
    _ ≤ ((n.choose 2 : ℝ) * 2 / (n : ℝ)^2)^m := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hrow m
    _ = _ := by
      change _ = (Fintype.card (Fin m → SizedEdge n 2) : ℝ) * Fintype.card (Orders m) /
        Fintype.card (PairDraw n m)
      simp only [Orders, PairDraw, Fintype.card_fun, Fintype.card_fin, MixtureBound.sized_card,
        Fintype.card_perm, show Nat.factorial 2 = 2 by decide, Nat.cast_pow, Nat.cast_ofNat,
        div_pow, mul_pow]

end PairCondition
open PairCondition

theorem pr_pair_iid_condition {n m : ℕ} (hn : 1000 ≤ n) (hm : m ≤ n)
    (P : (Fin m → Finset (Fin n)) → Prop) :
    pr (fun w : Samples n m => P (mixSupports w)) ≤
      10 * pr (fun w : PairDraw n m => P (pairEnds w)) := by
  have hn' : NeZero n := ⟨by omega⟩
  have : Nonempty (Samples n m) :=
    MixtureBound.sized_nonempty (d := fun _ : Fin m => 2) hn (fun _ => by omega)
  have hc := relative_size (show 2 ≤ n by omega) hm
  have ha : (0 : ℝ) < Fintype.card (Samples n m) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card (PairDraw n m) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ (by norm_num) hb, one_mul] at hc
  rw [pr_eq_card, pr_eq_card, ← mul_div_assoc, div_le_div_iff₀ ha hb]
  let A := (Fintype.card {w : Samples n m // P (mixSupports w)} : ℝ)
  let B := (Fintype.card {w : PairDraw n m // P (pairEnds w)} : ℝ)
  have he : A * Fintype.card (Orders m) ≤ B := by
    dsimp only [A, B]
    exact_mod_cast ordered_count P
  calc
    A * Fintype.card (PairDraw n m) ≤
        A * ((Fintype.card (Samples n m) : ℝ) * Fintype.card (Orders m) * 10) :=
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = 10 * (A * Fintype.card (Orders m)) * Fintype.card (Samples n m) := by ring
    _ ≤ 10 * B * Fintype.card (Samples n m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) ha.le

end
end Quantum3SAT
