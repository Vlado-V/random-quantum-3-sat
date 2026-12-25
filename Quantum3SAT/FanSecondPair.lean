/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanSecondMix
public import Quantum3SAT.FanDefs
public import Quantum3SAT.FanCountBasic
public import Quantum3SAT.ProbDistinct
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The cost of a second fan

After the first three rows are exposed, a candidate second fan that shares
a row has at most three possible common pairs. Each of its fresh rows has
to contain the same pair. For a disjoint second fan the pair can be any
pair of sites, but then all three rows are fresh.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
namespace FanCount

variable {n m : ℕ} {S T : Finset (Fin m)}

theorem fanOn_piecewise (S : Finset (Fin m)) (w z : Fin m → Triple n) :
    FanOn (S.piecewise w z) S ↔ FanOn w S := by
  have hm (i : Fin m) (hi : i ∈ S) : S.piecewise w z i = w i :=
    piecewise_eq_of_mem S _ _ hi
  constructor
  · rintro ⟨P,hP,hs,hj⟩
    refine ⟨P,hP,?_,?_⟩
    · intro i hi
      simpa only [supports, hm i hi] using hs i hi
    · intro i hi j hj' e
      exact hj hi hj' ((hm i hi).trans (e.trans (hm j hj').symm))
  · rintro ⟨P,hP,hs,hj⟩
    refine ⟨P,hP,?_,?_⟩
    · intro i hi
      simpa only [supports, hm i hi] using hs i hi
    · intro i hi j hj' e
      exact hj hi hj' ((hm i hi).symm.trans (e.trans (hm j hj')))

noncomputable def pairCost (n t : ℕ) : ℝ :=
  (if t = 3 then (n:ℝ)^2 else 3) * (24 / (n:ℝ)^2)^t

theorem pairCost_nonneg (n t : ℕ) : 0 ≤ pairCost n t := by
  unfold pairCost
  split <;> positivity

theorem pr_pair_le (hn : 4 ≤ n) {P : Finset (Fin n)} (hP : P.card = 2) :
    pr (fun w : Triple n => P ⊆ w.val) ≤ 24 / (n:ℝ)^2 := by
  rw [pr_triple_pair hP]
  have hc : 0 < (n.choose 3:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hc (sq_pos_of_pos hn')]
  exact_mod_cast calc
    (n-2) * n^2 ≤ n * n^2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = n^3 := by ring
    _ ≤ 24 * n.choose 3 := cube_le_choose_three hn

theorem exists_candidate_sites (w : Fin m → Triple n) (S : Finset (Fin m)) (hT : T.card = 3) :
    ∃ B : Finset (Fin n),
      ((B.card.choose 2 : ℕ) : ℝ) ≤ (if (T \ S).card = 3 then (n:ℝ)^2 else 3) ∧
      ∀ z : Fin m → Triple n, FanOn (S.piecewise w z) T →
        ∃ P ∈ B.powersetCard 2, ∀ i ∈ T \ S, P ⊆ (z i).val := by
  have he (B : Finset (Fin n)) (z : Fin m → Triple n) (P : Finset (Fin n))
      (hP : P.card = 2) (hb : P ⊆ B)
      (hs : ∀ i ∈ T, P ⊆ supports (S.piecewise w z) i) :
      ∃ Q ∈ B.powersetCard 2, ∀ i ∈ T \ S, Q ⊆ (z i).val := by
    refine ⟨P,mem_powersetCard.mpr ⟨hb,hP⟩,fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    simpa only [supports, piecewise_eq_of_notMem _ _ _ h₂] using hs i h₁
  by_cases ht : (T \ S).card = 3
  · refine ⟨univ, ?_, ?_⟩
    · rw [ite_eq_left ht, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow n 2
    · rintro z ⟨P,hP,hs,_⟩
      exact he _ z P hP (subset_univ _) hs
  · have hc := card_sdiff_add_card_inter T S
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T ∩ S).card by omega)
    obtain ⟨hiT,hiS⟩ := mem_inter.mp hi
    refine ⟨(w i).val, ?_, ?_⟩
    · rw [ite_eq_right ht, (w i).property]
      norm_num [Nat.choose]
    · rintro z ⟨P,hP,hs,_⟩
      apply he _ z P hP _ hs
      simpa only [supports, piecewise_eq_of_mem _ _ _ hiS] using hs i hiT

theorem pr_second_le (hn : 4 ≤ n) (w : Fin m → Triple n) (S : Finset (Fin m)) (hT : T.card = 3) :
    pr (fun z => FanOn (S.piecewise w z) T) ≤ pairCost n (T \ S).card := by
  have : Nonempty (Triple n) := triple_nonempty (by omega)
  obtain ⟨B,hB,h⟩ := exists_candidate_sites w S hT
  let E (P : Finset (Fin n)) (z : Fin m → Triple n) := ∀ i ∈ T \ S, P ⊆ (z i).val
  calc
    _ ≤ pr (fun z => ∃ P ∈ B.powersetCard 2, E P z) := pr_mono h
    _ ≤ ∑ P ∈ B.powersetCard 2, pr (E P) := pr_exists_mem_le _ _
    _ ≤ ∑ _P ∈ B.powersetCard 2, (24 / (n:ℝ)^2)^(T \ S).card := by
      refine sum_le_sum fun P hP => ?_
      rw [show pr (E P) = _ from pr_forall_mem (T \ S) (fun w : Triple n => P ⊆ w.val)]
      exact pow_le_pow_left₀ (pr_nonneg _) (pr_pair_le hn (mem_powersetCard.mp hP).2) _
    _ ≤ pairCost n (T \ S).card := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, pairCost]
      exact mul_le_mul_of_nonneg_right hB (by positivity)

theorem pr_inter_le (hn : 4 ≤ n) (S : Finset (Fin m)) (hT : T.card = 3) :
    pr (fun w : Fin m → Triple n => FanOn w S ∧ FanOn w T) ≤
      pr (fun w : Fin m → Triple n => FanOn w S) * pairCost n (T \ S).card := by
  have : Nonempty (Triple n) := triple_nonempty (by omega)
  exact pr_inter_piecewise_le S (fun w => FanOn w S) (fun w => FanOn w T) _
    (fanOn_piecewise S) (fun w _ => pr_second_le hn w S hT)

end FanCount
end Quantum3SAT
