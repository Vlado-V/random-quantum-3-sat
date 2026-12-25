/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# Cancellation of the formula when no capacitated assignment exists

Each site contributes `q v - 1` linear factors. Expand each factor
by choosing either its constant term or one incident clause.
If these choices cover all clauses, assigning each clause to one
of its chosen slots respects every site capacity. Otherwise a missing
clause supplies a sign-reversing pairing on subsets of clauses.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {V I : Type} {q : V → ℕ} {e : I → Finset V}

private abbrev Slot (q : V → ℕ) := Σ v, Fin (q v - 1)

variable [DecidableEq V] [DecidableEq I]

private def term (q : V → ℕ) (e : I → Finset V) (F : Finset I)
    (s : Slot q) : Option I → ℚ
  | none => (q s.1 : ℚ) - (s.2.val : ℚ)
  | some i => -(if i ∈ F ∧ s.1 ∈ e i then 1 else 0)

variable [Fintype I]

private theorem sum_term (q : V → ℕ) (e : I → Finset V) (F : Finset I) (s : Slot q) :
    (∑ i, term q e F s i) = (q s.1 : ℚ) - deg e F s.1 - s.2.val := by
  have h : (univ.filter fun i => i ∈ F ∧ s.1 ∈ e i) = F.filter (fun i => s.1 ∈ e i) := by
    ext
    simp
  rw [Fintype.sum_option]
  simp only [term, sum_neg_distrib, sum_boole, h, deg]
  ring

variable [Fintype V]

private theorem expand_weight (q : V → ℕ) (e : I → Finset V) (F : Finset I) :
    (∏ v, siteWeight (q v) (deg e F v)) =
      (∑ c : Slot q → Option I, ∏ s : Slot q, term q e F s (c s)) /
        ∏ v, ((q v - 1).factorial : ℚ) := by
  unfold siteWeight
  rw [prod_div_distrib, ← Fintype.prod_sum (κ := fun _ => Option I) (term q e F),
    Fintype.prod_sigma]
  congr 1
  refine prod_congr rfl fun v _ => ?_
  rw [Finset.prod_range]
  exact prod_congr rfl (fun i _ => (sum_term q e F ⟨v, i⟩).symm)

private theorem missing_clause (hq : Good q) (h : ¬ CapSDR q e) (c : Slot q → Option I) :
    ∃ i, ∀ s : Slot q, c s = some i → s.1 ∉ e i := by
  by_contra! hmiss
  choose a ha he using hmiss
  have hinj : Function.Injective a := fun i j hij =>
    Option.some.inj ((ha i).symm.trans ((congrArg c hij).trans (ha j)))
  refine h ⟨fun i => (a i).1, he, fun v => ?_⟩
  let T := univ.filter (fun i => (a i).1 = v)
  let U := (univ : Finset (Fin (q v - 1))).image (fun k => (⟨v, k⟩ : Slot q))
  have hsub : T.image a ⊆ U := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hv : (a i).1 = v := (mem_filter.mp hi).2
    cases hx : a i with
    | mk w k =>
      rw [hx] at hv
      change w = v at hv
      subst w
      exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
  calc
    T.card = (T.image a).card := (card_image_of_injective _ hinj).symm
    _ ≤ U.card := card_le_card hsub
    _ ≤ (univ : Finset (Fin (q v - 1))).card := card_image_le
    _ < q v := by rw [card_univ, Fintype.card_fin]; have := hq v; omega

private theorem cancel_missing (c : Slot q → Option I) {i : I}
    (hi : ∀ s : Slot q, c s = some i → s.1 ∉ e i) :
    (∑ F : Finset I, (-1:ℚ) ^ F.card * ∏ s, term q e F s (c s)) = 0 := by
  have hprod (F : Finset I) :
      (∏ s, term q e (insert i F) s (c s)) = ∏ s, term q e F s (c s) := by
    apply prod_congr rfl
    intro s _
    cases hs : c s with
    | none => rfl
    | some j =>
      by_cases hj : j = i
      · subst j
        simp [term, hi s hs]
      · simp [term, hj]
  rw [← powerset_univ, ← insert_erase (mem_univ i),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_eq_zero
  intro F hF
  have hnot : i ∉ F := fun hmem => notMem_erase i univ (mem_powerset.mp hF hmem)
  rw [hprod, card_insert_of_notMem hnot, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

/-- The alternating dimension formula vanishes whenever the incidence relation
has no assignment respecting the capacities `q v - 1`. -/
theorem formula_eq_zero_of_not_capSDR (hq : Good q) (h : ¬ CapSDR q e) :
    formula q e = 0 := by
  unfold formula
  simp_rw [expand_weight, div_eq_mul_inv, ← mul_assoc, mul_sum]
  rw [← sum_mul, sum_comm]
  apply mul_eq_zero_of_left
  refine sum_eq_zero fun c _ => ?_
  obtain ⟨i, hi⟩ := missing_clause hq h c
  exact cancel_missing c hi

end Quantum3SAT.LocalDim
