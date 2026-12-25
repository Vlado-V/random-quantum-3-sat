/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherPerturbLocal
public import Quantum3SAT.PerturbImplicit

/-! # Simultaneous variation of assigned factors

Several clauses can be assigned to the same site. At each site the directions
dual to the assigned forms give independent affine parameters. Consequently
the selected factor of clause `i` evaluates to `t i` throughout the chart.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype I]

private theorem pair_affine {d : ℕ} (g z : Fin d → ℂ) (t : I → ℂ)
    (u : I → Fin d → ℂ) :
    pair g (fun b => z b + ∑ j, t j * u j b) =
      pair g z + ∑ j, t j * pair g (u j) := by
  simp only [pair, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun b _ => mul_left_comm _ _ _

variable [Fintype V] [DecidableEq V] {q : V → ℕ}
    {e : I → Finset V} {f : I → Factors q} {z : Factors q} {a : I → V}

private theorem exists_chart (hz : Clean e f a z)
    (hdir : ∀ i, ∃ u : Fin (q (a i)) → ℂ, pair (f i (a i)) u = 1 ∧
      ∀ j, a j = a i → j ≠ i → pair (f j (a i)) u = 0) :
    ∃ W : (I → ℂ) → Factors q, ContDiff ℂ 1 W ∧ W 0 = z ∧
      ∀ t i, pair (f i (a i)) (W t (a i)) = t i := by
  choose u hu using hdir
  let d : I → Factors q := fun j => Function.update 0 (a j) (u j)
  let W : (I → ℂ) → Factors q := fun t v b => z v b + ∑ j, t j * d j v b
  refine ⟨W, ?_, ?_, ?_⟩
  · unfold W
    fun_prop
  · funext v b
    simp [W]
  · intro t i
    have hzero : pair (f i (a i)) (z (a i)) = 0 := (hz.2.2 i (a i) (hz.2.1 i)).2 rfl
    unfold W
    rw [pair_affine _ _ _ (fun j => d j (a i)), hzero, zero_add,
      sum_eq_single_of_mem i (mem_univ i)]
    · rw [show d i (a i) = u i from Function.update_self _ _ _, (hu i).1, mul_one]
    intro j _ hji
    apply mul_eq_zero_of_right
    by_cases h : a i = a j
    · rw [h, show d j (a j) = u j from Function.update_self _ _ _]
      exact (hu j).2 i h hji.symm
    · simp [d, Function.update_of_ne h, pair]

/-- Given local dual directions the product equations can be continued
to nearby coefficients, including coefficients of nonproduct clauses. -/
theorem solution_branch_of_directions (ha : Assignment q e a) (hz : Clean e f a z)
    (hdir : ∀ i, ∃ u : Fin (q (a i)) → ℂ, pair (f i (a i)) u = 1 ∧
      ∀ j, a j = a i → j ≠ i → pair (f j (a i)) u = 0) :
    ∃ Z : (I → Vec q) → Factors q, ContinuousAt Z (prodRows e f) ∧
    Z (prodRows e f) = z ∧ ∀ᶠ c in 𝓝 (prodRows e f), pureState (Z c) ∈ solution e (rows q e c) := by
  obtain ⟨W, hW, hW₀, hcoord⟩ := exists_chart hz hdir
  have hp (v : V) : 0 < q v := Nat.zero_lt_of_lt (ha.2 v)
  let F : (I → Vec q) × (I → ℂ) → I → ℂ :=
    fun p i => localEval hp (e i) (p.1 i) (W p.2)
  let H : (I → ℂ) → I → ℂ :=
    fun t i => ∏ v ∈ (e i).erase (a i), pair (f i v) (W t v)
  have hF : ContDiff ℂ 1 F := by
    unfold F localEval
    fun_prop
  have hH : ContDiff ℂ 1 H := by
    unfold H pair
    fun_prop
  have hne (i : I) : H 0 i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    rw [hW₀]
    exact mt (hz.2.2 i v hv).mp hne.symm
  have hcentral (t : I → ℂ) (i : I) : F (prodRows e f, t) i = t i * H t i := by
    unfold F H
    rw [localEval_prodRows, ← mul_prod_erase _ _ (ha.1 i), hcoord t i]
  obtain ⟨T, hc, ht₀, hsol⟩ := implicit_of_factored hF hH hne hcentral
  refine ⟨W ∘ T, hW.continuous.continuousAt.comp hc, by rw [Function.comp_apply, ht₀, hW₀], ?_⟩
  filter_upwards [hsol] with c h
  refine mem_solution.mpr fun i y => ?_
  have hi : localEval hp (e i) (c i) ((W ∘ T) c) = 0 := congrFun h i
  rw [sum_lifted_rows_pure hp, hi, zero_mul]

end Quantum3SAT.LocalDim
