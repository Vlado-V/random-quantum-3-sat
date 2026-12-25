/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbBasic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounded differences on a finite product

Split off the first coordinate and center each remaining slice at its
own mean. The slice means lie in an interval of length one, so their
variance contributes at most one quarter.
-/

@[expose] public section
open Finset
open scoped BigOperators
namespace Quantum3SAT

variable {A : Type} [Fintype A] {m : ℕ}

private theorem cons_expect (f : (Fin (m+1) → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : A, 𝔼 t : Fin m → A, f (Fin.cons a t) := by
  let e : A × (Fin m → A) ≃ (Fin (m+1) → A) := Fin.consEquiv (fun _ => A)
  rw [← Fintype.expect_equiv e (fun p => f (Fin.cons p.1 p.2)) f (fun p => rfl),
    ← univ_product_univ, expect_product]

variable [Nonempty A]

private theorem expect_center (f : A → ℝ) (c : ℝ) :
    (𝔼 x, (f x - c)^2) = (𝔼 x, (f x - 𝔼 y, f y)^2) + ((𝔼 y, f y) - c)^2 := by
  let μ := 𝔼 y, f y
  have he (x : A) : (f x - c)^2 = (f x - μ)^2 + 2 * (μ-c) * (f x - μ) + (μ-c)^2 := by
    ring
  simp_rw [he]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect,
    expect_sub_distrib, Fintype.expect_const, Fintype.expect_const]
  change (𝔼 x, (f x - μ)^2) + 2 * (μ-c) * (μ-μ) + (μ-c)^2 = _
  rw [sub_self, mul_zero, add_zero]

private theorem short_interval_variance (f : A → ℝ) (hf : ∀ x y, |f x - f y| ≤ 1) :
    (𝔼 x, (f x - 𝔼 y, f y)^2) ≤ 1/4 := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
  have hb : (𝔼 y, (f y - (f x + 1/2)) ^ 2) ≤ 1/4 := by
    refine expect_le univ_nonempty fun y hy => ?_
    have hlo := hx y hy
    have hhi := (abs_le.mp (hf y x)).2
    have hsq : (f y - (f x + 1/2))^2 ≤ (1/2 : ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  rw [expect_center] at hb
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hb

omit [Fintype A] [Nonempty A] in
private theorem tail_lipschitz (f : (Fin (m+1) → A) → ℝ)
    (hf : ∀ (x y : Fin (m+1) → A) (i : Fin (m+1)),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    (a : A) (x y : Fin m → A) (i : Fin m) (he : ∀ j, j ≠ i → x j = y j) :
    |f (Fin.cons a x) - f (Fin.cons a y)| ≤ 1 := by
  apply hf _ _ i.succ
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ k =>
    intro hk
    simpa only [Fin.cons_succ] using he k (fun h => hk (congrArg Fin.succ h))

private theorem head_lipschitz (f : (Fin (m+1) → A) → ℝ)
    (hf : ∀ (x y : Fin (m+1) → A) (i : Fin (m+1)),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    (a b : A) :
    |(𝔼 t : Fin m → A, f (Fin.cons a t)) - 𝔼 t : Fin m → A, f (Fin.cons b t)| ≤ 1 := by
  rw [← expect_sub_distrib]
  refine le_trans (abs_expect_le _ _) (expect_le univ_nonempty fun t _ => ?_)
  apply hf _ _ 0
  intro j
  cases j using Fin.cases <;> simp

/-- A unit change bound in each of `m` independent coordinates gives
variance at most `m/4` under the uniform law. -/
theorem variance_le_quarter_of_lipschitz (f : (Fin m → A) → ℝ)
    (hf : ∀ (x y : Fin m → A) (i : Fin m), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) :
    (𝔼 w, (f w - 𝔼 v, f v)^2) ≤ (m : ℝ) / 4 := by
  induction m with
  | zero =>
    have he (w : Fin 0 → A) : f w = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    have hm : (𝔼 v, f v) = f Fin.elim0 :=
      (expect_congr rfl (fun v _ => he v)).trans (Fintype.expect_const _)
    rw [hm]
    refine expect_le univ_nonempty fun w _ => ?_
    simp [he w]
  | succ m ih =>
    let g (a : A) (t : Fin m → A) := f (Fin.cons a t)
    let μ (a : A) := 𝔼 t, g a t
    have hμ : (𝔼 v, f v) = 𝔼 a, μ a := cons_expect f
    have hvar := short_interval_variance μ (head_lipschitz f hf)
    rw [hμ, cons_expect, Nat.cast_succ]
    calc
      _ ≤ 𝔼 a, ((m : ℝ) / 4 + (μ a - 𝔼 b, μ b)^2) := by
        refine expect_le_expect fun a _ => ?_
        change (𝔼 t, (g a t - 𝔼 b, μ b)^2) ≤ _
        rw [expect_center]
        exact add_le_add_left (ih (g a) (tail_lipschitz f hf a)) _
      _ ≤ ((m : ℝ) + 1) / 4 := by
        rw [expect_add_distrib, Fintype.expect_const]
        linarith

theorem variance_le_of_lipschitz (f : (Fin m → A) → ℝ)
    (hf : ∀ (x y : Fin m → A) (i : Fin m), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) :
    (𝔼 w, (f w - 𝔼 v, f v)^2) ≤ (m : ℝ) :=
  le_trans (variance_le_quarter_of_lipschitz f hf) (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Chebyshev's inequality under the uniform measure on finite tuples. -/
theorem pr_lipschitz_fluctuation (f : (Fin m → A) → ℝ)
    (hf : ∀ (x y : Fin m → A) (i : Fin m), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    pr (fun w => ε ≤ |f w - 𝔼 v, f v|) ≤ ((m : ℝ) / 4) / ε^2 := by
  have hvar := variance_le_quarter_of_lipschitz f hf
  have hp := pr_markov (fun w => (f w - 𝔼 v, f v)^2) (fun _ => sq_nonneg _) (pow_pos hε 2)
  rw [← Fintype.expect_eq_sum_div_card] at hp
  refine le_trans (pr_mono ?_) (hp.trans (div_le_div_of_nonneg_right hvar (sq_nonneg ε)))
  exact fun _ hw => sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hw)

theorem pr_lipschitz_low (f : (Fin m → A) → ℝ)
    (hf : ∀ (x y : Fin m → A) (i : Fin m), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    pr (fun w => f w ≤ (𝔼 v, f v) - ε) ≤ (m : ℝ) / ε^2 := by
  refine le_trans (pr_mono ?_) ((pr_lipschitz_fluctuation f hf hε).trans
    (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg ε)))
  intro w hw
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- Reindexing the coordinates gives the same variance bound on any finite
power, without choosing an order in the statement. -/
theorem variance_le_card_quarter {I : Type} [Fintype I] [DecidableEq I] (f : (I → A) → ℝ)
    (hf : ∀ (x y : I → A) (i : I), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) :
    (𝔼 w, (f w - 𝔼 v, f v)^2) ≤ (Fintype.card I : ℝ) / 4 := by
  classical
  let e := Fintype.equivFin I
  let reindex := e.symm.arrowCongr (Equiv.refl A)
  let g := f ∘ reindex
  have hg : ∀ (x y : Fin (Fintype.card I) → A) (i : Fin (Fintype.card I)),
      (∀ j, j ≠ i → x j = y j) → |g x - g y| ≤ 1 := by
    intro x y i he
    refine hf _ _ (e.symm i) (fun j hj => he (e j) ?_)
    exact fun h => hj (e.eq_symm_apply.mpr h)
  have hm : (𝔼 v, g v) = 𝔼 v, f v := Fintype.expect_equiv reindex g f fun _ => rfl
  have hv := variance_le_quarter_of_lipschitz g hg
  rw [hm] at hv
  exact le_trans (le_of_eq (Fintype.expect_equiv reindex
    (fun w => (g w - 𝔼 v, f v)^2) (fun w => (f w - 𝔼 v, f v)^2) (fun _ => rfl)).symm) hv

end Quantum3SAT
