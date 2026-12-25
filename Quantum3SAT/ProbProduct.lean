/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbBasic

/-!
# Independent uniform labels

Uniform maps from a finite label set have the product law, including on
every selected subset of labels. In particular, two specified distinct
labels agree with probability at most the reciprocal alphabet size.
-/

@[expose] public section

open Finset Filter Topology
namespace Quantum3SAT

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

theorem pr_pi_product (f : I → Ω → ℝ) :
    (∑ w : I → Ω, ∏ i, f i (w i)) / (Fintype.card (I → Ω) : ℝ) =
    ∏ i, ((∑ a : Ω, f i a) / (Fintype.card Ω : ℝ)) := by
  rw [← Fintype.prod_sum (κ := fun _ : I => Ω) f, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

theorem pr_pi_prod (I : Type) [Fintype I] [DecidableEq I] (f : Ω → ℝ) :
    (∑ w : I → Ω, ∏ i, f (w i)) / (Fintype.card (I → Ω) : ℝ) =
      ((∑ w : Ω, f w) / (Fintype.card Ω : ℝ)) ^ Fintype.card I := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    (pr_pi_product (fun _ : I => f))

theorem pr_fin_prod (m : ℕ) (f : Ω → ℝ) :
    (∑ w : Fin m → Ω, ∏ i, f (w i)) / (Fintype.card (Fin m → Ω) : ℝ) =
      ((∑ w : Ω, f w) / (Fintype.card Ω : ℝ)) ^ m := by
  simpa only [Fintype.card_fin] using pr_pi_prod (Fin m) f

theorem pr_pi (P : I → Ω → Prop) :
    pr (fun w : I → Ω => ∀ i, P i (w i)) = ∏ i, pr (P i) := by
  classical
  simp_rw [pr_eq_sum]
  simpa only [Finset.prod_boole, Finset.mem_univ, forall_true_left] using
    (pr_pi_product (fun i a => if P i a then (1 : ℝ) else 0))

theorem pr_all_mem [Nonempty Ω] (s : Finset I) (P : I → Ω → Prop) :
    pr (fun w : I → Ω => ∀ i ∈ s, P i (w i)) = ∏ i ∈ s, pr (P i) := by
  change pr (fun w : I → Ω => ∀ i, (fun i a => i ∈ s → P i a) i (w i)) = _
  rw [pr_pi (fun i a => i ∈ s → P i a)]
  have he (i : I) : pr (fun a => i ∈ s → P i a) = if i ∈ s then pr (P i) else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp

theorem pr_forall_mem [Nonempty Ω] (s : Finset I) (P : Ω → Prop) :
    pr (fun w : I → Ω => ∀ i ∈ s, P (w i)) = pr P ^ s.card := by
  simpa only [Finset.prod_const] using pr_all_mem s (fun _ => P)

theorem pr_coord [Nonempty Ω] (i : I) (P : Ω → Prop) :
    pr (fun w : I → Ω => P (w i)) = pr P := by
  simpa using pr_forall_mem {i} P

theorem pr_eq_value (a : Ω) :
    pr (fun b => b = a) = 1 / (Fintype.card Ω : ℝ) := by
  classical
  simp [pr_eq_sum]

theorem pr_pair_eq_le (Ω : Type) [Fintype Ω] (i j : I) :
    pr (fun w : I → Ω => i ≠ j ∧ w i = w j) ≤ 1 / (Fintype.card Ω : ℝ) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have hz : pr (fun w : I → Ω => i ≠ j ∧ w i = w j) = 0 :=
      (pr_eq_zero_iff _).mpr (fun w => isEmptyElim (w i))
    rw [hz]
    positivity
  by_cases hij : i = j
  · simp [hij]
  let E (a : Ω) (w : I → Ω) := ∀ l ∈ ({i, j} : Finset I), w l = a
  have he (a : Ω) : pr (E a) = (1 / (Fintype.card Ω : ℝ)) ^ 2 := by
    rw [← pr_eq_value a]
    simpa [E, hij] using pr_forall_mem {i, j} (fun b => b = a)
  calc
    _ ≤ pr (fun w => ∃ a, E a w) := by
      apply pr_mono
      intro w hw
      exact ⟨w j, by simp [E, hw.2]⟩
    _ ≤ ∑ a, pr (E a) := pr_exists_le E
    _ = 1 / (Fintype.card Ω : ℝ) := by
      have h : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

theorem pr_not_injective_le (I Ω : Type) [Fintype I] [DecidableEq I] [Fintype Ω] :
    pr (fun w : I → Ω => ¬Function.Injective w) ≤
      (Fintype.card I : ℝ)^2 / Fintype.card Ω := by
  let E (i j : I) (w : I → Ω) := i ≠ j ∧ w i = w j
  calc
    _ ≤ pr (fun w => ∃ i, ∃ j, E i j w) := by
      apply pr_mono
      intro w hw
      by_contra h
      exact hw fun i j he => by_contradiction fun h' => h ⟨i, j, h', he⟩
    _ ≤ ∑ i, pr (fun w => ∃ j, E i j w) := pr_exists_le _
    _ ≤ ∑ _i : I, ∑ _j : I, (1 : ℝ) / Fintype.card Ω := by
      exact Finset.sum_le_sum fun i _ => (pr_exists_le (E i)).trans
        (Finset.sum_le_sum fun j _ => pr_pair_eq_le Ω i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
      ring

end Quantum3SAT
