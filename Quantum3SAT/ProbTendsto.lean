/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbProduct
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# High-probability events on growing finite spaces
-/

@[expose] public section

open Finset Filter Topology
namespace Quantum3SAT

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {P Q : (n : ℕ) → Ω n → Prop}

theorem pr_tendsto_zero {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, pr (P n) ≤ f n) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => pr (P n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun n => pr_nonneg (P n)) h

theorem pr_tendsto_one (h : ∀ᶠ n in atTop, pr (P n) ≤ pr (Q n))
    (hp : Tendsto (fun n => pr (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => pr (Q n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds h
    (Eventually.of_forall fun n => pr_le_one (Q n))

theorem pr_tendsto_mono (h : ∀ᶠ n in atTop, ∀ w, P n w → Q n w)
    (hp : Tendsto (fun n => pr (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => pr (Q n)) atTop (𝓝 1) :=
  pr_tendsto_one (h.mono fun _ hh => pr_mono hh) hp

theorem pr_tendsto_not (hΩ : ∀ᶠ n in atTop, Nonempty (Ω n))
    (h : Tendsto (fun n => pr (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => pr (fun w => ¬ P n w)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - pr (P n)) atTop (𝓝 1) := by
    simpa using h.const_sub 1
  exact ht.congr' (hΩ.mono fun n _ => (pr_not (P n)).symm)

theorem pr_eventually_nonempty (h : Tendsto (fun n => pr (P n)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, Nonempty (Ω n) := by
  filter_upwards [h.eventually_ne one_ne_zero] with n hn
  by_contra! hempty
  exact hn ((pr_eq_zero_iff _).mpr fun w => isEmptyElim w)

theorem pr_tendsto_and
    (hp : Tendsto (fun n => pr (P n)) atTop (𝓝 1))
    (hq : Tendsto (fun n => pr (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => pr (fun w => P n w ∧ Q n w)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n => pr (P n) + pr (Q n) - 1) atTop (𝓝 1) := by
    simpa using (hp.add hq).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => pr_le_one _)
  filter_upwards [pr_eventually_nonempty hp] with n _
  exact pr_and_ge _ _

theorem pr_tendsto_all_mem {I : Type} (s : Finset I) (P : I → (n : ℕ) → Ω n → Prop)
    (hΩ : ∀ᶠ n in atTop, Nonempty (Ω n))
    (h : ∀ i ∈ s, Tendsto (fun n => pr (P i n)) atTop (𝓝 1)) :
    Tendsto (fun n => pr (fun w => ∀ i ∈ s, P i n w)) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hΩ] with n _
    simp
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self i s)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [Finset.forall_mem_insert] using pr_tendsto_and hi' hs

theorem pr_tendsto_inter_div
    (hp : Tendsto (fun n => pr (P n)) atTop (𝓝 1))
    (hq : Tendsto (fun n => pr (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => pr (fun w => P n w ∧ Q n w) / pr (P n)) atTop (𝓝 1) := by
  have hd := (pr_tendsto_and hp hq).div hp one_ne_zero
  rw [div_one] at hd
  exact hd

end Quantum3SAT
