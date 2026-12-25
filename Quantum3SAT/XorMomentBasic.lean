/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Quantum3SAT.AllocMoment

/-!
# Separating the two classes of slots for a binary dependence

A fixed subset of rows specifies the first color. Its multiplicities must
be even at every bin, while the sum of the multiplicities of both colors is
at least two. Splitting the row labels preserves all these constraints.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT.XorMoment

open Allocation
variable {I V : Type} [DecidableEq V]

private theorem selected_load (w : I → Fin 3 → V) (S : Finset I) (v : V) :
    allocLoad (Function.uncurry (fun i : S => w i.val)) v =
      ∑ i ∈ S, ∑ j, if w i j = v then 1 else 0 := by
  rw [allocLoad, card_filter, Fintype.sum_prod_type]
  exact (sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)
    (fun i => ∑ j, if w i j = v then (1:ℕ) else 0)).symm

variable [Fintype I]

theorem split_load (w : I → Fin 3 → V) (S : Finset I) (v : V) :
    allocLoad (Function.uncurry (fun i : S => w i.val)) v +
      allocLoad (Function.uncurry (fun i : (Sᶜ : Finset I) => w i.val)) v =
      allocLoad (Function.uncurry w) v := by
  rw [selected_load, selected_load, sum_add_sum_compl, allocLoad, card_filter,
    Fintype.sum_prod_type]
  rfl

variable [Fintype V]

/-- The split slots form a pair of allocations satisfying the two-color conditions. -/
theorem card_evenRows_le (S : Finset I) :
    Fintype.card {w : Core I V // evenRows w.val S} ≤
      Fintype.card {u : (S × Fin 3 → V) × ((Sᶜ : Finset I) × Fin 3 → V) //
        ∀ v, Even (allocLoad u.1 v) ∧ 2 ≤ allocLoad u.1 v + allocLoad u.2 v} := by
  let f : {w : Core I V // evenRows w.val S} →
      {u : (S × Fin 3 → V) × ((Sᶜ : Finset I) × Fin 3 → V) //
        ∀ v, Even (allocLoad u.1 v) ∧ 2 ≤ allocLoad u.1 v + allocLoad u.2 v} :=
    fun w => ⟨(Function.uncurry (fun i : S => w.val.val i.val),
      Function.uncurry (fun i : (Sᶜ : Finset I) => w.val.val i.val)), fun v =>
      ⟨w.property v, (w.val.property v).trans_eq (split_load w.val.val S v).symm⟩⟩
  apply Fintype.card_le_of_injective f
  intro w w' h
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  by_cases hi : i ∈ S
  · exact congrArg (fun u => u.val.1 (⟨i, hi⟩, j)) h
  · exact congrArg (fun u => u.val.2 (⟨i, mem_compl.mpr hi⟩, j)) h

/-- A union bound over the selected rows, with weights held fixed. -/
theorem weighted_level_le {l : ℕ} {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfixed : ∀ S : Finset I, S.card = l →
      pr (fun w : Core I V => evenRows w.val S) * x * y ≤ p) :
    xorLevel (I := I) (V := V) l * x * y ≤ ((Fintype.card I).choose l : ℝ) * p := by
  have h : xorLevel (I := I) (V := V) l ≤
      ∑ S ∈ powersetCard l univ, pr (fun w : Core I V => evenRows w.val S) := by
    refine le_trans (pr_mono ?_) (pr_exists_mem_le _ fun S (w : Core I V) =>
      evenRows w.val S)
    rintro w ⟨S, hS, he⟩
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩, he⟩
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy) ?_
  rw [sum_mul]
  simp_rw [sum_mul]
  simpa only [card_powersetCard, card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul (powersetCard l (univ : Finset I))
      (fun S => pr (fun w : Core I V => evenRows w.val S) * x * y) p
      (fun S hS => hfixed S (mem_powersetCard.mp hS).2)

/-- Cancellation of the total tilt only. Neither color weight needs to be positive. -/
theorem ratio {X C z θ F G D A B K : ℝ} {p q : ℕ}
    (hX : 0 ≤ X) (hC : 0 ≤ C) (hz : 0 < z) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hF : 0 < F) (hA : 0 < A) (hB : 0 < B)
    (hnum : X * ((z*θ)^p / A) * ((z*(1-θ))^q / B) ≤ F * G)
    (hden : F ≤ D * (C * z^(p+q) / (K*A*B))) :
    X / C * θ^p * (1-θ)^q ≤ D / K * G := by
  have hu := sub_nonneg.mpr ht'
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_right
    ((show 0 ≤ X * ((z*θ)^p / A) * ((z*(1-θ))^q / B) by positivity).trans hnum) hF
  have hCp : 0 < C := by
    rcases hC.eq_or_lt with he | h
    · rw [← he, zero_mul, zero_div, mul_zero] at hden
      exact (hF.not_ge hden).elim
    · exact h
  have H := hnum.trans (mul_le_mul_of_nonneg_right hden hG)
  apply le_of_mul_le_mul_left _ (show 0 < C * (z^p / A) * (z^q / B) by positivity)
  convert H using 1
  · rw [mul_pow, mul_pow]
    field_simp
  · rw [pow_add]
    ring

end Quantum3SAT.XorMoment
