/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelSwap
public import Mathlib.Algebra.BigOperators.Field

/-! # Sampling a partner in a fixed fibre

For a fixed candidate slot, a transposition replaces its value by any other
candidate's value. Averaging these identities gives the size-biased kernel.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

variable {S : Rows m} {u a : Slot m} {A : Finset (Slot m)} {t : ℕ}

theorem count_weight (w : Toss n m) (A : Finset (Slot m)) (g : Fin n → ℝ) :
    (∑ x ∈ A, g (w x.1 x.2)) / (A.card : ℝ) =
      ∑ v, ((counts w A v : ℝ) / ∑ j, (counts w A j : ℝ)) * g v := by
  have he : ∑ j, (counts w A j : ℝ) = (A.card : ℝ) := by
    rw [← Nat.cast_sum, counts_sum]
  rw [he, ← sum_fiberwise A (fun a => w a.1 a.2) (fun x => g (w x.1 x.2)), sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr (s₂ := A.filter fun x => w x.1 x.2 = v) (g := fun _ => g v) rfl
    (fun x hx => congrArg g (mem_filter.mp hx).2), sum_const, nsmul_eq_mul]
  exact (div_mul_eq_mul_div _ _ _).symm

theorem swap_sum (hA : A ⊆ poolOne S u) (ha : a ∈ A) {b : Slot m} (hb : b ∈ A)
    (G : Toss n m → Fin n → ℝ) (hG : ∀ w, G (swap a b w) = G w) :
    ∑ w ∈ fibre n t S (some u), G w (w a.1 a.2) =
    ∑ w ∈ fibre n t S (some u), G w (w b.1 b.2) := by
  have hs : ∀ w ∈ fibre n t S (some u), swap a b w ∈ fibre n t S (some u) :=
    fun _ hw => swap_mem_fibre hw (hA ha) (hA hb)
  refine sum_nbij' (swap a b) (swap a b) hs hs
    (fun w _ => swap_swap a b w) (fun w _ => swap_swap a b w) ?_
  intro w _
  rw [hG, swap_apply, Equiv.swap_apply_right]
  rfl

theorem size_bias (hA : A ⊆ poolOne S u) (ha : a ∈ A) (G : Toss n m → Fin n → ℝ)
    (hG : ∀ b ∈ A, ∀ w, G (swap a b w) = G w) :
    ∑ w ∈ fibre n t S (some u), G w (w a.1 a.2) =
    ∑ w ∈ fibre n t S (some u),
      ∑ v, ((counts w A v : ℝ) / ∑ j, (counts w A j : ℝ)) * G w v := by
  have hpos : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨a,ha⟩).ne'
  simp_rw [← count_weight]
  rw [← sum_div, sum_comm (s := fibre n t S (some u)) (t := A)]
  rw [sum_congr (s₂ := A) (g := fun _ => ∑ w ∈ fibre n t S (some u), G w (w a.1 a.2))
    rfl (fun x hx => (swap_sum hA ha hx G (hG x hx)).symm)]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

theorem partner_weight (hA : A ⊆ poolOne S u) (ha : a ∈ A)
    (X : Toss n m → PeelState n)
    (hX : ∀ w ∈ fibre n t S (some u), (X w).active ∧ (X w).pool = counts w A)
    (hs : ∀ b ∈ A, ∀ w, X (swap a b w) = X w)
    (f : PeelState n → ℝ) :
    ∑ w ∈ fibre n t S (some u), f ((X w).hit (w a.1 a.2)) =
    ∑ w ∈ fibre n t S (some u), ∑ v, (X w).prob v * f ((X w).hit v) := by
  refine (size_bias (t := t) hA ha (fun w v => f ((X w).hit v)) ?_).trans ?_
  · intro b hb w
    rw [hs b hb w]
  · refine sum_congr rfl fun w hw => ?_
    obtain ⟨hact,hp⟩ := hX w hw
    simp [PeelState.prob, hact, hp]

/-- Sum by rows surviving at time t and by singleton slot, including the
empty choice for an allocation that has stopped. -/
theorem sum_fibres (t : ℕ) (f : Toss n m → ℝ) :
    ∑ w, f w = ∑ S, ∑ o, ∑ w ∈ fibre n t S o, f w := by
  rw [← sum_fiberwise univ (fun w : Toss n m => live w t) f]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_fiberwise (univ.filter fun w : Toss n m => live w t = S) (fun w => pick w S) f]
  simp only [filter_filter, fibre]

end Peeling
end
end Quantum3SAT
