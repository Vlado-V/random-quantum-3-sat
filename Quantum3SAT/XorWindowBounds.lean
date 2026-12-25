/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorWindowGap
public import Quantum3SAT.CoreLaw

/-! # Probability bounds on either side of the core balance point -/

@[expose] public section
open Finset Filter Topology ProbabilityTheory MeasureTheory
open scoped Classical
namespace Quantum3SAT

namespace XorWindow

/-- Baseline size conditions and a sufficiently large excess of bins over rows. -/
def belowRange (L M N : ℕ) : Prop :=
  regular L M N ∧ M ≤ N ∧ M ≤ (N - M)^4

variable {n m : ℕ}

private theorem range_of_gap (w : Toss n m) {L : ℕ}
    (hgap : coreM w + fourthCut n ≤ coreN w) (hreg : regular L (coreM w) (coreN w)) :
    belowRange L (coreM w) (coreN w) := by
  have hn : coreN w ≤ n := by simpa [coreN] using card_le_univ (coreBins w)
  exact ⟨hreg, by omega, (show coreM w ≤ n by omega).trans
    ((le_fourthCut_pow n).trans (Nat.pow_le_pow_left (by omega) 4))⟩

theorem below_limit {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x))
    (hbad : ∀ ε > (0:ℝ), ∃ L : ℕ, ∀ n m : ℕ, pr (fun w : Toss n m =>
      belowRange L (coreM w) (coreN w) ∧ xorBad w) ≤ ε) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      coreM w + fourthCut n ≤ coreN w ∧ xorBad w)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (pr_nonneg _)
  intro b hb
  obtain ⟨L, hL⟩ := hbad (b/2) (by positivity)
  have ht := regular_limit hc hx L
  filter_upwards [ht.eventually (lt_mem_nhds (show 1-b/2 < 1 by linarith)),
    pr_eventually_nonempty ht] with n hn _
  let R := fun w : Toss n (m n) => regular L (coreM w) (coreN w)
  let B := fun w : Toss n (m n) => belowRange L (coreM w) (coreN w) ∧ xorBad w
  refine lt_of_le_of_lt (le_trans (pr_mono ?_) (pr_or_le B (fun w => ¬ R w))) ?_
  · intro w hw
    exact or_iff_not_imp_right.mpr fun hr => ⟨range_of_gap w hw.1 (not_not.mp hr), hw.2⟩
  · rw [pr_not]
    change 1 - b/2 < pr R at hn
    have hbn : pr B ≤ b/2 := hL n (m n)
    linarith

private theorem pr_prod_bound {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (P : Ω × Λ → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ w, pr (fun b => P (w,b)) ≤ ε) : pr P ≤ ε := by
  apply pr_le_of_fiberwise Prod.fst P hε
  intro w _
  let e : Λ ≃ {z : Ω × Λ // z.1 = w} :=
    { toFun := fun b => ⟨(w,b), rfl⟩
      invFun := fun z => z.val.2
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl) }
  rw [← pr_equiv e]
  exact h w

/-- For a positive core excess the independent right-hand side must lie in an
exceptional set of exponentially small relative size. -/
theorem above_prob_le (h : ∀ w : Toss n m, coreN w + fourthCut n ≤ coreM w →
    pr (xorSolvable w) ≤ (1 / 2 : ℝ) ^ fourthCut n) :
    pr (fun z : Toss n m × (Fin m → ZMod 2) =>
      ¬ coreM z.1 ≤ coreN z.1 + fourthCut n ∧ xorSolvable z.1 z.2) ≤
    (1 / 2 : ℝ) ^ fourthCut n := by
  refine pr_prod_bound _ (by positivity) ?_
  intro w
  by_cases hw : coreM w ≤ coreN w + fourthCut n
  · simp only [hw, not_true_eq_false, false_and, pr_false]
    positivity
  · exact (pr_mono fun _ hb => hb.2).trans (h w (le_of_not_ge hw))

end XorWindow
end Quantum3SAT
