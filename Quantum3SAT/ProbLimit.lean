/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbDistinct
public import Quantum3SAT.ProbTendsto

/-!
# Transfer of limiting event probabilities

The error in passing from independent triples to distinct triples vanishes
uniformly up to the horizon. This applies to the full limiting distribution
in a critical window, where the limiting probability can lie in `(0, 1)`.
-/

@[expose] public section

open Finset Filter Topology
namespace Quantum3SAT

variable {Ω A : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)]

theorem pr_tendsto_iff_of_diff_le {P : (n : ℕ) → Ω n → Prop} {Q : (n : ℕ) → A n → Prop}
    {f : ℕ → ℝ} {p : ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |pr (P n) - pr (Q n)| ≤ f n) :
    Tendsto (fun n => pr (P n)) atTop (𝓝 p) ↔ Tendsto (fun n => pr (Q n)) atTop (𝓝 p) := by
  have hd : Tendsto (fun n => dist (pr (P n)) (pr (Q n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
      (Eventually.of_forall fun _ => dist_nonneg) (by simpa only [Real.dist_eq])
  exact ⟨fun hP => hP.congr_dist hd, fun hQ => hQ.congr_dist (by simpa only [dist_comm] using hd)⟩

/-- Events agreeing outside exceptional sets of vanishing probability have
the same limiting probabilities. -/
theorem pr_tendsto_iff_off {P Q B : (n : ℕ) → Ω n → Prop} {p : ℝ}
    (hB : Tendsto (fun n => pr (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ w, ¬ B n w → (P n w ↔ Q n w)) :
    Tendsto (fun n => pr (P n)) atTop (𝓝 p) ↔ Tendsto (fun n => pr (Q n)) atTop (𝓝 p) :=
  pr_tendsto_iff_of_diff_le hB (h.mono fun n hn => pr_diff_le (B n) hn)

variable {m : ℕ → ℕ}

theorem pr_collision_tendsto_zero (hm : ∀ᶠ n in atTop, m n ≤ horizon n) :
    Tendsto (fun n => pr (fun w : Fin (m n) → Triple n => ¬Function.Injective w)) atTop
      (𝓝 0) := by
  refine pr_tendsto_zero ?_ (tendsto_const_div_atTop_nhds_zero_nat (48 : ℝ))
  filter_upwards [eventually_ge_atTop 4, hm] with n hn hmn
  exact pr_collision_bound hn hmn

theorem pr_tendsto_injective (hm : ∀ᶠ n in atTop, m n ≤ horizon n) :
    Tendsto (fun n => pr (fun w : Fin (m n) → Triple n => Function.Injective w)) atTop
      (𝓝 1) := by
  have hn : ∀ᶠ n in atTop, Nonempty (Fin (m n) → Triple n) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact ⟨fun _ => Classical.choice (triple_nonempty hn)⟩
  simpa only [not_not] using pr_tendsto_not hn (pr_collision_tendsto_zero hm)

theorem pr_embedding_tendsto_iff (hm : ∀ᶠ n in atTop, m n ≤ horizon n)
    (P : (n : ℕ) → (Fin (m n) → Triple n) → Prop) (p : ℝ) :
    Tendsto (fun n => pr (fun w : Fin (m n) ↪ Triple n => P n w)) atTop (𝓝 p) ↔
      Tendsto (fun n => pr (P n)) atTop (𝓝 p) := by
  refine pr_tendsto_iff_of_diff_le (tendsto_const_div_atTop_nhds_zero_nat (48 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 4, hm] with n hn hmn
  exact pr_embedding_diff hn hmn (P n)

end Quantum3SAT
