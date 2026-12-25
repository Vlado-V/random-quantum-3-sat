/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePostGood
public import Quantum3SAT.ScoreConcentration

/-! # Concentration of the conditional second moment at active partner draws -/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

open VariancePost in
/-- A single active partner draw has the prescribed conditional second
moment up to any fixed error except on an event of probability at most
`2 / n^3`. The size cutoff for this bound is uniform over the clock. -/
theorem Critical.variance_post {ξ : ℝ} {m H : ℕ → ℕ}
    (h : Critical ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => (H n : ℝ) / (2 * n)) atTop (𝓝 (stopFrac ξ)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < H n,
      pr (fun w : Toss n (m n) => (peel k w).active ∧ ε <
        |secondMoment (fullProb n (m n)) (fullStep n (m n)) (fullScore false ξ n (m n))
          (3*m n+k) (peel k w) - varTemplate ξ n (m n) (3*m n+k)|) ≤ 2 / (n:ℝ)^3 := by
  filter_upwards [eventually_ge_atTop 10000, h.eventually_safe (m := m) (H := H) hm hH,
    VariancePost.uniform h hm hH he, postScore_concentration] with n hn hs hu hp
  intro k hk
  obtain ⟨hb₁, hb₂⟩ := params h hn (hs.mono hk)
  let E (B : ℝ) (w : Toss n (m n)) :=
    (n:ℝ) * gap n < |postScore true B n (m n) (peel k w) - n * target true B|
  let E₁ := E (firstParam ξ n (m n) k)
  let E₂ := E (secondParam ξ n (m n) k)
  calc
    _ ≤ pr E₁ + pr E₂ := by
      refine le_trans (pr_mono ?_) (pr_or_le E₁ E₂)
      rintro w ⟨ha, herr⟩
      exact or_iff_not_imp_left.mpr fun h₁ => lt_of_not_ge fun h₂ =>
        (not_le_of_gt herr) (hu k hk w ⟨ha, le_of_not_gt h₁, h₂⟩)
    _ ≤ 1 / (n:ℝ)^3 + 1 / (n:ℝ)^3 :=
      add_le_add (hp (hs.mono hk.le) hb₁ true) (hp (hs.mono hk.le) hb₂ true)
    _ = _ := by rw [← add_div, one_add_one_eq_two]

end Quantum3SAT
