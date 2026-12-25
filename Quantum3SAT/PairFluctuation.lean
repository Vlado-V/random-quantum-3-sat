/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairFluctuationBasic
public import Quantum3SAT.PairLipschitz

/-! # Concentration of the tree-component count in a random ordered pair draw -/

@[expose] public section
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

theorem partCount_variance_quarter (hn : 0 < n) :
    (𝔼 w : PairDraw n m, (partCount w - 𝔼 v : PairDraw n m, partCount v)^2) ≤
      (m : ℝ) / 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact variance_le_quarter_of_lipschitz partCount partCount_lipschitz

theorem partCount_variance (hn : 0 < n) :
    (𝔼 w : PairDraw n m, (partCount w - 𝔼 v : PairDraw n m, partCount v)^2) ≤ (m : ℝ) :=
  (partCount_variance_quarter hn).trans (by linarith [Nat.cast_nonneg (α := ℝ) m])

theorem pr_partCount_fluctuation (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    pr (fun w : PairDraw n m => ε ≤ |partCount w - 𝔼 v : PairDraw n m, partCount v|) ≤
      ((m : ℝ) / 4) / ε^2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact pr_lipschitz_fluctuation partCount partCount_lipschitz hε

theorem pr_partCount_low (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    pr (fun w : PairDraw n m => partCount w ≤ (𝔼 v : PairDraw n m, partCount v) - ε)
      ≤ (m : ℝ) / ε^2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact pr_lipschitz_low partCount partCount_lipschitz hε

end Quantum3SAT
