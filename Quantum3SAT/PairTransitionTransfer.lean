/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairTransitionCompare
public import Quantum3SAT.PairCondition

/-!
# Transferring the two-choice threshold

The lower and upper conclusions for ordered endpoint draws survive
conditioning on valid supports. We need the upper conclusion for raw
draws only between densities one half and one.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

variable {s : Sampling} {d : Test} {a : ℝ} {m b : ℕ → ℕ}

private theorem pairRate_le_eventually
    (h : ∀ᶠ n in atTop, b n ≤ m n) :
    ∀ᶠ n in atTop, pairRate s d n (m n) ≤ pairRate s d n (b n) := by
  filter_upwards [eventually_ge_atTop 2, h] with n hn hbm
  exact pairRate_antitone s d hn hbm

theorem pairRate_one_of_larger (h : ∀ᶠ n in atTop, m n ≤ b n)
    (hb : Tendsto (fun n => pairRate s d n (b n)) atTop (𝓝 1)) :
    Tendsto (fun n => pairRate s d n (m n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
    (pairRate_le_eventually h) (Eventually.of_forall fun _ => pairRate_le_one _ _ _ _)

theorem pairRate_zero_of_smaller (h : ∀ᶠ n in atTop, b n ≤ m n)
    (hb : Tendsto (fun n => pairRate s d n (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => pairRate s d n (m n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => pairRate_nonneg _ _ _ _) (pairRate_le_eventually h)

private theorem pair_floor_le (ha : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ⌊a*n⌋₊ ≤ n := by
  filter_upwards with n
  simpa only [one_mul, Nat.floor_natCast] using
    Nat.floor_mono (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n))

theorem pairRate_of_raw_one (s : Sampling) (d : Test) (ha : a ≤ 1)
    (h : Tendsto (fun n : ℕ => pr (fun w : PairDraw n ⌊a*n⌋₊ => SDR (pairEnds w)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1) :=
  pairRate_of_matching s d
    (tendsto_pair_condition_one s (m := fun n => ⌊a*n⌋₊)
      (pair_floor_le ha) (fun _ e => SDR e) h)

theorem pairRate_of_raw_zero (s : Sampling) (d : Test) (ha : a ≤ 1)
    (h : Tendsto (fun n : ℕ => pr (fun w : PairDraw n ⌊a*n⌋₊ => SDR (pairEnds w)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0) :=
  pairRate_of_matching s d
    (tendsto_pair_condition_zero s (m := fun n => ⌊a*n⌋₊)
      (pair_floor_le ha) (fun _ e => SDR e) h)

end Quantum3SAT
