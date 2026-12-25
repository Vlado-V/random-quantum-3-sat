/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanFailureDetection
public import Quantum3SAT.FanFailureTransverse
public import Quantum3SAT.FanProb
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Leading probability of failure of simultaneous product spanning

At density `ρ ≤ 5/4`, the probability that some subfamily fails product
spanning is `18 ρ³/n + O(n⁻²)`. This holds for both row models and both
sampling laws. The same finite estimate holds on a single principal open
in coefficient space, uniformly in the two sampling laws.
-/

@[expose] public section
open Filter Asymptotics
namespace Quantum3SAT
variable {n m : ℕ} {ρ : ℝ}

/-- Probability that an indexed support list generically has a nonspanning subfamily. -/
noncomputable def failureProb (s : Sampling) (M : ClauseModel) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n => M.genericFailure (supports w))

private theorem failure_estimate (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    {P : (Fin m → Triple n) → Prop} {r : ℝ}
    (hp : ∀ w, ¬ HeavyFour w → (P w ↔ Fan w))
    (hf : |sampleProb s (Fan (n := n) (m := m)) - r| ≤ 500000000 / (n : ℝ)^2) :
    |sampleProb s P - r| ≤ 10^9 / (n : ℝ)^2 := by
  have he := sampleProb_diff_le s HeavyFour hp
  refine (abs_sub_le _ (sampleProb s (Fan (n := n) (m := m))) _).trans ?_
  refine (add_le_add (he.trans (sampleProb_heavyFour_le s hn hm)) hf).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Finite estimate at the actual density, uniformly up to the sparsity horizon. -/
theorem failureProb_error (s : Sampling) (M : ClauseModel) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |failureProb s M n m - 18 * ((m : ℝ) / n)^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  failure_estimate s hn hm (fun _ => failure_iff_fan M) (sampleProb_fan_error s hn hm)

/-- A uniform error bound after rounding the number of clauses down. -/
theorem failureProb_floor (s : Sampling) (M : ClauseModel) (hn : 1000 ≤ n)
    (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25) :
    |failureProb s M n ⌊ρ * n⌋₊ - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  failure_estimate s hn (fan_floor_le_horizon n hu) (fun _ => failure_iff_fan M)
    (sampleProb_fan_floor s hn hρ hu)

/-- The leading exception to product spanning over all indexed subfamilies. -/
theorem sharp_failure (s : Sampling) (M : ClauseModel) (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25) :
    (fun n : ℕ => failureProb s M n ⌊ρ * n⌋₊ - 18 * ρ^3 / n) =O[atTop]
      (fun n => 1 / (n : ℝ)^2) := by
  refine Asymptotics.IsBigO.of_bound (10^9) ?_
  filter_upwards [eventually_ge_atTop 1000] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)^2),
    ← mul_div_assoc, mul_one]
  exact failureProb_floor s M hn hρ hu

/-- For each fixed size and density a single nonzero polynomial in the row
coefficients certifies the estimate for both sampling laws. Here coefficients
are chosen before the support list is sampled. -/
theorem sharp_failure_coefficients (M : ClauseModel) (hn : 1000 ≤ n)
    (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25) :
    Generically (fun x => ∀ s : Sampling,
      |sampleProb s (fun w : Fin ⌊ρ * n⌋₊ → Triple n =>
        SubfamilyFailure (supports w) (M.constraints (supports w) x)) - 18 * ρ^3 / n|
          ≤ 10^9 / (n : ℝ)^2) := by
  refine (generic_fan_detection M ⌊ρ * n⌋₊ n).mono ?_
  exact fun x hx s => failure_estimate s hn (fan_floor_le_horizon n hu) hx
    (sampleProb_fan_floor s hn hρ hu)

/-- In the product model the same estimate holds for every transverse
family, even when the factors are chosen after sampling the supports. -/
theorem sharp_failure_transverse (s : Sampling) (hn : 1000 ≤ n)
    (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25)
    (f : (Fin ⌊ρ * n⌋₊ → Triple n) → Fin ⌊ρ * n⌋₊ → Fin n → LocalVec)
    (hf : ∀ w, Transverse (supports w) (f w)) :
    |sampleProb s (fun w => SubfamilyFailure (supports w) (prodRows (supports w) (f w)))
        - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  failure_estimate s hn (fan_floor_le_horizon n hu)
    (fun w => transverse_failure_iff_fan (hf w)) (sampleProb_fan_floor s hn hρ hu)

end Quantum3SAT
