/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ChainAzumaExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform concentration at deviation `n^(2/3)` -/
@[expose] public section
open Filter Topology Real
namespace Quantum3SAT
namespace Chain

/-- Take `x = n^(1/3)` and the positive tilt `τ / x`. The total mean contribution
is bounded, while the quadratic contribution uses exactly half the tilt gain. -/
theorem azuma_exponent {C τ x N κ : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    (heq : C^3 * τ = 1 / 2) (hx : 1 ≤ x) (hN : N = x^3) (hK : κ ≤ C * N) :
    κ * (τ / x * (C / N) + (τ / x * C)^2) - τ / x * (N * x⁻¹) ≤
      τ * C^2 + -(τ / 2) * x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  subst N
  calc
    _ ≤ C * x^3 * (τ / x * (C / x^3) + (τ / x * C)^2) - τ / x * (x^3 * x⁻¹) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hK (by positivity)) le_rfl
    _ = τ * C^2 / x + (C^3 * τ - 1) * τ * x := by
      field_simp
      ring
    _ ≤ _ := by
      rw [heq]
      have hh : τ * C^2 / x ≤ τ * C^2 := div_le_self (by positivity) hx
      linarith

/-- After putting `n = x^3`, the target inverse cube becomes `x^(-9)`. -/
theorem azuma_decay {τ : ℝ} (hτ : 0 < τ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 * exp (τ * C^2 + -(τ / 2) * x) ≤ 1 / (x^3)^3 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 (τ / 2) (by positivity)
  have hd : Tendsto (fun x : ℝ => 2 * exp (τ * C^2) * (x^9 * exp (-(τ / 2) * x)))
      atTop (𝓝 0) := by
    simpa using h.const_mul (2 * exp (τ * C^2))
  filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with x hh hx
  rw [le_div_iff₀ (by positivity), exp_add]
  convert hh.le using 1
  ring

end Chain

/-- On any finite chain with `O(n)` steps, bounded jumps and drift of order
`1/n`, a deviation larger than `n · n^(-1/3)` has probability at most `n^(-3)`.
The choice of sufficiently large `n` depends only on the common bound `C`. -/
theorem Chain.azuma {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω S V : Type} [Fintype Ω] [Fintype V] [Nonempty Ω]
      {K : ℕ} {X : ℕ → Ω → S} {p : ℕ → S → V → ℝ} {step : ℕ → S → V → S}
      {F : ℕ → S → ℝ} {d : ℝ}, Chain K X p step →
      (∀ w, F 0 (X 0 w) = d) → (K : ℝ) ≤ C * n →
      (∀ i < K, ∀ w a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C) →
      (∀ i < K, ∀ w, |drift p step F i (X i w)| ≤ C / n) →
      pr (fun w => (n : ℝ) * (n : ℝ) ^ (-(1/3 : ℝ)) < |F K (X K w) - d|) ≤
        1 / (n : ℝ)^3 := by
  let τ := 1 / (2 * C^3)
  have hτ : 0 < τ := by unfold τ; positivity
  have heq : C^3 * τ = 1 / 2 := by unfold τ; field_simp
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (τ * C)), ht.eventually (Chain.azuma_decay hτ C)]
    with n hx hsmall hdecay
  let x := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : (n : ℝ) = x^3 := by
    simpa [x, one_div] using
      (Real.rpow_inv_natCast_pow (n := 3) (Nat.cast_nonneg (α := ℝ) n) (by decide)).symm
  have hr : τ / x * C ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₀, one_mul]
    exact hsmall
  intro Ω S V _ _ _ K X p step F d h hstart hK hstep hmean
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  refine (h.azuma_exp hstart hstep hmean (by positivity : 0 ≤ τ / x) hr _).trans ?_
  have hb := Chain.azuma_exponent hC hτ heq hx hN hK
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  conv_rhs => rw [hN]
  exact hdecay

end Quantum3SAT
