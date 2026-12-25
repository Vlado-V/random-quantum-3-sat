/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsUniform
public import Quantum3SAT.LimitsFloor

/-! # From the pointwise window to uniformity and the fixed-density threshold -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

namespace GaussianWindow

variable {P : ℕ → ℕ → ℝ} {α σ : ℝ} (h : GaussianWindow P α σ)

include h

theorem floor_limit (hα : 0 < α) (x : ℝ) :
    Tendsto (fun n => P n (windowFloor α n x)) atTop (𝓝 (normalCDF (-x / σ))) :=
  h (fun n => windowFloor α n x) x (tendsto_centeredCount_floor hα x)

theorem floor_compl (hα : 0 < α) (x : ℝ) :
    Tendsto (fun n => 1 - P n (windowFloor α n x)) atTop (𝓝 (normalCDF (x / σ))) := by
  have ht := tendsto_const_nhds (x := 1) |>.sub (h.floor_limit hα x)
  rwa [neg_div, normalCDF_neg, sub_sub_cancel] at ht

/-- There is no restriction on how the integer prefix length depends on `n`. -/
theorem uniform (hα : 0 < α) (hσ : 0 < σ) (hp : PrefixLaw P) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |P n m - normalCDF (-centeredCount α n m / σ)| < ε := by
  let G := fun n x => 1 - P n (windowFloor α n x)
  have hg : ∀ᶠ n in atTop, Monotone (G n) ∧ ∀ x, G n x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hp] with n hn
    refine ⟨fun _ _ hxy => sub_le_sub_left (hn.1 (monotone_windowFloor α n hxy)) 1, ?_⟩
    intro x
    exact ⟨sub_nonneg.mpr (hn.2 _).2, sub_le_self _ (hn.2 _).1⟩
  have hu := tendstoUniformly_normalCDF hσ hg (h.floor_compl hα)
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε, eventually_gt_atTop 0] with n hn hn'
  intro m
  have hx := hn (centeredCount α n m)
  simp only [Real.dist_eq, G, windowFloor_centeredCount _ hn'] at hx
  rw [neg_div, normalCDF_neg, sub_sub_eq_add_sub]
  rw [sub_sub_eq_add_sub, add_comm] at hx
  exact hx

theorem below (hα : 0 < α) (hσ : 0 < σ) (hp : PrefixLaw P)
    {a : ℝ} (ha : a < α) :
    Tendsto (fun n : ℕ => P n ⌊a * n⌋₊) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨z, hz⟩ := (tendsto_normalCDF_top.eventually (lt_mem_nhds hb)).exists
    let x := -(z * σ)
    have hx : b < normalCDF (-x / σ) := by
      simpa only [x, neg_neg, mul_div_cancel_right₀ _ hσ.ne'] using hz
    filter_upwards [(h.floor_limit hα x).eventually (lt_mem_nhds hx),
      eventually_below_window ha x, hp] with n hn hle hpn
    exact hn.trans_le (hpn.1 (Nat.floor_mono hle))
  · intro b hb
    exact hp.mono fun n hn => (hn.2 _).2.trans_lt hb

theorem above (hα : 0 < α) (hσ : 0 < σ) (hp : PrefixLaw P)
    {a : ℝ} (ha : α < a) :
    Tendsto (fun n : ℕ => P n ⌊a * n⌋₊) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    exact hp.mono fun n hn => hb.trans_le (hn.2 _).1
  · intro b hb
    obtain ⟨z, hz⟩ := (tendsto_normalCDF_bot.eventually (gt_mem_nhds hb)).exists
    let x := -(z * σ)
    have hx : normalCDF (-x / σ) < b := by
      simpa only [x, neg_neg, mul_div_cancel_right₀ _ hσ.ne'] using hz
    filter_upwards [(h.floor_limit hα x).eventually (gt_mem_nhds hx),
      eventually_above_window ha x, hp] with n hn hle hpn
    exact (hpn.1 (Nat.floor_mono hle)).trans_lt hn

theorem at_threshold (hα : 0 < α) :
    Tendsto (fun n : ℕ => P n ⌊α * n⌋₊) atTop (𝓝 (1/2)) := by
  have hz : normalCDF 0 = 1/2 := by
    have ht := normalCDF_neg 0
    rw [neg_zero] at ht
    linarith
  simpa [windowFloor, hz] using h.floor_limit hα 0

end GaussianWindow
end Quantum3SAT
