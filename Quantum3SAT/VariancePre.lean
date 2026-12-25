/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePreLimit
public import Quantum3SAT.ScoreConcentration
public import Quantum3SAT.StopBounds

/-!
# Uniform variance control during the initial throws

Compactness upgrades convergence along rescaled times to an estimate on all
good realizations. The union of the two score exceptions then has probability
at most `2 / n³` at each time before peeling.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT
namespace VariancePre

variable {ξ : ℝ} {m : ℕ → ℕ}

theorem eventually_param (hc : Critical ξ)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (alpha ξ))) :
    ∀ᶠ n in atTop, Param (secondParam ξ n (m n)) := by
  have h₁ : 0.75 < rho ξ ^ 2 := by nlinarith only [hc.rho_bounds.1]
  have h₂ : rho ξ ^ 2 < 1 := pow_lt_one₀ hc.rho_pos.le hc.rho_lt_one (by decide)
  have hl : 1.8 < ξ * (2 - rho ξ ^ 2) := by
    nlinarith only [hc.two_lt, h₂]
  have hu : ξ * (2 - rho ξ ^ 2) < 2.9 := by
    nlinarith only [hc.pos, hc.xi_bounds.2, h₁]
  have h := tendsto_secondParam hc hm
  filter_upwards [h.eventually (lt_mem_nhds hl), h.eventually (gt_mem_nhds hu)] with n h₁ h₂
  exact ⟨h₁.le, h₂.le⟩

theorem uniform_on_good (hc : Critical ξ)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (alpha ξ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : ℕ) (w : Toss n (m n)), Good ξ i w →
      |secondMoment (fullProb n (m n)) (fullStep n (m n)) (fullScore false ξ n (m n)) i
        (fullState i w) - varTemplate ξ n (m n) i| ≤ ε := by
  let I (n : ℕ) := {p : ℕ × Toss n (m n) // Good ξ p.1 p.2}
  let P (n : ℕ) (p : I n) :=
    |secondMoment (fullProb n (m n)) (fullStep n (m n)) (fullScore false ξ n (m n)) p.val.1
      (fullState p.val.1 p.val.2) - varTemplate ξ n (m n) p.val.1| ≤ ε
  let x (n : ℕ) (p : I n) := (p.val.1 : ℝ) / n
  have hx : ∀ᶠ n in atTop, ∀ p, x n p ∈ Set.Icc (0:ℝ) 3 := by
    filter_upwards [hc.eventually_safe_stopH hm] with n hs
    intro p
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hs.n_pos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_iff₀ hn).mpr ?_⟩
    exact_mod_cast p.property.index.le.trans (Nat.mul_le_mul_left 3 hs.m_le_n)
  have hP : ∀ᶠ n in atTop, ∀ p, P n p := by
    apply eventually_forall_of_compact P x hx
    intro k hk p z _ hz
    have ht := tendsto_moment hc hk (hm.comp hk) (fun n => (p n).val.2)
      (fun n => (p n).property) hz
    have hv := (continuous_initVarIntegrand ξ).continuousAt.tendsto.comp hz
    have hd := (ht.sub hv).abs
    rw [sub_self, abs_zero] at hd
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
    unfold P
    rw [varTemplate_init (p n).property.index]
    exact hn.le
  filter_upwards [hP] with n hn
  exact fun i w h => hn ⟨(i, w), h⟩

end VariancePre

open VariancePre in
theorem Critical.variance_pre {ξ : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 (alpha ξ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i < 3 * m n,
      pr (fun w : Toss n (m n) => ε < |secondMoment (fullProb n (m n)) (fullStep n (m n))
        (fullScore false ξ n (m n)) i (fullState i w) - varTemplate ξ n (m n) i|) ≤ 2 / (n:ℝ)^3 := by
  filter_upwards [hc.eventually_safe_stopH hm, eventually_param hc hm, score_concentration,
    uniform_on_good hc hm hε] with n hs hp hcon hgood
  intro i hi
  have hs₀ := hs.mono (Nat.zero_le _)
  have hbad (B : ℝ) (hb : Param B) :
      pr (fun w : Toss n (m n) => ¬ Near B i w) ≤ 1 / (n:ℝ)^3 := by
    simpa only [Near, not_le] using hcon hs₀ hb hi.le false
  calc
    _ ≤ pr (fun w : Toss n (m n) => ¬ Near ξ i w ∨ ¬ Near (secondParam ξ n (m n)) i w) := by
      apply pr_mono
      intro w hw
      by_contra! h
      exact hw.not_ge (hgood i w ⟨hi, h.1, h.2, (score_bounds hs₀ hc.param hi false w).2⟩)
    _ ≤ 1 / (n:ℝ)^3 + 1 / (n:ℝ)^3 := (pr_or_le _ _).trans
      (add_le_add (hbad _ hc.param) (hbad _ hp))
    _ = _ := by ring

end Quantum3SAT
