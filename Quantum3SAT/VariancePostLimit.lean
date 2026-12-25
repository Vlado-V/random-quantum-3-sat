/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePostCalc
public import Quantum3SAT.VariancePreCompact

/-!
# Limits of the partner-draw parameters

The parity and singleton corrections in the pool size cost at most one
unit. After division by the number of sites these disappear, and the two
heavy-score means identify the deterministic variance integrand.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT.VariancePost
noncomputable section

variable {n m k : ℕ} {ξ t : ℝ}

theorem mass_error (hs : Safe n m k) :
    |mass n m k - 3 * (density n m - timeAt n k)| ≤ 1 / (n:ℝ) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr hs.n_pos
  let d := 3 * (m-k/2) - 1 - k%2
  have hd : n ≤ d := hs.pool_bounds.1
  have hp := hs.n_pos
  have lower : 6 * (m:ℝ) ≤ 2 * d + 3 * k + 2 := by
    exact_mod_cast (show 6 * m ≤ 2 * d + 3 * k + 2 by omega)
  have upper : 2 * (d:ℝ) + 3 * k ≤ 6 * m := by
    exact_mod_cast (show 2 * d + 3 * k ≤ 6 * m by omega)
  change |(d:ℝ)/n - 3 * ((m:ℝ) / n - (k:ℝ)/(2*n))| ≤ 1 / (n:ℝ)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem fromScores_target {b r : ℝ} (μ : ℝ) (hb : 2-b ≠ 0) (hr : r ≠ 0) :
    fromScores b r (target true (b * μ)) (target true (b*(2-b) * μ)) =
      μ / r * b ^ 2 * (1 - 2 * Real.exp (-(μ*b)) + Real.exp (-(μ*(2*b-b^2)))) -
      (μ / r * b * (1 - Real.exp (-(μ*b)))) ^ 2 := by
  simp only [fromScores, target, ↓reduceIte, mul_comm b μ,
    show b*(2-b)*μ = μ*(2*b-b^2) by ring]
  field_simp
  ring

theorem fromScores_limit (hc : Critical ξ) (ht : t < alpha ξ)
    (hb : 2 - ξ / lam (alpha ξ) t ≠ 0) :
    let b := ξ / lam (alpha ξ) t
    let μ := lam (alpha ξ) t
    fromScores b (3*(alpha ξ-t)) (target true (b*μ)) (target true (b*(2-b)*μ)) =
      partnerVarIntegrand ξ (radius (alpha ξ) t) := by
  have hr := radius_pos hc.alpha_pos ht
  have ha := hc.alpha_pos
  have he : ξ / lam (alpha ξ) t = rho ξ ^ 2 / radius (alpha ξ) t ^ 2 := by
    rw [lam]
    field_simp
    linarith [hc.alpha_mul]
  dsimp only
  rw [fromScores_target _ hb (by linarith)]
  exact hc.partnerVar_of_moments hr (radius_remaining ha ht.le) he rfl

variable {f M h : ℕ → ℕ}

theorem tendsto_mass (hf : Tendsto f atTop atTop)
    (hm : Tendsto (fun i => density (f i) (M i)) atTop (𝓝 (alpha ξ)))
    (ht : Tendsto (fun i => timeAt (f i) (h i)) atTop (𝓝 t))
    (hs : ∀ᶠ i in atTop, Safe (f i) (M i) (h i)) :
    Tendsto (fun i => mass (f i) (M i) (h i)) atTop (𝓝 (3 * (alpha ξ-t))) := by
  apply ((hm.sub ht).const_mul 3).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hf)
  filter_upwards [hs] with i hi
  rw [dist_comm, Real.dist_eq]
  exact mass_error hi

theorem tendsto_intensity (hc : Critical ξ)
    (hm : Tendsto (fun i => density (f i) (M i)) atTop (𝓝 (alpha ξ)))
    (ht : Tendsto (fun i => timeAt (f i) (h i)) atTop (𝓝 t)) :
    Tendsto (fun i => intensity (f i) (M i) (h i)) atTop (𝓝 (lam (alpha ξ) t)) := by
  have hrad := ((ht.div hm hc.alpha_pos.ne').const_sub 1).rpow_const
    (Or.inr (by norm_num : 0 ≤ (1/3:ℝ)))
  exact (hm.const_mul 3).mul (hrad.pow 2)

theorem tendsto_thin (hc : Critical ξ) (hlt : t < alpha ξ) (hf : Tendsto f atTop atTop)
    (hm : Tendsto (fun i => density (f i) (M i)) atTop (𝓝 (alpha ξ)))
    (ht : Tendsto (fun i => timeAt (f i) (h i)) atTop (𝓝 t)) :
    Tendsto (fun i => thin ξ (f i) (M i) (h i)) atTop (𝓝 (ξ / lam (alpha ξ) t)) := by
  have hnext : Tendsto (fun i => timeAt (f i) (h i+1)) atTop (𝓝 t) := by
    have he := ht.add ((tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp hf)
    rw [add_zero] at he
    refine he.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, timeAt, Nat.cast_add, Nat.cast_one]
    ring
  have hp : 0 < lam (alpha ξ) t := by
    unfold lam
    exact mul_pos (mul_pos (by norm_num) hc.alpha_pos) (pow_pos (radius_pos hc.alpha_pos hlt) 2)
  exact tendsto_const_nhds.div (tendsto_intensity hc hm hnext) hp.ne'

theorem tendsto_target {B : ℕ → ℝ} {L : ℝ} (hB : Tendsto B atTop (𝓝 L)) :
    Tendsto (fun i => target true (B i)) atTop (𝓝 (target true L)) := by
  exact hB.mul (((Real.continuous_exp.tendsto _).comp hB.neg).const_sub 1)

theorem tendsto_fromScores {b r x y : ℕ → ℝ} {b₀ r₀ x₀ y₀ : ℝ}
    (hb : Tendsto b atTop (𝓝 b₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (h₂ : 2-b₀ ≠ 0) (h₀ : r₀ ≠ 0) :
    Tendsto (fun i => fromScores (b i) (r i) (x i) (y i)) atTop
      (𝓝 (fromScores b₀ r₀ x₀ y₀)) := by
  exact ((((hb.const_mul 2).mul hx).sub ((hb.div (hb.const_sub 2) h₂).mul hy)).div hr h₀).sub
    ((hx.div hr h₀).pow 2)

end
end Quantum3SAT.VariancePost
