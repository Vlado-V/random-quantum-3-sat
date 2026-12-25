/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.VariancePostLimit
public import Quantum3SAT.ScorePost
public import Quantum3SAT.StopBounds

/-!
# Uniform approximation on active states with concentrated scores

The clock may vary with the system size, as may the two observations
used in the variance formula. Compactness of the scaled clock turns a
limit along each convergent clock sequence into a single error bound.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT.VariancePost
noncomputable section

variable {n m k : ℕ} {ξ t : ℝ}

/-- The parameters for the two heavy scores lie in the range of the
concentration theorem uniformly throughout the peeling phase. -/
theorem params (hc : Critical ξ) (hn : 10000 ≤ n) (hs : Safe n m (k+1)) :
    Param (firstParam ξ n m k) ∧ Param (secondParam ξ n m k) := by
  have hμ : 2 ≤ intensity n m k ∧ intensity n m k ≤ 2.8 := (hs.mono (Nat.le_succ _)).lam_bounds
  have hp : 0 < intensity n m k := by linarith
  have hstep := hs.par_step hc.param (Nat.lt_succ_self k)
  have hδ : 100 / (n:ℝ) ≤ 0.01 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hs.n_pos)]
    linarith [show (10000:ℝ) ≤ n by exact_mod_cast hn]
  have hmul : par ξ n m k * intensity n m k = ξ := div_mul_cancel₀ _ hp.ne'
  have hd : |firstParam ξ n m k - ξ| ≤ 0.01 * 2.8 := by
    have he : firstParam ξ n m k - ξ =
        (par ξ n m (k+1) - par ξ n m k) * intensity n m k := by
      rw [sub_mul, hmul]
      rfl
    rw [he, abs_mul, abs_of_pos hp]
    exact mul_le_mul (hstep.trans hδ) hμ.2 hp.le (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  have hl₁ : 2.1 ≤ firstParam ξ n m k := by linarith [hc.xi_bounds.1]
  have hu₁ : firstParam ξ n m k ≤ 2.2 := by linarith [hc.xi_bounds.2]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  obtain ⟨hb₁, hb₂⟩ := thin_bounds hc hs
  have he : secondParam ξ n m k = firstParam ξ n m k * (2 - thin ξ n m k) := by
    rw [firstParam, secondParam]
    ring
  rw [he]
  constructor
  · exact le_trans (by norm_num : (1.8:ℝ) ≤ 2.1 * 0.9)
      (mul_le_mul hl₁ (by linarith) (by norm_num) (by linarith))
  · exact le_trans (mul_le_mul hu₁ (by linarith) (by linarith) (by norm_num))
      (by norm_num : (2.2:ℝ) * 1.25 ≤ 2.9)

def Typical (B : ℝ) (k : ℕ) (w : Toss n m) : Prop :=
  |postScore true B n m (peel k w) - n * target true B| ≤ n * gap n

def Good (ξ : ℝ) (k : ℕ) (w : Toss n m) : Prop :=
  (peel k w).active ∧ Typical (firstParam ξ n m k) k w ∧ Typical (secondParam ξ n m k) k w

/-- Absolute error of the conditional second moment at a partner draw. -/
def err (ξ : ℝ) (k : ℕ) (w : Toss n m) : ℝ :=
  |secondMoment (fullProb n m) (fullStep n m) (fullScore false ξ n m)
      (3*m+k) (peel k w) - varTemplate ξ n m (3*m+k)|

variable {f M K : ℕ → ℕ}

theorem typical_limit (hf : Tendsto f atTop atTop)
    {B : ℕ → ℝ} {L : ℝ} (hB : Tendsto B atTop (𝓝 L))
    (w : (i : ℕ) → Toss (f i) (M i)) (hw : ∀ i, Typical (B i) (K i) (w i)) :
    Tendsto (fun i => postScore true (B i) (f i) (M i) (peel (K i) (w i)) / f i)
      atTop (𝓝 (target true L)) :=
  tendsto_of_score_gap hf (tendsto_target hB) (Eventually.of_forall hw)

theorem moment_limit (hc : Critical ξ) (hf : Tendsto f atTop atTop)
    (hm : Tendsto (fun i => density (f i) (M i)) atTop (𝓝 (alpha ξ)))
    (ht : Tendsto (fun i => timeAt (f i) (K i)) atTop (𝓝 t)) (hlt : t < alpha ξ)
    (hs : ∀ᶠ i in atTop, Safe (f i) (M i) (K i+1))
    (w : (i : ℕ) → Toss (f i) (M i)) (hw : ∀ i, Good ξ (K i) (w i)) :
    Tendsto (fun i => secondMoment (fullProb (f i) (M i)) (fullStep (f i) (M i))
        (fullScore false ξ (f i) (M i)) (3*M i+K i) (peel (K i) (w i))) atTop
      (𝓝 (partnerVarIntegrand ξ (radius (alpha ξ) t))) := by
  have hmass := tendsto_mass hf hm ht (hs.mono fun i hi => hi.mono (Nat.le_succ _))
  have hμ := tendsto_intensity hc hm ht
  have hb := tendsto_thin hc hlt hf hm ht
  have h₁ := typical_limit (K := K) hf (hb.mul hμ) w (fun i => (hw i).2.1)
  have h₂ := typical_limit (K := K) hf ((hb.mul (hb.const_sub 2)).mul hμ) w
    (fun i => (hw i).2.2)
  have hne : 2 - ξ / lam (alpha ξ) t ≠ 0 := by
    have hu := le_of_tendsto hb (hs.mono fun i hi => (thin_bounds hc hi).2)
    linarith
  have hv := tendsto_fromScores hb hmass h₁ h₂ hne (by linarith)
  rw [fromScores_limit hc hlt hne] at hv
  have hd : Tendsto (fun i => drift (fullProb (f i) (M i)) (fullStep (f i) (M i))
      (fullScore false ξ (f i) (M i)) (3*M i+K i) (peel (K i) (w i))) atTop (𝓝 0) :=
    tendsto_of_drift_bound hf (C := 10^30)
      (hs.mono fun i hi => (score_post_bounds hi hc.param false (w i)).2)
  have hv' := (hd.pow 2).add hv
  rw [zero_pow (by decide : 2 ≠ 0), zero_add] at hv'
  exact hv'.congr' (hs.mono fun i hi => (moment_eq hc hi (w i) (hw i).1).symm)

theorem err_limit (hc : Critical ξ) (hf : Tendsto f atTop atTop)
    (hm : Tendsto (fun i => density (f i) (M i)) atTop (𝓝 (alpha ξ)))
    (ht : Tendsto (fun i => timeAt (f i) (K i)) atTop (𝓝 t)) (hlt : t < alpha ξ)
    (hs : ∀ᶠ i in atTop, Safe (f i) (M i) (K i+1))
    (w : (i : ℕ) → Toss (f i) (M i)) (hw : ∀ i, Good ξ (K i) (w i)) :
    Tendsto (fun i => err ξ (K i) (w i)) atTop (𝓝 0) := by
  have hv : Tendsto (fun i => varTemplate ξ (f i) (M i) (3*M i+K i)) atTop
      (𝓝 (partnerVarIntegrand ξ (radius (alpha ξ) t))) := by
    simp only [varTemplate_partner]
    exact (continuousAt_partnerVarIntegrand ξ (radius_pos hc.alpha_pos hlt)).tendsto.comp
      ((continuousAt_radius hc.alpha_pos hlt).tendsto.comp ht)
  simpa only [sub_self, abs_zero, err] using ((moment_limit hc hf hm ht hlt hs w hw).sub hv).abs

theorem uniform {H : ℕ → ℕ} (hc : Critical ξ)
    (hm : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (alpha ξ)))
    (hH : Tendsto (fun n => (H n : ℝ) / (2 * n)) atTop (𝓝 (stopFrac ξ)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < H n, ∀ w : Toss n (M n),
      Good ξ k w → err ξ k w ≤ ε := by
  let W (n : ℕ) := {p : ℕ × Toss n (M n) // p.1 < H n ∧ Good ξ p.1 p.2}
  have hs := hc.eventually_safe (m := M) (H := H) hm hH
  have hr : ∀ᶠ n : ℕ in atTop, ∀ p : W n, timeAt n p.val.1 ∈ Set.Icc (0:ℝ) 0.31 :=
    hs.mono fun n hn p => (hn.mono p.property.1.le).time_bounds
  have hgood : ∀ᶠ n : ℕ in atTop, ∀ p : W n, err ξ p.val.1 p.val.2 ≤ ε := by
    refine eventually_forall_of_compact _ _ hr ?_
    intro f hf p t ht htime
    have hlt : t < alpha ξ := by linarith [ht.2, hc.alpha_bounds.1]
    have hs' : ∀ᶠ i in atTop, Safe (f i) (M (f i)) ((p i).val.1 + 1) :=
      (hf.eventually hs).mono fun i hi => hi.mono (p i).property.1
    exact (err_limit hc hf (hm.comp hf) htime hlt hs' (fun i => (p i).val.2)
      (fun i => (p i).property.2)).eventually_le_const he
  exact hgood.mono fun n hn k hk w hw => hn ⟨(k,w), hk, hw⟩

end
end Quantum3SAT.VariancePost
