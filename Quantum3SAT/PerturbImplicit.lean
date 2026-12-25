/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Solving an implicit system with a factored central fibre

When each central equation has the form `t i * H t i`, divide locally by the
nonvanishing factors. The derivative in the second variable is then the identity.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {a : A}

private theorem normalized_implicit {G : A × B → B} (hG : ContDiffAt ℂ 1 G (a, 0))
    (hcentral : ∀ᶠ t in 𝓝 (0 : B), G (a, t) = t) :
    ∃ T : A → B, ContinuousAt T a ∧ T a = 0 ∧ ∀ᶠ c in 𝓝 a, G (c, T c) = 0 := by
  have hcomp := (hG.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : B)
    (hasFDerivAt_prodMk_right a 0)
  have hid : HasFDerivAt (G ∘ fun t => (a, t)) (ContinuousLinearMap.id ℂ B) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq hcentral
  have hinv : (fderiv ℂ G (a, 0) ∘L .inr ℂ A B).IsInvertible := by
    rw [hcomp.unique hid]
    exact ⟨ContinuousLinearEquiv.refl ℂ B, rfl⟩
  refine ⟨hG.implicitFunction one_ne_zero hinv,
    (hG.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt,
    hG.implicitFunction_apply_self one_ne_zero hinv, ?_⟩
  exact (hG.eventually_apply_implicitFunction one_ne_zero hinv).mono fun _ h =>
    h.trans hcentral.self_of_nhds

/-- A finite system, one equation for each parameter, whose central fibre factors
as a coordinate times a local unit admits a continuous local solution. -/
theorem implicit_of_factored {I : Type} [Fintype I]
    {F : A × (I → ℂ) → I → ℂ} {H : (I → ℂ) → I → ℂ}
    (hF : ContDiff ℂ 1 F) (hH : ContDiff ℂ 1 H) (hne : ∀ i, H 0 i ≠ 0)
    (hcentral : ∀ t i, F (a, t) i = t i * H t i) :
    ∃ T : A → I → ℂ, ContinuousAt T a ∧ T a = 0 ∧ ∀ᶠ c in 𝓝 a, F (c, T c) = 0 := by
  let G : A × (I → ℂ) → I → ℂ := fun p i => F p i / H p.2 i
  have hu : ∀ᶠ t in 𝓝 (0 : I → ℂ), ∀ i, H t i ≠ 0 :=
    eventually_all.mpr fun i => (contDiff_pi.mp hH i).continuous.continuousAt.eventually_ne (hne i)
  have hG : ContDiffAt ℂ 1 G (a, 0) := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_pi.mp hF i).contDiffAt.div
      ((contDiff_pi.mp hH i).comp contDiff_snd).contDiffAt (hne i)
  have hg : ∀ᶠ t in 𝓝 (0 : I → ℂ), G (a, t) = t := by
    filter_upwards [hu] with t ht
    funext i
    exact (congrArg (· / H t i) (hcentral t i)).trans (mul_div_cancel_right₀ _ (ht i))
  obtain ⟨T, hc, ht, he⟩ := normalized_implicit hG hg
  refine ⟨T, hc, ht, ?_⟩
  have htend : Tendsto T (𝓝 a) (𝓝 0) := ht ▸ hc.tendsto
  filter_upwards [he, htend.eventually hu] with c hc' hnc
  funext i
  exact (div_eq_zero_iff.mp (show F (c, T c) i / H (T c) i = 0 from congrFun hc' i)).resolve_right
    (hnc i)

end Quantum3SAT
