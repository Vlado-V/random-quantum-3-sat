/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineData

/-!
# Local uniqueness of product lines at a perfect matching

Choose a vector pairing to one with the matched covector at each site.
Together with its annihilator these vectors are a basis. In the resulting
affine chart, the equations at the transverse product instance are the
coordinate functions times local units. The implicit function theorem
therefore gives uniqueness in this chart.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

namespace ProductChart

/-- The central fibre after division by the local units is the identity. -/
private theorem implicit_unique {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] [Fintype I] {a : A}
    {F : A × (I → ℂ) → I → ℂ} {H : (I → ℂ) → I → ℂ}
    (hF : ContDiff ℂ 1 F) (hH : ContDiff ℂ 1 H) (hne : ∀ i, H 0 i ≠ 0)
    (hcentral : ∀ t i, F (a, t) i = t i * H t i) :
    ∃ T : A → I → ℂ, ∀ᶠ p in 𝓝 (a, (0 : I → ℂ)), F p = 0 → T p.1 = p.2 := by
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
  have hcomp := (hG.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : I → ℂ)
    (hasFDerivAt_prodMk_right a 0)
  have hid : HasFDerivAt (G ∘ fun t => (a, t)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq hg
  have hinv : (fderiv ℂ G (a, 0) ∘L .inr ℂ A (I → ℂ)).IsInvertible := by
    rw [hcomp.unique hid]
    exact ⟨ContinuousLinearEquiv.refl ℂ (I → ℂ), rfl⟩
  refine ⟨hG.implicitFunction one_ne_zero hinv, ?_⟩
  filter_upwards [hG.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with p hp
  intro h
  apply hp.mp
  rw [hg.self_of_nhds]
  funext i
  simp [G, h]

private theorem complementary {u : LocalVec} (hu : u ≠ 0) :
    ∃ d : LocalVec, pairing u d = 1 := by
  by_cases h : u 0 = 0
  · have h' : u 1 ≠ 0 := by
      intro h'
      exact hu (funext (Fin.forall_fin_two.mpr ⟨h, h'⟩))
    exact ⟨fun _ => (u 1)⁻¹, by simp [pairing, h, h']⟩
  · exact ⟨fun b => if b = 0 then (u 0)⁻¹ else 0, by simp [pairing, h]⟩

private noncomputable def scale (d w : LocalVec) : ℂ := d 0 * w 1 - d 1 * w 0

private theorem coordinates {u d : LocalVec} (hd : pairing u d = 1) (w : LocalVec) :
    w = scale d w • annihilatorQubit u + pairing u w • d := by
  apply funext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · unfold pairing at hd
    simp [annihilatorQubit, scale, pairing]
    linear_combination -w 0 * hd
  · unfold pairing at hd
    simp [annihilatorQubit, scale, pairing]
    linear_combination -w 1 * hd

private theorem scale_ne_zero {u d w : LocalVec} (hd : pairing u d = 1) (hw : w ≠ 0)
    (hp : pairing u w = 0) : scale d w ≠ 0 := by
  intro h
  exact hw (by simpa [h, hp] using coordinates hd w)

private noncomputable def chart (u d : LocalVec) (t : ℂ) : LocalVec :=
  annihilatorQubit u + t • d

private theorem chart_pairing {u d : LocalVec} (hd : pairing u d = 1) (t : ℂ) :
    pairing u (chart u d t) = t := by
  unfold pairing at hd
  simp [chart, pairing, annihilatorQubit]
  linear_combination t * hd

private theorem chart_scale {u d w : LocalVec} (hd : pairing u d = 1)
    (hn : scale d w ≠ 0) :
    w = scale d w • chart u d (pairing u w / scale d w) := by
  rw [chart, smul_add, smul_smul, mul_div_cancel₀ _ hn]
  exact coordinates hd w

/-- A nonzero product solution satisfies every local contraction equation. -/
theorem local_eval_zero {w : V → LocalVec} (hn : pureState w ≠ 0)
    (h : pureState w ∈ solution e (rows e c)) (i : I) : localEval (e i) (c i) w = 0 := by
  choose y hy using fun v => Function.ne_iff.mp (pureState_ne_zero_iff.mp hn v)
  have heq := mem_solution.mp h i y
  rw [rows, sum_lifted_localize_pure] at heq
  exact (mul_eq_zero.mp heq).resolve_right (prod_ne_zero_iff.mpr fun v _ => hy v)

omit [DecidableEq V] in
theorem pure_scale (t : V → ℂ) (w : V → LocalVec) :
    pureState (fun v => t v • w v) = (∏ v, t v) • pureState w := by
  funext x
  simp only [pureState, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]

variable [Fintype I] {f : I → V → LocalVec}

/-- A matching determines a single local branch. Near any nonzero central
product realizing that matching, every product solution is a multiple of
this same branch. The neighborhood may depend on the representative vectors. -/
theorem predictor (ht : Transverse e f) (hc : Fintype.card I = Fintype.card V)
    (a : Representative e) :
    ∃ L : (I → Vec V) → Vec V, ∀ z : V → LocalVec,
      (∀ v, z v ≠ 0) → (∀ i, pairing (f i (a.val i)) (z (a.val i)) = 0) →
      ∀ᶠ p in 𝓝 (prodRows e f, z),
        pureState p.2 ≠ 0 → pureState p.2 ∈ solution e (rows e p.1) →
        ∃ t : ℂ, t ≠ 0 ∧ pureState p.2 = t • L p.1 := by
  let g := Function.surjInv (a.surjective_of_square hc)
  have hag v : a.val (g v) = v := Function.surjInv_eq _ _
  have hga i : g (a.val i) = i := a.property.1 (hag _)
  have hv (v : V) : v ∈ e (g v) := by
    simpa only [hag] using a.property.2 (g v)
  let u (v) := f (g v) v
  have hu i : u (a.val i) = f i (a.val i) := by simp [u, hga]
  choose d hd using fun v => complementary (u := u v) (ht.1 (g v) v (hv v))
  let W : (I → ℂ) → V → LocalVec := fun t v => chart (u v) (d v) (t (g v))
  have hW : ContDiff ℂ 1 W := by
    unfold W chart
    fun_prop
  have hcoord (t : I → ℂ) (i) : pairing (f i (a.val i)) (W t (a.val i)) = t i := by
    rw [← hu]
    unfold W
    rw [chart_pairing (hd _), hga]
  have hWnz (v) : W 0 v ≠ 0 := by
    have hscale : scale (d v) (W 0 v) = 1 := by
      simp [scale, W, chart, annihilatorQubit]
      unfold pairing at hd
      linear_combination hd v
    intro h
    simp [h, scale] at hscale
  let F : (I → Vec V) × (I → ℂ) → I → ℂ :=
    fun p i => localEval (e i) (p.1 i) (W p.2)
  let H : (I → ℂ) → I → ℂ :=
    fun t i => ∏ v ∈ (e i).erase (a.val i), pairing (f i v) (W t v)
  have hF : ContDiff ℂ 1 F := by
    unfold F localEval
    fun_prop
  have hH : ContDiff ℂ 1 H := by
    unfold H pairing
    fun_prop
  have hn (i) : H 0 i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v hv' hz
    obtain ⟨hne, hi⟩ := mem_erase.mp hv'
    have hp : pairing (f (g v) v) (W 0 v) = 0 := chart_pairing (hd _) _
    have hgi := ht.eq_of_pairing_eq_zero (hWnz v) (hv v) hi hp hz
    exact hne ((hag v).symm.trans (congrArg a.val hgi))
  have hcentral (t : I → ℂ) (i : I) : F (prodRows e f, t) i = t i * H t i := by
    unfold F prodRows H
    rw [localEval_prodRow, ← mul_prod_erase _ _ (a.property.2 i), hcoord]
  obtain ⟨T, hT⟩ := implicit_unique hF hH hn hcentral
  refine ⟨fun c => pureState (W (T c)), ?_⟩
  intro z hz hp
  let N (y : V → LocalVec) (v) := scale (d v) (y v)
  let θ (y : V → LocalVec) (i) := pairing (u (a.val i)) (y (a.val i)) / N y (a.val i)
  have hp' (v) : pairing (u v) (z v) = 0 := by
    obtain ⟨i, rfl⟩ := a.surjective_of_square hc v
    rw [hu, hp]
  have hnz (v) : N z v ≠ 0 := scale_ne_zero (hd _) (hz _) (hp' v)
  have hN (v) : Continuous (fun y => N y v) := by
    unfold N scale
    fun_prop
  have hθ : ContinuousAt θ z := by
    apply continuousAt_pi.mpr
    intro i
    exact ContinuousAt.div (by unfold pairing; fun_prop) (hN _).continuousAt (hnz _)
  have hθz : θ z = 0 := by
    funext i
    simp [θ, hp']
  have hcθ : ContinuousAt (fun p : (I → Vec V) × (V → LocalVec) => (p.1, θ p.2))
      (prodRows e f, z) := by
    apply ContinuousAt.prodMk continuousAt_fst
    change ContinuousAt (θ ∘ Prod.snd) (prodRows e f, z)
    exact ContinuousAt.comp hθ continuousAt_snd
  have hT' : ∀ᶠ p in 𝓝 (prodRows e f, z),
      F (p.1, θ p.2) = 0 → T p.1 = θ p.2 := by
    apply hcθ.eventually (p := fun q => F q = 0 → T q.1 = q.2)
    simpa only [hθz] using hT
  have hN' : ∀ᶠ p in 𝓝 (prodRows e f, z), ∀ v, N p.2 v ≠ 0 :=
    eventually_all.mpr fun v => ((hN v).comp continuous_snd).continuousAt.eventually_ne (hnz v)
  filter_upwards [hT', hN'] with p ht' hnp
  intro hp₁ hp₂
  have hscale : p.2 = fun v => N p.2 v • W (θ p.2) v := by
    funext v
    unfold W θ
    rw [hag]
    exact chart_scale (hd v) (hnp v)
  have heq : pureState p.2 = (∏ v, N p.2 v) • pureState (W (θ p.2)) :=
    (congrArg pureState hscale).trans (pure_scale _ _)
  have hprod : (∏ v, N p.2 v) ≠ 0 := prod_ne_zero_iff.mpr fun v _ => hnp v
  have hsol : pureState (W (θ p.2)) ∈ solution e (rows e p.1) := by
    have h := Submodule.smul_mem (solution e (rows e p.1)) (∏ v, N p.2 v)⁻¹ hp₂
    rwa [heq, inv_smul_smul₀ hprod] at h
  have hw : pureState (W (θ p.2)) ≠ 0 := fun h => hp₁ (by simp [heq, h])
  have hθp := ht' (funext fun i => local_eval_zero hw hsol i)
  exact ⟨_, hprod, by rw [hθp]; exact heq⟩

end ProductChart
end Quantum3SAT
