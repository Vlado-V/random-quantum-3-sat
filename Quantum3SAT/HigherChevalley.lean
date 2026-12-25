/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherChevalleyWitness
public import Quantum3SAT.Chevalley
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Generic independent products with varying local dimensions

Extract finitely many independent products at a special parameter. Each product
can be continued separately. On a common neighborhood they remain independent,
so projection of the polynomial system gives a nonempty Zariski open set.
-/
@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
namespace HasPureFamily

variable {I V J : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {c₀ : I → Vec q} {p : Factors q → Prop}

/-- Select a basis from any chosen spanning collection of product vectors. -/
private theorem select_basis
    (hs : solution e c₀ = Submodule.span ℂ {ψ | ∃ z, p z ∧ pureState z = ψ}) :
    ∃ z : Fin (dim e c₀) → Factors q, (∀ j, p (z j)) ∧
      LinearIndependent ℂ (fun j => pureState (z j)) := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ {ψ | ∃ z, p z ∧ pureState z = ψ}
  let _ : Finite t := hi.finite
  let _ := Fintype.ofFinite t
  have hr : Set.range ((↑) : t → Vec q) = t := by ext; simp
  have hc : Fintype.card t = dim e c₀ := by
    rw [dim, hs, ← he, ← finrank_span_eq_card hi, hr]
  let a := (Fintype.equivFinOfCardEq hc).symm
  have h : ∀ j, ∃ z, p z ∧ pureState z = (a j).val := fun j => ht (a j).property
  choose z hz hval using h
  refine ⟨z, hz, ?_⟩
  simp only [hval]
  exact hi.comp a a.injective

omit [DecidableEq V] in
private theorem pure_continuous : Continuous (pureState (q := q)) := by
  refine continuous_pi fun x => continuous_finsetProd univ fun v _ => ?_
  exact (continuous_apply (x v)).comp (continuous_apply v)

/-- Finitely many continuous branches preserve linear independence near the base point. -/
theorem nearby [Fintype J] {z : J → Factors q}
    (hi : LinearIndependent ℂ (fun j => pureState (z j)))
    (h : ∀ j, ∃ Z : (I → Vec q) → Factors q, ContinuousAt Z c₀ ∧ Z c₀ = z j ∧
      ∀ᶠ c in 𝓝 c₀, pureState (Z c) ∈ solution e (rows q e c)) :
    ∀ᶠ c in 𝓝 c₀, HasPureFamily J e (rows q e c) := by
  choose Z hZ hval hm using h
  have hcont : ContinuousAt (fun c j => pureState (Z j c)) c₀ :=
    continuousAt_pi.mpr fun j => pure_continuous.continuousAt.comp (hZ j)
  have hli : LinearIndependent ℂ (fun j => pureState (Z j c₀)) := by
    simpa only [hval] using hi
  filter_upwards [hcont.eventually hli.eventually, eventually_all.mpr hm] with c hc hc'
  exact ⟨fun j => Z j c, hc', hc⟩

variable [Fintype I]

/-- Transfer a local criterion for independent products to an algebraic open set. -/
theorem polynomial_iff [Fintype J] (p : Prop)
    (h : ∀ᶠ c in 𝓝 c₀, HasPureFamily J e (rows q e c) ↔ p) :
    ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec q, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        (HasPureFamily J e (rows q e c) ↔ p) := by
  have hc : Continuous (Function.curry : (I × Word q → ℂ) → I → Vec q) :=
    continuous_pi fun i => continuous_pi fun x => continuous_apply (i, x)
  have hx : ∀ᶠ x in 𝓝 (Function.uncurry c₀),
      HasPureFamily J e (rows q e (Function.curry x)) ↔ p :=
    (hc.continuousAt (x := Function.uncurry c₀)).eventually
      (p := fun c => HasPureFamily J e (rows q e c) ↔ p) h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hx
  obtain ⟨P, hP, hp⟩ := generic_projection_iff (system q e J) p
    ⟨U, ho, ⟨_, hu⟩, fun x hxu => (exists_iff x).trans (hU hxu)⟩
  exact ⟨P, hP, fun c hpc => (exists_iff (Function.uncurry c)).symm.trans (hp _ hpc)⟩

/-- Independent products in a Euclidean neighborhood give a Zariski generic family. -/
theorem polynomial [Fintype J]
    (h : ∀ᶠ c in 𝓝 c₀, HasPureFamily J e (rows q e c)) :
    ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec q, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        HasPureFamily J e (rows q e c) := by
  simpa only [iff_true] using polynomial_iff True (h.mono fun _ hc => iff_true_intro hc)

/-- A spanning set of products with continuous solution branches at a special
parameter gives at least as many independent products generically. -/
theorem of_branches
    (hs : solution e c₀ = Submodule.span ℂ {ψ | ∃ z, p z ∧ pureState z = ψ})
    (h : ∀ z, p z → ∃ Z : (I → Vec q) → Factors q, ContinuousAt Z c₀ ∧ Z c₀ = z ∧
      ∀ᶠ c in 𝓝 c₀, pureState (Z c) ∈ solution e (rows q e c)) :
    ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec q, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        HasPureFamily (Fin (dim e c₀)) e (rows q e c) := by
  obtain ⟨z, hz, hi⟩ := select_basis hs
  exact polynomial (nearby hi fun j => h _ (hz j))

end HasPureFamily
end Quantum3SAT.LocalDim
