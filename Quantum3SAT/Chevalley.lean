/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Generic solvability of polynomial systems

The projection to the parameter space of a polynomial system is constructible.
Over an integral domain, membership in a constructible set agrees with membership
of the generic point on some principal open. A Euclidean open set of complex
solutions then determines the answer at that point.
-/

@[expose] public section

open Topology MvPolynomial

namespace Quantum3SAT

/-- On a principal open containing the generic point of an integral affine scheme,
a given constructible condition is constant. -/
private theorem constructible_constant {R : Type*} [CommRing R] [IsDomain R]
    {s : Set (PrimeSpectrum R)} (hs : IsConstructible s) :
    ∃ f : R, f ≠ 0 ∧ ∀ x : PrimeSpectrum R, f ∉ x.asIdeal → (x ∈ s ↔ ⊥ ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨1, one_ne_zero, fun _ _ => Iff.rfl⟩
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hx
    have hf : f ≠ 0 := by
      intro h
      exact (PrimeSpectrum.mem_basicOpen f x).mp hxf (h ▸ x.asIdeal.zero_mem)
    have hbot : (⊥ : PrimeSpectrum R) ∈ U := by
      apply hfU
      simpa only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot,
        Ideal.mem_bot] using hf
    exact ⟨f, hf, fun y hy => iff_of_true (hfU ((PrimeSpectrum.mem_basicOpen f y).mpr hy)) hbot⟩
  | union s _ t _ ihs iht =>
    obtain ⟨f, hf, hs⟩ := ihs
    obtain ⟨g, hg, ht⟩ := iht
    refine ⟨f * g, mul_ne_zero hf hg, fun x hx => ?_⟩
    exact or_congr (hs x (fun h => hx (x.asIdeal.mul_mem_right g h)))
      (ht x (fun h => hx (x.asIdeal.mul_mem_left f h)))
  | compl s _ ih =>
    obtain ⟨f, hf, hs⟩ := ih
    exact ⟨f, hf, fun x hx => not_congr (hs x hx)⟩

section Projection

variable {K α β γ : Type} [Field K]

private theorem mem_point_iff (x : α → K) (p : MvPolynomial α K) :
    p ∈ (pointToPoint (k := K) x).asIdeal ↔ eval x p = 0 :=
  mem_vanishingIdeal_singleton_iff x p

/-- Include the parameter variables into the polynomial ring of the joint system. -/
private noncomputable def includeParams (K α β : Type) [Field K] :
    MvPolynomial α K →+* MvPolynomial (α ⊕ β) K :=
  (rename Sum.inl).toRingHom

private theorem projected_constructible [Finite α] [Finite β] [Finite γ]
    (F : γ → MvPolynomial (α ⊕ β) K) :
    IsConstructible (PrimeSpectrum.comap (includeParams K α β) ''
      PrimeSpectrum.zeroLocus (Set.range F)) := by
  apply PrimeSpectrum.isConstructible_comap_image
  · apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial α K))
    have hcomp : (includeParams K α β).comp (algebraMap K (MvPolynomial α K)) =
        algebraMap K (MvPolynomial (α ⊕ β) K) :=
      (rename (R := K) (Sum.inl : α → α ⊕ β)).comp_algebraMap
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance
  · rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_range F)).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The weak Nullstellensatz converts a prime in a fiber into a tuple of solutions.
The parameter equations are retained when extending the prime to a maximal ideal. -/
private theorem point_mem_projection_iff [IsAlgClosed K] [Finite α] [Finite β]
    (F : γ → MvPolynomial (α ⊕ β) K) (x : α → K) :
    pointToPoint (k := K) x ∈ PrimeSpectrum.comap (includeParams K α β) ''
      PrimeSpectrum.zeroLocus (Set.range F) ↔
    ∃ y : β → K, ∀ i, eval (Sum.elim x y) (F i) = 0 := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨z, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    have hz (q : MvPolynomial (α ⊕ β) K) (hq : q ∈ p.asIdeal) : eval z q = 0 :=
      (mem_point_iff z q).mp (hpM hq)
    have hx (a : α) : z (Sum.inl a) = x a := by
      have h : X a - C (x a) ∈ (pointToPoint (k := K) x).asIdeal := by
        rw [mem_point_iff]
        simp
      rw [← he, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at h
      simpa [includeParams, eval_rename, sub_eq_zero] using hz _ h
    refine ⟨z ∘ Sum.inr, ?_⟩
    have hzx : Sum.elim x (z ∘ Sum.inr) = z := by
      funext a
      cases a with
      | inl a => exact (hx a).symm
      | inr _ => rfl
    rw [hzx]
    exact fun i => hz _ ((PrimeSpectrum.mem_zeroLocus _ _).mp hp (Set.mem_range_self i))
  · rintro ⟨y, hy⟩
    refine ⟨pointToPoint (k := K) (Sum.elim x y), ?_, ?_⟩
    · rw [PrimeSpectrum.mem_zeroLocus]
      rintro _ ⟨i, rfl⟩
      exact (mem_point_iff _ _).mpr (hy i)
    · apply PrimeSpectrum.ext
      ext q
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_point_iff, mem_point_iff]
      change eval (Sum.elim x y) (rename Sum.inl q) = 0 ↔ _
      rw [eval_rename]
      rfl

end Projection

/-- A nonzero polynomial cannot vanish on an open complex ball.
Each coordinate ranges over an infinite set, so polynomial extensionality applies. -/
private theorem nonzero_on_open {α : Type} [Fintype α] {U : Set (α → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (P : MvPolynomial α ℂ) (hP : P ≠ 0) :
    ∃ x ∈ U, eval x P ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  rw [ball_pi x hr] at hball
  by_contra! h
  apply hP
  apply MvPolynomial.funext_set (fun a => Metric.ball (x a) r)
    (fun a => infinite_of_mem_nhds (x a) (Metric.ball_mem_nhds _ hr))
  intro y hy
  rw [h y (hball hy), map_zero]

/-- The solvability of a finite polynomial system agrees with a fixed proposition
on a nonempty principal open if it does so in a nonempty Euclidean open set.
This treats solvability and nonsolvability symmetrically. -/
theorem generic_projection_iff {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : γ → MvPolynomial (α ⊕ β) ℂ) (p : Prop)
    (h : ∃ U : Set (α → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, (∃ y : β → ℂ, ∀ i, eval (Sum.elim x y) (F i) = 0) ↔ p) :
    ∃ P : MvPolynomial α ℂ, P ≠ 0 ∧ ∀ x : α → ℂ, eval x P ≠ 0 →
      ((∃ y : β → ℂ, ∀ i, eval (Sum.elim x y) (F i) = 0) ↔ p) := by
  obtain ⟨P, hP, hconst⟩ := constructible_constant (projected_constructible F)
  obtain ⟨U, hU, hne, hsol⟩ := h
  obtain ⟨x, hx, hxP⟩ := nonzero_on_open hU hne P hP
  refine ⟨P, hP, fun z hz => ?_⟩
  rw [← point_mem_projection_iff F z, hconst _ (mt (mem_point_iff z P).mp hz),
    ← hconst _ (mt (mem_point_iff x P).mp hxP), point_mem_projection_iff F x]
  exact hsol x hx

/-- A finite complex polynomial system solvable throughout a nonempty Euclidean open
set of parameters has a solution outside a proper algebraic hypersurface. -/
theorem generic_projection {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : γ → MvPolynomial (α ⊕ β) ℂ)
    (h : ∃ U : Set (α → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∃ y : β → ℂ, ∀ i, eval (Sum.elim x y) (F i) = 0) :
    ∃ P : MvPolynomial α ℂ, P ≠ 0 ∧ ∀ x : α → ℂ, eval x P ≠ 0 →
      ∃ y : β → ℂ, ∀ i, eval (Sum.elim x y) (F i) = 0 := by
  obtain ⟨U, hU, hne, hsol⟩ := h
  simpa only [iff_true] using generic_projection_iff F True
    ⟨U, hU, hne, fun x hx => iff_true_intro (hsol x hx)⟩

end Quantum3SAT
