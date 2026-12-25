/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaRepresentatives
public import Quantum3SAT.Generic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Dimensions and bases on square subsystems

These consequences of the alternating formula apply to both models. In a
transverse product instance one can identify every product line explicitly
from the unique clause assigned to each site.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

open scoped Classical

/-- For a square sparse family, both generic dimensions count matchings. -/
theorem Sparse.square_dims (hs : Sparse e) (hc : Fintype.card I = Fintype.card V) :
    gDim e = sdrCount e ∧ pDim e = sdrCount e := by
  obtain ⟨hgp, hd, _⟩ := hs.generic_dims
  have h := Int.natCast_inj.mp (hd.trans (formula_square e hc))
  exact ⟨h, hgp.symm.trans h⟩

/-- The same square factor multiplies residual dimension in either model. -/
theorem Sparse.square_factor_dims (h : Sparse e) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    gDim e = sdrCount (Quantum3SAT.blockSupports e J U) *
      gDim (Quantum3SAT.blockSupports e Jᶜ Uᶜ) ∧
    pDim e = sdrCount (Quantum3SAT.blockSupports e J U) *
      pDim (Quantum3SAT.blockSupports e Jᶜ Uᶜ) := by
  obtain ⟨he, hd, _⟩ := h.generic_dims
  obtain ⟨he', hd', _⟩ := (h.blockSupports Jᶜ Uᶜ).generic_dims
  rw [← he, ← he', and_self]
  apply Int.natCast_inj.mp
  rw [Int.natCast_mul, hd, hd', formula_square_factor e J U hs hc]

omit [Fintype I] [DecidableEq I] in
/-- Extract a basis of the specified size from the spanning product family. -/
theorem Spanned.basis {c : I → Vec V} {n : ℕ} (hs : Spanned e c) (hd : dim e c = n) :
    ∃ z : Fin n → V → LocalVec, LinearIndependent ℂ (fun j => pureState (z j)) ∧
      solution e c = Submodule.span ℂ (Set.range fun j => pureState (z j)) := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ
    {ψ | ψ ∈ solution e c ∧ ∃ z, pureState z = ψ}
  let _ : Finite t := hi.finite
  let _ := Fintype.ofFinite t
  have hr : Set.range ((↑) : t → Vec V) = t := by ext; simp
  have heq : solution e c = Submodule.span ℂ t := hs.trans he.symm
  have hcard : Fintype.card t = n := by
    rw [← hd, dim, heq, ← finrank_span_eq_card hi, hr]
  let a := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun j => (ht (a j).property).2
  refine ⟨z, ?_, ?_⟩
  · simp only [hz]
    exact hi.comp a a.injective
  · simp only [hz]
    rw [show (fun j => (a j).val) = ((↑) : t → Vec V) ∘ a from rfl,
      Set.range_comp, a.surjective.range_eq, Set.image_univ, hr, heq]

/-- Generic full clauses on a square subsystem have a product basis indexed
by a set of the same cardinality as the set of SDRs. -/
theorem Sparse.square_generic_basis (hs : Sparse e) (hc : Fintype.card I = Fintype.card V) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        ∃ z : Fin (sdrCount e) → V → LocalVec,
          LinearIndependent ℂ (fun j => pureState (z j)) ∧
          solution e (rows e c) = Submodule.span ℂ (Set.range fun j => pureState (z j)) := by
  obtain ⟨P, hP, h⟩ := hs.generic_kernel
  refine ⟨P, hP, fun c hv => ?_⟩
  obtain ⟨hp, hd⟩ := h c hv
  exact hp.basis (hd.trans (hs.square_dims hc).1)

/-- An SDR with its injectivity and incidence proofs attached. -/
abbrev Representative (e : I → Finset V) :=
  {a : I → V // Function.Injective a ∧ ∀ i, a i ∈ e i}

theorem card_representative (e : I → Finset V) :
    Fintype.card (Representative e) = sdrCount e := by
  simp only [Representative, Fintype.card_subtype, sdrCount]

/-- A vector on the kernel line of a covector on a qubit. -/
def annihilatorQubit (u : LocalVec) : LocalVec :=
  fun b => if b = 0 then -u 1 else u 0

private theorem annihilatorQubit_ne_zero {u : LocalVec} (hu : u ≠ 0) : annihilatorQubit u ≠ 0 := by
  intro h
  apply hu
  apply funext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa [annihilatorQubit] using congrFun h 1
  · simpa [annihilatorQubit] using congrFun h 0

private theorem annihilatorQubit_pairing (u : LocalVec) : pairing u (annihilatorQubit u) = 0 := by
  simp [annihilatorQubit, pairing, mul_comm]

private theorem annihilatorQubit_spans {u z : LocalVec} (hu : u ≠ 0) (hz : pairing u z = 0) :
    ∃ c : ℂ, z = c • annihilatorQubit u := by
  unfold pairing at hz
  by_cases h : u 0 = 0
  · have h' : u 1 ≠ 0 := by
      intro h'
      exact hu (funext (Fin.forall_fin_two.mpr ⟨h, h'⟩))
    have h₁ : z 1 = 0 := by simpa [h, h'] using hz
    refine ⟨-z 0 / u 1, funext (Fin.forall_fin_two.mpr ?_)⟩
    simp [annihilatorQubit, h, h₁, h']
  · refine ⟨z 1 / u 0, funext (Fin.forall_fin_two.mpr ?_)⟩
    simp [annihilatorQubit, h]
    field_simp
    linear_combination hz

omit [DecidableEq I] [DecidableEq V] in
theorem Representative.surjective_of_square (hc : Fintype.card I = Fintype.card V) (a : Representative e) :
    Function.Surjective a.val :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨a.property.1, hc⟩).2

/-- Local kernel lines assigned by a perfect matching. -/
noncomputable def matchingState (f : I → V → LocalVec)
    (hc : Fintype.card I = Fintype.card V) (a : Representative e) : V → LocalVec :=
  fun v => annihilatorQubit (f (Function.surjInv (Representative.surjective_of_square hc a) v) v)

variable {f : I → V → LocalVec}

omit [DecidableEq I] in
theorem Transverse.matchingState_mem (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) (a : Representative e) :
    pureState (matchingState f hc a) ∈ solution e (prodRows e f) := by
  have hmatch (i) : matchingState f hc a (a.val i) = annihilatorQubit (f i (a.val i)) := by
    unfold matchingState
    rw [a.property.1 (Function.surjInv_eq (Representative.surjective_of_square hc a) (a.val i))]
  have hn (v) : matchingState f hc a v ≠ 0 := by
    obtain ⟨i, rfl⟩ := Representative.surjective_of_square hc a v
    rw [hmatch]
    exact annihilatorQubit_ne_zero (ht.1 i _ (a.property.2 i))
  apply (pure_mem_prod_iff hn).mpr
  intro i
  exact ⟨a.val i, a.property.2 i, by rw [hmatch, annihilatorQubit_pairing]⟩

omit [DecidableEq I] in
/-- Every nonzero product solution for transverse square data lies on the line
of one of the matchings. -/
theorem Transverse.matchingState_cover (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) {z : V → LocalVec}
    (hz : pureState z ≠ 0) (h : pureState z ∈ solution e (prodRows e f)) :
    ∃ (a : Representative e) (c : ℂ), pureState z = c • pureState (matchingState f hc a) := by
  obtain ⟨b, hb, hi, hp⟩ := ht.extract_sdr (pureState_ne_zero_iff.mp hz) h
  let a : Representative e := ⟨b, hb, hi⟩
  have hprop (v) : ∃ c : ℂ, z v = c • matchingState f hc a v := by
    obtain ⟨i, rfl⟩ := Representative.surjective_of_square hc a v
    unfold matchingState
    rw [a.property.1 (Function.surjInv_eq (Representative.surjective_of_square hc a) (a.val i))]
    exact annihilatorQubit_spans (ht.1 i _ (hi i)) (hp i)
  choose c hc' using hprop
  refine ⟨a, ∏ v, c v, ?_⟩
  funext x
  simp only [pureState, hc', Pi.smul_apply, smul_eq_mul, prod_mul_distrib]

/-- For the transverse product model *all* product lines form a basis. -/
theorem Sparse.square_matching_basis (hs : Sparse e) (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) :
    LinearIndependent ℂ (fun a : Representative e => pureState (matchingState f hc a)) ∧
      solution e (prodRows e f) = Submodule.span ℂ
        (Set.range fun a : Representative e => pureState (matchingState f hc a)) := by
  obtain ⟨hp, hd⟩ := hs.transverse_kernel ht
  have heq : solution e (prodRows e f) = Submodule.span ℂ
      (Set.range fun a : Representative e => pureState (matchingState f hc a)) := by
    apply le_antisymm
    · rw [show solution e (prodRows e f) = _ from hp]
      apply Submodule.span_le.mpr
      rintro _ ⟨h, z, rfl⟩
      by_cases hz : pureState z = 0
      · rw [hz]
        exact Submodule.zero_mem _
      obtain ⟨a, c, ha⟩ := ht.matchingState_cover hc hz h
      rw [ha]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact ht.matchingState_mem hc a
  refine ⟨?_, heq⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← heq, card_representative]
  exact (hd.trans (hs.square_dims hc).2).symm

end Quantum3SAT
