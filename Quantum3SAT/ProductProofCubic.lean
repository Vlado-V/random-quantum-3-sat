/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofCubicLift
public import Quantum3SAT.ProductProofCubicStep
public import Quantum3SAT.CubicDataHall
public import Quantum3SAT.GenericCubic
public import Quantum3SAT.GenericCore

/-!
# The exact obstruction for qubit constraints of arity at most three

In either model, failure of product spanning forces an admissible subfamily
with exactly one fewer heavy sites than clauses. The equality case of the
incidence count is handled by labelling active sites by a perfect matching,
applying the cubic theorem, and restoring the isolated qubits.
-/

@[expose] public section
namespace Quantum3SAT
open Finset MvPolynomial
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

private theorem dense_triple_case (V : Type) [Fintype V] [DecidableEq V] :
    ProductKernel.DenseTripleCase V := by
  intro J _ _ d g ho hf har hd hc
  obtain ⟨hc', hd', a, ha, hu⟩ := cubic_matching har hd hc
  obtain ⟨p, he, hop, hcp, hdp, hap, hfp⟩ :=
    cubic_normalize ho hf hc' hd' a ha hu
  exact ProductLift.spanned a he (cubic_spanned hop hcp hdp hap hfp)

/-- In arity at most three, the exact obstruction alone controls product spanning. -/
theorem product_spanned_of_no_obstruction (ho : NoObstruction e)
    (har : ∀ i, (e i).card ≤ 3) (hf : Transverse e f) : Spanned e (prodRows e f) :=
  ProductKernel.spanned_of_dense_triples (dense_triple_case V) ho hf har

theorem product_obstruction (har : ∀ i, (e i).card ≤ 3) (hf : Transverse e f)
    (h : ¬ Spanned e (prodRows e f)) :
    ∃ S : Finset I, 2 ≤ S.card ∧ (∀ v, deg e S v ≠ 2) ∧
      (heavy e S).card + 1 = S.card := by
  by_contra hn
  apply h
  exact product_spanned_of_no_obstruction
    (fun S hS hd he => hn ⟨S, hS, hd, he⟩) har hf

/-- The joint kernel of generic full rows has a product basis in the
absence of the exact obstruction. -/
theorem NoObstruction.generic_kernel (ho : NoObstruction e) (har : ∀ i, (e i).card ≤ 3) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        Spanned e (rows e c) ∧ dim e (rows e c) = gDim e := by
  obtain ⟨f, hf⟩ := exists_transverse e
  exact (hf.generic_kernel (product_spanned_of_no_obstruction ho har hf)).2.2

/-- Both models have positive kernel dimension exactly in the presence of
an SDR when the exact obstruction is absent. -/
theorem NoObstruction.generic_dims (ho : NoObstruction e) (har : ∀ i, (e i).card ≤ 3) :
    gDim e = pDim e ∧ (0 < gDim e ↔ SDR e) ∧ (0 < pDim e ↔ SDR e) := by
  obtain ⟨f, hf⟩ := exists_transverse e
  have hp := product_spanned_of_no_obstruction ho har hf
  obtain ⟨hgp, hpd, _⟩ := hf.generic_kernel hp
  have hpos := hf.pos_iff_sdr hp
  exact ⟨hgp, by rwa [hgp, hpd], by rwa [hpd]⟩

/-- Failure of product spanning on a generic full instance reveals an
admissible subfamily with precisely one fewer heavy sites than clauses. -/
theorem generic_obstruction (har : ∀ i, (e i).card ≤ 3) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 → ¬ Spanned e (rows e c) →
        ∃ S : Finset I, 2 ≤ S.card ∧ (∀ v, deg e S v ≠ 2) ∧
          (heavy e S).card + 1 = S.card := by
  by_cases ho : NoObstruction e
  · obtain ⟨P, hn, hp⟩ := ho.generic_kernel har
    exact ⟨P, hn, fun c hc h => (h (hp c hc).1).elim⟩
  · unfold NoObstruction at ho
    push Not at ho
    exact ⟨1, one_ne_zero, fun _ _ _ => ho⟩

end Quantum3SAT
