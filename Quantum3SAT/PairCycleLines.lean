/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairCycle
public import Quantum3SAT.DimFormulaLineCount
public import Quantum3SAT.MinorsActive

/-!
# The two product lines of a connected unicyclic component

Each model has a basis containing precisely one representative of each of
the two product lines. For factorizable tests the assertion holds throughout
the transverse locus. The open sets use only the actual clause coordinates.
-/

@[expose] public section
open MvPolynomial
open scoped Classical

namespace Quantum3SAT

variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V}

/-- Exactly `n` product lines, whose representatives form a basis of the solution space. -/
def ProductLineBasis (n : ℕ) (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ z : Fin n → V → LocalVec, AllProductLines e c z ∧
    LinearIndependent ℂ (fun j => pureState (z j)) ∧
    solution e c = Submodule.span ℂ (Set.range fun j => pureState (z j))

private theorem reindex_basis {J : Type} {z : J → V → LocalVec} {n : ℕ}
    (a : Fin n ≃ J) (hl : AllProductLines e c z)
    (hi : LinearIndependent ℂ (fun j => pureState (z j)))
    (hs : solution e c = Submodule.span ℂ (Set.range fun j => pureState (z j))) :
    ProductLineBasis n e c := by
  have hi' := hi.comp a a.injective
  refine ⟨z ∘ a, ⟨.of_linearIndependent (fun j => hl.1.1 (a j)) hi', ?_⟩, hi', ?_⟩
  · intro w hw hn
    obtain ⟨j, hj, hu⟩ := hl.2 w hw hn
    refine ⟨a.symm j, by simpa using hj, fun k hk => ?_⟩
    exact a.injective ((hu (a k) hk).trans (a.apply_symm_apply j).symm)
  · change solution e c = Submodule.span ℂ (Set.range ((fun j => pureState (z j)) ∘ a))
    rw [Set.range_comp, a.surjective.range_eq, Set.image_univ, hs]

variable [Fintype I] [DecidableEq I]

theorem PairConnected.cycle_dimensions (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) :
    gDim e = 2 ∧ pDim e = 2 := by
  simpa only [hc.sdrCount_cycle hp h] using hp.sparse.square_dims h

theorem PairConnected.cycle_transverse_line_basis (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) {f : I → V → LocalVec} (ht : Transverse e f) :
    ProductLineBasis 2 e (prodRows e f) := by
  have hn := (card_representative e).trans (hc.sdrCount_cycle hp h)
  obtain ⟨hl, hi, hs⟩ := hp.sparse.square_transverse_line_basis ht h
  exact reindex_basis (Fintype.equivFinOfCardEq hn).symm hl hi hs

theorem PairConnected.cycle_generic_line_basis (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) :
    ∃ P : MvPolynomial (LocalIndex e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray e, eval (localRead e c) P ≠ 0 →
        ProductLineBasis 2 e (activeRows e c) := by
  obtain ⟨p, hp', hb⟩ := hp.sparse.square_generic_line_basis h
  obtain ⟨P, hP, hd⟩ := local_active_polynomial e hp'
  refine ⟨P, hP, fun c hc' => ?_⟩
  obtain ⟨a, ha, hv⟩ := hd c hc'
  rw [← ha, ← hc.sdrCount_cycle hp h]
  exact hb a hv

theorem PairConnected.cycle_product_line_basis (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) :
    ∃ P : MvPolynomial (FactorIndex e) ℂ, P ≠ 0 ∧
      ∀ f : FactorArray e, eval (factorRead e f) P ≠ 0 →
        ProductLineBasis 2 e (activeProdRows e f) := by
  obtain ⟨P, hP, ht⟩ := transverse_active_polynomial e
  refine ⟨P, hP, fun f hf => ?_⟩
  rw [← prodRows_activeFactors]
  exact hc.cycle_transverse_line_basis hp h (ht f hf)

end Quantum3SAT
