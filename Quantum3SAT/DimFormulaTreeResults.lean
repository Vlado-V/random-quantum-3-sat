/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaDimensions
public import Quantum3SAT.DimFormulaTreeCases

/-!
# Generic kernels on incidence pseudoforests

The two generic models have the dimension reported by the rooted recursion.
More generally, the induced edge bound suffices for the alternating formula
and product spanning simultaneously on every subfamily.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

/-- A principal open in each model suffices for every subfamily of a
pseudoforest at once. The two models have the same dimension formula. -/
theorem IncidencePseudoforest.generic_subfamilies (h : IncidencePseudoforest e) :
    ∃ (P : MvPolynomial (I × Word V) ℂ) (Q : MvPolynomial (I × V × Bit) ℂ),
      P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := rows d (fun i => c i.1)
          Spanned d b ∧ (dim d b : ℤ) = formula d) ∧
      (∀ f : I → V → LocalVec, MvPolynomial.eval (factorVars f) Q ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := prodRows d (fun i => f i.1)
          Spanned d b ∧ (dim d b : ℤ) = formula d) := by
  obtain ⟨P, hP, hg⟩ := h.sparse.generic_subfamilies
  obtain ⟨Q, hQ, hp⟩ := h.sparse.generic_product_subfamilies
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · intro c hc S
    obtain ⟨hs, hd⟩ := hg c hc S
    refine ⟨hs, ?_⟩
    rw [hd]
    exact (h.sparse.comp (Function.Embedding.subtype (· ∈ S))).generic_dims.2.1
  · intro f hf S
    obtain ⟨hs, hd⟩ := hp f hf S
    refine ⟨hs, ?_⟩
    rw [hd]
    obtain ⟨heq, hd', _⟩ := (h.sparse.comp (Function.Embedding.subtype (· ∈ S))).generic_dims
    rw [heq] at hd'
    exact hd'

/-- The first message gives both generic dimensions. Its positivity supplies
a satisfying state and hence an SDR. -/
theorem ForestMessage.dimensions {R : Finset V} {a : TreeMessage}
    (h : ForestMessage e univ univ R a) :
    (gDim e : ℤ) = a.D ∧ (pDim e : ℤ) = a.D ∧ SDR e := by
  obtain ⟨heq, hd, hg, _⟩ := h.sparse.generic_dims
  have h₁ := hd.trans h.formula_eq
  have hpos := h.positive.1.trans h.positive.2
  exact ⟨h₁, heq ▸ h₁, hg.mp (by omega)⟩

/-- For a graph tree each generic dimension is one more than the number of sites. -/
theorem ForestMessage.graph_dimensions {r : V} {a : TreeMessage}
    (h : ForestMessage e univ univ {r} a) (h₂ : ∀ i, (e i).card = 2) :
    gDim e = Fintype.card V + 1 ∧ pDim e = Fintype.card V + 1 := by
  obtain ⟨hg, hp, _⟩ := h.dimensions
  have hd := (h.graph_tree (card_singleton _) (fun i _ => h₂ i)).1
  rw [card_univ] at hd
  omega

/-- The uniform star formula in both models. Here `k` counts sites other than
the center in each clause. -/
theorem uniform_star_dimensions (e : I → Finset V) (r : V) {k : ℕ} (hk : 0 < k)
    (hr : ∀ i, r ∈ e i) (hc : ∀ i, (e i).card = k + 1)
    (hd : ∀ i j, i ≠ j → Disjoint ((e i).erase r) ((e j).erase r))
    (hs : ∀ v, v ≠ r → ∃ i, v ∈ e i) :
    gDim e = pDim e ∧ (gDim e : ℚ) = (2 ^ k - 1) ^ Fintype.card I *
      (2 + (Fintype.card I : ℚ) / (2 ^ k - 1)) := by
  have hcover : insert r (univ.biUnion fun i => (e i).erase r) = univ := by
    apply eq_univ_of_forall
    intro v
    by_cases hv : v = r
    · exact mem_insert.mpr (Or.inl hv)
    obtain ⟨i, hi⟩ := hs v hv
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr ⟨hv, hi⟩⟩)
  obtain ⟨a, ha⟩ := ForestMessage.star e r univ (fun i _ => hr i)
    (fun i _ => by rw [hc]; omega) (fun i _ j _ => hd i j)
  rw [hcover] at ha
  refine ⟨ha.sparse.generic_dims.1, ?_⟩
  have hvalue := ha.uniform_star (fun i _ => hr i) (fun i _ => hc i)
  rw [card_univ, ← ha.dimensions.1, Int.cast_natCast] at hvalue
  exact hvalue

end Quantum3SAT
