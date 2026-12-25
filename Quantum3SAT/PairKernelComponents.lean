/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelBlocks
public import Quantum3SAT.PairCycleLines
public import Quantum3SAT.DimFormulaPair

/-!
# Kernel dimensions of loopless multigraphs

A connected component with `t` sites contributes `t + 1` for a tree, two
for a single cycle (including a doubled edge), and zero for more cycles.
An isolated site is a one-vertex tree. The product over an empty set of
components is one.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V}

/-- Dimension of a connected component with `m` edges and `t` sites. -/
def pairFactor (m t : ℕ) : ℕ :=
  if m + 1 = t then t + 1 else if m = t then 2 else 0

/-- Multiply the dimensions over the distinct connected components. -/
noncomputable def pairRank (e : I → Finset V) : ℕ :=
  ∏ T ∈ pairComponents e, pairFactor (pairEdges e T).card T.card

/-- A connected component has at least `t - 1` edges. The two boundary
cases are trees and unicyclic components. More than `t` edges preclude an SDR. -/
theorem PairConnected.formula (hc : PairConnected e) (hp : PairFamily e) :
    Quantum3SAT.formula e = pairFactor (Fintype.card I) (Fintype.card V) := by
  have hl := hc.card_le hp
  unfold pairFactor
  split
  · rename_i ht
    simpa only [Nat.cast_add, Nat.cast_one] using hc.tree_formula hp ht
  split
  · rename_i he
    simpa using hc.formula_cycle hp he
  · have hn : ¬ SDR e := by
      rintro ⟨a, ha, _⟩
      have := Fintype.card_le_of_injective a ha
      omega
    simpa using formula_zero_of_not_sdr hn

/-- The signed formula factors into the explicit connected-component dimensions. -/
theorem PairFamily.formula (hp : PairFamily e) :
    Quantum3SAT.formula e = pairRank e := by
  rw [hp.factor, pairRank, Nat.cast_prod]
  refine prod_congr rfl fun T hT => ?_
  rw [(pairConnected_block hT).formula (hp.block T), Fintype.card_coe, Fintype.card_coe]

/-- Both coefficient models have the same generic rank and the same SDR criterion. -/
theorem PairFamily.generic_dims (hp : PairFamily e) :
    gDim e = pairRank e ∧ pDim e = pairRank e ∧ (0 < pairRank e ↔ SDR e) := by
  obtain ⟨hg, hf, hs, _⟩ := hp.sparse.generic_dims
  have hd : gDim e = pairRank e := Int.ofNat_inj.mp (hf.trans hp.formula)
  exact ⟨hd, hg.symm.trans hd, hd ▸ hs⟩

/-- A matching exists precisely when no component has more edges than vertices. -/
theorem PairFamily.sdr_iff (hp : PairFamily e) :
    SDR e ↔ ∀ T ∈ pairComponents e, (pairEdges e T).card ≤ T.card := by
  rw [← hp.generic_dims.2.2, Nat.pos_iff_ne_zero, pairRank, prod_ne_zero_iff]
  apply forall_congr'
  intro T
  apply forall_congr'
  intro hT
  have hl := (pairConnected_block hT).card_le (hp.block T)
  rw [Fintype.card_coe, Fintype.card_coe] at hl
  unfold pairFactor
  split_ifs <;> omega

/-- The model-independent subfamily conclusion, keeping the alternating
formula and its component evaluation side by side. -/
def PairSubfamilyRanks (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∀ S : Finset I, let d := fun i : S => e i.val
                  let b := fun i : S => c i.val
                  Spanned d b ∧ (dim d b : ℤ) = Quantum3SAT.formula d ∧
                    dim d b = pairRank d ∧ (0 < dim d b ↔ SDR d)

theorem SubfamilyRanks.pair (h : SubfamilyRanks e c) (hp : PairFamily e) :
    PairSubfamilyRanks e c := by
  intro S
  obtain ⟨hs, hd, hm⟩ := h S
  have hf := (hp.comp (Function.Embedding.subtype (· ∈ S))).formula
  exact ⟨hs, hd, Int.ofNat_inj.mp (hd.trans hf), hm⟩

/-- A single generic choice of rows works on all subgraphs. Every transverse
choice of product rows has the same property. -/
theorem PairFamily.simultaneous (hp : PairFamily e) :
    (∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        PairSubfamilyRanks e (rows e c)) ∧
    (∀ f : I → V → LocalVec, Transverse e f → PairSubfamilyRanks e (prodRows e f)) := by
  obtain ⟨⟨P, hn, hc⟩, hf⟩ := hp.uniformKernels
  exact ⟨⟨P, hn, fun c h => (hc c h).pair hp⟩, fun f h => (hf f h).pair hp⟩

end Quantum3SAT
