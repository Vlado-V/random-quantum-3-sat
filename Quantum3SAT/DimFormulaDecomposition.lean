/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaSum

/-!
# Decomposition of the generic kernel over a square subsystem

For full coefficients we intersect the open set giving minimal dimension
with the pullback of the principal open for the square subsystem. For
product coefficients transversality descends to the subsystem directly.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators

namespace Quantum3SAT
namespace SquareBlock

variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {J : Finset I} {U : Finset V}

/-- Product factors restricted to the core. -/
def coreFactors (J : Finset I) (U : Finset V) (f : I → V → LocalVec) :
    J → U → LocalVec :=
  fun i v => f i.val v.val

omit [Fintype V] in
theorem core_transverse {f : I → V → LocalVec} (h : Transverse e f)
    (J : Finset I) (U : Finset V) :
    Transverse (blockSupports e J U) (coreFactors J U f) := by
  constructor
  · intro i v hv
    exact h.1 i.val v.val (mem_subtype.mp hv)
  · intro i j hij v hv
    obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
    exact h.2 i.val j.val (mt Subtype.ext hij) v.val
      (mem_inter.mpr ⟨mem_subtype.mp hvi, mem_subtype.mp hvj⟩)

theorem core_product (hs : ∀ i ∈ J, e i ⊆ U) (f : I → V → LocalVec) :
    rows (blockSupports e J U) (coreData J U (prodRows e f)) =
      prodRows (blockSupports e J U) (coreFactors J U f) := by
  have heq : coreData J U (prodRows e f) =
      prodRows (blockSupports e J U) (coreFactors J U f) := by
    funext i x
    symm
    unfold coreData prodRows prodRow
    refine prod_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
    · exact fun _ hv => mem_subtype.mp hv
    · exact fun _ _ _ _ he => Subtype.ext he
    · exact fun v hv => ⟨⟨v, hs i.val i.property hv⟩, mem_subtype.mpr hv, rfl⟩
    · intro v _
      rw [joinWord_left]
      rfl
  rw [heq, rows_prodRows]

private def coreCoords (J : Finset I) (U : Finset V) : J × Word U → I × Word V :=
  fun p => (p.1.val, joinWord U p.2 0)

private theorem coreCoords_injective (J : Finset I) (U : Finset V) :
    Function.Injective (coreCoords J U) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) ?_
  funext v
  have he : joinWord U x 0 = joinWord U y 0 := congrArg Prod.snd h
  exact (joinWord_left U x 0 v).symm.trans ((congrFun he v.val).trans (joinWord_left U y 0 v))

open MvPolynomial
variable [Fintype I] [DecidableEq I]

/-- The generic full model splits as a direct sum of the tensor products
with all the core lines. Each residual kernel has the generic dimension. -/
theorem generic_decomposition (h : Sparse e) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ∃ z : Fin (sdrCount (blockSupports e J U)) → U → LocalVec, Decomposition e J U c z := by
  have hc' : Fintype.card J = Fintype.card U := by simpa using hc
  obtain ⟨P, hp, hd⟩ := gDim_polynomial e
  obtain ⟨Q, hq, hbasis⟩ := (h.blockSupports J U).square_generic_line_basis hc'
  have hQ : rename (coreCoords J U) Q ≠ 0 :=
    fun h' => hq (rename_injective _ (coreCoords_injective J U) (h'.trans (map_zero _).symm))
  refine ⟨P * rename (coreCoords J U) Q, mul_ne_zero hp hQ, ?_⟩
  intro c hv
  rw [map_mul, mul_ne_zero_iff, eval_rename] at hv
  obtain ⟨z, hz, hi, hb⟩ := hbasis (coreData J U c) hv.2
  exact ⟨z, decompose h hs hc (hd c hv.1) hz hi hb (Fintype.card_fin _)⟩

/-- At transverse product coefficients, the summands are indexed explicitly
by the matchings of the square subsystem. -/
theorem transverse_decomposition (h : Sparse e) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) {f : I → V → LocalVec}
    (ht : Transverse e f) :
    ∃ z : Representative (blockSupports e J U) → U → LocalVec,
      Decomposition e J U (prodRows e f) z := by
  have hc' : Fintype.card J = Fintype.card U := by simpa using hc
  obtain ⟨hz, hi, hb⟩ := (h.blockSupports J U).square_transverse_line_basis
    (core_transverse ht J U) hc'
  have hd : dim e (rows e (prodRows e f)) = gDim e := by
    rw [rows_prodRows, (h.transverse_kernel ht).2, h.generic_dims.1]
  rw [← core_product hs f] at hz hb
  exact ⟨_, decompose h hs hc hd hz hi hb (card_representative _)⟩

/-- A principal open condition on the factors suffices for the product model. -/
theorem generic_product_decomposition (h : Sparse e) (J : Finset I) (U : Finset V)
    (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card) :
    ∃ P : MvPolynomial (I × V × Bit) ℂ, P ≠ 0 ∧
      ∀ f : I → V → LocalVec, eval (factorVars f) P ≠ 0 →
        ∃ z : Representative (blockSupports e J U) → U → LocalVec,
          Decomposition e J U (prodRows e f) z := by
  obtain ⟨P, hp, ht⟩ := transverse_polynomial I V
  exact ⟨P, hp, fun f hf => transverse_decomposition h J U hs hc (ht f hf e)⟩

end SquareBlock
end Quantum3SAT
