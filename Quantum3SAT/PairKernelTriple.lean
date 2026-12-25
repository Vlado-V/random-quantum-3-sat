/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericPure
public import Quantum3SAT.DimFormulaDimensions

/-!
# Three copies of the same pair

For each product test place a vector in the kernel of one of the other
tests at each endpoint. Transversality ensures that this product separates
the chosen test from both others. The three tests are therefore independent
in four dimensions, while no nonzero product can satisfy all three.
-/

@[expose] public section
open Finset Module MvPolynomial
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

/-- Three indexed clauses on a single pair of qubits. -/
def TriplePair (e : I → Finset V) : Prop :=
  Fintype.card I = 3 ∧ Fintype.card V = 2 ∧ ∀ i, e i = univ

omit [Fintype I] in
/-- A product-spanned kernel is nonzero precisely if it contains a nonzero product. -/
theorem Spanned.pos_iff_pure {c : I → Vec V} (hs : Spanned e c) :
    0 < dim e c ↔ HasPureSolution e c := by
  refine ⟨fun hd => ?_, HasPureSolution.dim_pos⟩
  by_contra hn
  apply (Nat.ne_of_gt hd)
  apply Submodule.finrank_eq_zero.mpr
  rw [show solution e _ = _ from hs]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨hm, z, rfl⟩
  change pureState z = 0
  exact Classical.byContradiction (fun hne => hn ⟨z, hm, hne⟩)

namespace TriplePair

omit [DecidableEq V] in
theorem no_sdr (h : TriplePair e) : ¬ SDR e := by
  rintro ⟨a, ha, _⟩
  have hi := Fintype.card_le_of_injective a ha
  rw [h.1, h.2.1] at hi
  omega

private theorem rank_nullity (h : TriplePair e) (c : I → Vec V) :
    finrank ℂ (LinearMap.range (Matrix.of c).mulVecLin) + dim e c = 4 := by
  have hk : solution e c = LinearMap.ker (Matrix.of c).mulVecLin := by
    ext ψ
    rw [mem_solution, LinearMap.mem_ker, funext_iff]
    simp only [h.2.2, lifted, mem_univ, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, forall_const, ↓reduceIte, Pi.zero_apply]
    rfl
  rw [dim, hk, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi,
    Fintype.card_fun, Fintype.card_fin, h.2.1]
  rfl

theorem dim_pos (h : TriplePair e) (c : I → Vec V) : 0 < dim e c := by
  have hr := (LinearMap.range (Matrix.of c).mulVecLin).finrank_le
  rw [Module.finrank_pi, h.1] at hr
  have hn := h.rank_nullity c
  omega

private theorem test_value (h : TriplePair e) (f : I → V → LocalVec) (z : V → LocalVec) (i : I) :
    (Matrix.of (prodRows e f)).mulVecLin (pureState z) i =
      ∏ v, pairing (f i v) (z v) := by
  have he := sum_lifted_prodRow_pure (e i) (f i) z (0 : Word V)
  change (∑ x, prodRow (e i) (f i) x * pureState z x) = _
  simpa [h.2.2, lifted] using he

/-- A product state on which just the designated test is nonzero. -/
theorem separate (h : TriplePair e) (hf : Transverse e f) (i : I) :
    ∃ z : V → LocalVec,
      (Matrix.of (prodRows e f)).mulVecLin (pureState z) i ≠ 0 ∧
      ∀ j, j ≠ i → (Matrix.of (prodRows e f)).mulVecLin (pureState z) j = 0 := by
  classical
  let b : V ≃ {j : I // j ≠ i} := Fintype.equivOfCardEq (by
    rw [h.2.1, Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, h.1])
  let z := fun v => annihilatorQubit (f (b v).val v)
  refine ⟨z, ?_, ?_⟩
  · rw [h.test_value]
    apply prod_ne_zero_iff.mpr
    intro v _
    have ht := hf.2 (b v).val i (b v).property v (by simp [h.2.2])
    have he : pairing (f i v) (z v) =
        f (b v).val v 0 * f i v 1 - f (b v).val v 1 * f i v 0 := by
      simp only [z, pairing, annihilatorQubit, ↓reduceIte, one_ne_zero]
      ring
    exact he.symm ▸ ht
  · intro j hj
    obtain ⟨v, hv⟩ := b.surjective ⟨j, hj⟩
    rw [h.test_value]
    exact prod_eq_zero (mem_univ v) (by simp [z, hv, pairing, annihilatorQubit, mul_comm])

theorem tests_surjective (h : TriplePair e) (hf : Transverse e f) :
    Function.Surjective (Matrix.of (prodRows e f)).mulVecLin := by
  classical
  let L := (Matrix.of (prodRows e f)).mulVecLin
  change Function.Surjective L
  choose z hn hz using h.separate hf
  intro y
  let ψ := fun i => pureState (z i)
  refine ⟨∑ i, (y i / L (ψ i) i) • ψ i, ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, sum_eq_single j]
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀]
    exact hn j
  · intro i _ hij
    rw [map_smul, Pi.smul_apply, smul_eq_mul, show L (ψ i) j = 0 from hz i j hij.symm, mul_zero]
  · simp

/-- Every transverse triple of product rows leaves one entangled line. -/
theorem transverse (h : TriplePair e) (hf : Transverse e f) :
    dim e (prodRows e f) = 1 ∧ ¬ HasPureSolution e (prodRows e f) ∧
      ¬ Spanned e (prodRows e f) := by
  have hn : ¬ HasPureSolution e (prodRows e f) := fun hp => h.no_sdr (hf.sdr_iff.mpr hp)
  have hd := h.rank_nullity (prodRows e f)
  rw [LinearMap.range_eq_top.mpr (h.tests_surjective hf), finrank_top, Module.finrank_pi,
    h.1] at hd
  exact ⟨by omega, hn, fun hs => hn (hs.pos_iff_pure.mp (h.dim_pos _))⟩

theorem minima (h : TriplePair e) : gDim e = 1 ∧ pDim e = 1 := by
  obtain ⟨c, hc⟩ := exists_gDim e
  obtain ⟨f, hf⟩ := exists_transverse e
  have hl := h.dim_pos (rows e c)
  rw [hc] at hl
  have hu := (pDim_le e f).trans (h.transverse hf).1.le
  have hm := gDim_le_pDim e
  omega

/-- A generic triple of full rows also leaves one entangled line. -/
theorem generic (h : TriplePair e) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        dim e (rows e c) = 1 ∧ ¬ HasPureSolution e (rows e c) ∧ ¬ Spanned e (rows e c) := by
  obtain ⟨P, hp, hd⟩ := gDim_polynomial e
  obtain ⟨Q, hq, hw⟩ := generic_pure_iff_sdr e
  refine ⟨P * Q, mul_ne_zero hp hq, ?_⟩
  intro c hc
  rw [map_mul, mul_ne_zero_iff] at hc
  have hn := mt (hw c hc.2).mp h.no_sdr
  exact ⟨(hd c hc.1).trans h.minima.1, hn, fun hs => hn (hs.pos_iff_pure.mp (h.dim_pos _))⟩

end TriplePair
end Quantum3SAT
