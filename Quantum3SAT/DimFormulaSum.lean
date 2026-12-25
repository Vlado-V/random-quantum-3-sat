/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaContraction
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Internal direct sum over the core product lines

Tensoring by the distinct core basis vectors makes the residual kernels
independent. Each one has at least the residual generic dimension. The
factorization of the full dimension forces equality term by term, and
also forces the assembly map to be onto.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators

namespace Quantum3SAT
namespace SquareBlock

variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {J : Finset I} {U : Finset V}

open Module
variable [Fintype I] [DecidableEq I] {K : Type} [Fintype K]
  {z : K → U → LocalVec}

/-- Kernel of the shortened clauses after fixing one particular core product. -/
noncomputable def residualKernel (e : I → Finset V) (J : Finset I) (U : Finset V)
    (c : I → Vec V) (z : U → LocalVec) : Plane ↥(Uᶜ) :=
  solution (blockSupports e Jᶜ Uᶜ)
    (rows (blockSupports e Jᶜ Uᶜ) (residualData e J U c z))

/-- The full product-line decomposition, expressed by the linear equivalence
which takes a tuple of residual vectors to the sum of their tensors. -/
def Decomposition (e : I → Finset V) (J : Finset I) (U : Finset V)
    (c : I → Vec V) (z : K → U → LocalVec) : Prop :=
  let d := blockSupports e J U
  let d' := blockSupports e Jᶜ Uᶜ
  let c₀ := rows d (coreData J U c)
  AllProductLines d c₀ z ∧ LinearIndependent ℂ (fun k => pureState (z k)) ∧
    solution d c₀ = Submodule.span ℂ (Set.range fun k => pureState (z k)) ∧
    (∀ k, finrank ℂ (residualKernel e J U c (z k)) = gDim d') ∧
    ∃ L : ((k : K) → residualKernel e J U c (z k)) ≃ₗ[ℂ] solution e (rows e c),
      ∀ y, (L y).val = ∑ k, tensor U (pureState (z k)) (y k).val

private noncomputable def assemble (hs : ∀ i ∈ J, e i ⊆ U)
    (hz : DistinctProducts (blockSupports e J U)
      (rows (blockSupports e J U) (coreData J U c)) z) :
    ((k : K) → residualKernel e J U c (z k)) →ₗ[ℂ] solution e (rows e c) where
  toFun y := ⟨∑ k, tensor U (pureState (z k)) (y k).val,
    Submodule.sum_mem _ fun k _ =>
      (tensor_mem_iff hs (hz.2.1 k) (hz.1 k) _).mpr (y k).property⟩
  map_add' := by
    intro y w
    apply Subtype.ext
    funext x
    simp [tensor, mul_add, sum_add_distrib]
  map_smul' := by
    intro a y
    apply Subtype.ext
    funext x
    simp [tensor, mul_sum, mul_left_comm]

private theorem assemble_injective (hs : ∀ i ∈ J, e i ⊆ U)
    (hz : DistinctProducts (blockSupports e J U)
      (rows (blockSupports e J U) (coreData J U c)) z)
    (hi : LinearIndependent ℂ (fun k => pureState (z k))) :
    Function.Injective (assemble hs hz) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hsum : (∑ k, tensor U (pureState (z k)) (y k).val) = 0 :=
    congrArg Subtype.val hy
  funext k
  apply Subtype.ext
  funext u
  apply Fintype.linearIndependent_iff.mp hi (fun j => (y j).val u) _ k
  funext x
  have hw := congrFun hsum (joinWord U x u)
  simp only [Finset.sum_apply, tensor_join, Pi.zero_apply] at hw
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hw

/-- The dimension comparison uses the *minimum* over residual coefficients.
It does not require an independence assumption about the different contractions. -/
theorem decompose (h : Sparse e) (hs : ∀ i ∈ J, e i ⊆ U) (hc : J.card = U.card)
    (hd : dim e (rows e c) = gDim e)
    (hz : AllProductLines (blockSupports e J U)
      (rows (blockSupports e J U) (coreData J U c)) z)
    (hi : LinearIndependent ℂ (fun k => pureState (z k)))
    (hb : solution (blockSupports e J U) (rows (blockSupports e J U) (coreData J U c)) =
      Submodule.span ℂ (Set.range fun k => pureState (z k)))
    (hk : Fintype.card K = sdrCount (blockSupports e J U)) :
    Decomposition e J U c z := by
  let d := blockSupports e Jᶜ Uᶜ
  let L := assemble hs hz.1
  let Y (k) := residualKernel e J U c (z k)
  have hinj : Function.Injective L := assemble_injective hs hz.1 hi
  have hle (k : K) (_ : k ∈ univ) : gDim d ≤ finrank ℂ (Y k) :=
    gDim_le d (residualData e J U c (z k))
  have htotal : finrank ℂ (solution e (rows e c)) = ∑ _k : K, gDim d := by
    change dim e (rows e c) = _
    rw [hd, (h.square_factor_dims J U hs hc).1, sum_const, card_univ, hk, smul_eq_mul]
  have hrank : finrank ℂ ((k : K) → Y k) = finrank ℂ (solution e (rows e c)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
    rw [htotal, finrank_pi_fintype]
    exact sum_le_sum hle
  have hterm : ∀ k ∈ univ, gDim d = finrank ℂ (Y k) := by
    apply (sum_eq_sum_iff_of_le hle).mp
    rw [← htotal, ← finrank_pi_fintype, hrank]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  exact ⟨hz, hi, hb, fun k => (hterm k (mem_univ _)).symm,
    LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun _ => rfl⟩

end SquareBlock
end Quantum3SAT
