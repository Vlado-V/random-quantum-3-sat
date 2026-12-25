/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanLiftBasic
public import Quantum3SAT.FanGeneric
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Generic failure of product spanning on embedded flowers -/
@[expose] public section
open MvPolynomial
namespace Quantum3SAT
variable {I V : Type} [Fintype V] [DecidableEq V]

/-- Pull the five-site polynomial back through the zero slice of the three
selected clauses. Distinct original variables remain distinct under renaming. -/
theorem flower_generic_failure (e : I → Finset V) (a : Fin 3 ↪ I) (b : Flower.Site ↪ V)
    (h : ∀ i, e (a i) = (Flower.edge i).map b) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧ ∀ c : I → Vec V,
      MvPolynomial.eval (Function.uncurry c) P ≠ 0 → ¬ Spanned (e ∘ a) (rows (e ∘ a) (c ∘ a)) := by
  obtain ⟨P, hp, hf⟩ := Flower.generic_failure
  let k := a.prodMap (FanLift.pad b)
  refine ⟨rename k P, ?_, ?_⟩
  · exact fun hz => hp (rename_injective k k.injective (hz.trans (map_zero _).symm))
  · intro c hc hs
    rw [eval_rename] at hc
    let q : Fin 3 → Vec Flower.Site := fun i => c (a i) ∘ FanLift.pad b
    apply hf q hc
    refine FanLift.spanned b (e := e ∘ a) h ?_ hs
    intro i x
    change localize (e (a i)) (c (a i)) (FanLift.pad b x) =
      localize (Flower.edge i) (c (a i) ∘ FanLift.pad b) x
    rw [h i, FanLift.localize_pad]

/-- In the product model the selected coordinates are the local factors at
the five embedded sites. -/
theorem flower_product_failure (e : I → Finset V) (a : Fin 3 ↪ I) (b : Flower.Site ↪ V)
    (h : ∀ i, e (a i) = (Flower.edge i).map b) :
    ∃ P : MvPolynomial (I × V × Bit) ℂ, P ≠ 0 ∧ ∀ f : I → V → LocalVec,
      MvPolynomial.eval (factorVars f) P ≠ 0 → ¬ Spanned (e ∘ a) (prodRows (e ∘ a) (f ∘ a)) := by
  obtain ⟨P, hp, hf⟩ := Flower.product_failure
  let k := a.prodMap (b.prodMap (Function.Embedding.refl Bit))
  refine ⟨rename k P, ?_, ?_⟩
  · exact fun hz => hp (rename_injective k k.injective (hz.trans (map_zero _).symm))
  · intro f hh hs
    rw [eval_rename] at hh
    let g : Fin 3 → Flower.Site → LocalVec := fun i => f (a i) ∘ b
    apply hf g hh
    refine FanLift.spanned b (e := e ∘ a) h ?_ hs
    intro i x
    change prodRow (e (a i)) (f (a i)) (FanLift.pad b x) =
      prodRow (Flower.edge i) (f (a i) ∘ b) x
    rw [h i, FanLift.prodRow_pad]

end Quantum3SAT
