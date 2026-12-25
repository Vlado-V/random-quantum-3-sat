/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbProduct
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-!
# Marginal laws of uniform lists

Restriction to any embedded index set preserves the uniform law for
independent labels and for samples drawn without replacement. The second
assertion follows from transitivity of label permutations on embeddings.
-/

@[expose] public section

open Finset Filter Topology
namespace Quantum3SAT

variable {Ω A I J : Type} [Fintype Ω] [Fintype A] {m b : ℕ}

theorem pr_left [Nonempty A] (P : Ω → Prop) :
    pr (fun w : Ω × A => P w.1) = pr P := by
  classical
  rw [pr_eq_sum, pr_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have ha : (Fintype.card A : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [← mul_div_mul_right (∑ w : Ω, if P w then (1 : ℝ) else 0) (Fintype.card Ω : ℝ) ha,
    Finset.sum_mul]
  apply congrArg (fun a => a / ((Fintype.card Ω : ℝ) * Fintype.card A))
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P w <;> simp [hw]

/-- A map with equivalent fibers sends uniform input to uniform output. -/
theorem pr_map_of_equiv_fibers [Nonempty Ω] (f : Ω → A)
    (h : ∀ a b, Nonempty ({x // f x = a} ≃ {x // f x = b})) (P : A → Prop) :
    pr (fun x => P (f x)) = pr P := by
  classical
  let x₀ : Ω := Classical.arbitrary Ω
  let B := {x // f x = f x₀}
  have : Nonempty B := ⟨⟨x₀, rfl⟩⟩
  let e (a : A) : B ≃ {x // f x = a} := Classical.choice (h _ _)
  let E := ((Equiv.sigmaEquivProd A B).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv f)
  rw [← pr_equiv E (fun x => P (f x)), ← pr_left (A := B) P]
  apply pr_congr
  intro w
  change P (f (e w.1 w.2).1) ↔ P w.1
  rw [(e w.1 w.2).2]

variable [Fintype I] [Fintype J]

/-- Restricting independent uniform labels to the image of an embedding. -/
theorem pr_sublist [Nonempty Ω] [DecidableEq I] [DecidableEq J]
    (u : I ↪ J) (P : (I → Ω) → Prop) :
    pr (fun w : J → Ω => P (w ∘ u)) = pr P := by
  classical
  let K := ↥(Set.range u)ᶜ
  let s : I ⊕ K ≃ J :=
    ((Equiv.ofInjective u u.injective).sumCongr (Equiv.refl K)).trans
      (Equiv.Set.sumCompl (Set.range u))
  let e := (s.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.sumArrowEquivProdArrow I K Ω)
  exact (pr_equiv e (fun w => P w.1)).trans (pr_left P)

theorem pr_prefix [Nonempty Ω] (h : m ≤ b) (P : (Fin m → Ω) → Prop) :
    pr (fun w : Fin b → Ω => P (fun i => w (Fin.castLE h i))) = pr P :=
  pr_sublist (Fin.castLEEmb h) P

/-- Every sublist of a uniform ordered sample without replacement is uniform. -/
theorem pr_embedding_sublist (u : I ↪ J) (hb : Fintype.card J ≤ Fintype.card Ω)
    (P : (I ↪ Ω) → Prop) :
    pr (fun w : J ↪ Ω => P (u.trans w)) = pr P := by
  have : Nonempty (J ↪ Ω) := Function.Embedding.nonempty_of_card_le hb
  apply pr_map_of_equiv_fibers (fun w : J ↪ Ω => u.trans w)
  intro a b
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
  refine ⟨Equiv.subtypeEquiv (Equiv.embeddingCongr (Equiv.refl J) σ) ?_⟩
  intro w
  constructor
  · intro h
    apply Function.Embedding.ext
    intro i
    exact (congrArg σ (DFunLike.congr_fun h i)).trans (hσ i)
  · intro h
    apply Function.Embedding.ext
    intro i
    exact σ.injective ((DFunLike.congr_fun h i).trans (hσ i).symm)

theorem pr_embedding_prefix (h : m ≤ b) (hb : b ≤ Fintype.card Ω) (P : (Fin m → Ω) → Prop) :
    pr (fun w : Fin b ↪ Ω => P (fun i => w (Fin.castLE h i))) =
      pr (fun w : Fin m ↪ Ω => P w) :=
  pr_embedding_sublist (Fin.castLEEmb h) (by simpa only [Fintype.card_fin] using hb)
    (fun w : Fin m ↪ Ω => P w)

end Quantum3SAT
