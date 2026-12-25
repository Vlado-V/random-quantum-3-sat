/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherGeneric

/-!
# Simultaneous certificates for all subfamilies

The local parameter spaces are indexed by dependent sums. Restriction to a
subfamily deletes entire summands. The polynomial for each subfamily thus
pulls back to a nonzero polynomial on the full family. Their product certifies
all conclusions at once, including for families that have obstructions.
-/
@[expose] public section

open Finset MvPolynomial
open scoped BigOperators Classical

namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V} {b : I → Vec q} {n : ℕ}

/-- The conclusions of the obstruction and dimension theorems for one instance.
The minimum `n` is taken over the chosen clause model. -/
structure KernelFacts (e : I → Finset V) (b : I → Vec q) (n : ℕ) : Prop where
  minimal : dim e b = n
  pure : HasPureSolution e b ↔ CapSDR q e
  positive : Spanned e b → (0 < dim e b ↔ CapSDR q e)
  obstruction : ¬ Spanned e b →
    ∃ F : Finset I, 2 ≤ F.card ∧ admissible q e F ∧ heavySum q e F + 1 = F.card
  exact_dim : Strong q e → (dim e b : ℚ) = formula q e

private theorem kernelFacts (hq : Good q) (hn : n = gDim q e ∨ n = pDim q e)
    (hd : dim e b = n) (hp : HasPureSolution e b ↔ CapSDR q e)
    (ho : ¬ Spanned e b →
      ∃ F : Finset I, 2 ≤ F.card ∧ admissible q e F ∧ heavySum q e F + 1 = F.card) :
    KernelFacts e b n := by
  refine ⟨hd, hp, fun hs => hs.pos_iff_pure.trans hp, ho, fun hs => ?_⟩
  obtain ⟨he, hf, _⟩ := hs.generic_dims hq
  rw [hd, hn.elim id (fun h => h.trans he.symm), hf]

private theorem simultaneous {B : Type} (A : I → Type) (read : B → (Σ i, A i) → ℂ)
    (H : B → Finset I → Prop)
    (h : ∀ S : Finset I, ∃ P : MvPolynomial (Σ i : S, A i.val) ℂ, P ≠ 0 ∧
      ∀ b : B, eval (fun j => read b ⟨j.1.val, j.2⟩) P ≠ 0 → H b S) :
    ∃ P : MvPolynomial (Σ i, A i) ℂ, P ≠ 0 ∧
      ∀ b : B, eval (read b) P ≠ 0 → ∀ S : Finset I, H b S := by
  choose P hP h using h
  let a (S : Finset I) : (Σ i : S, A i.val) ↪ Σ i, A i :=
    Function.Embedding.sigmaMap (Function.Embedding.subtype (· ∈ S))
      (fun i => Function.Embedding.refl (A i.val))
  refine ⟨∏ S, rename (a S) (P S), prod_ne_zero_iff.mpr ?_, ?_⟩
  · exact fun S _ hz =>
      hP S (rename_injective (a S) (a S).injective (hz.trans (map_zero _).symm))
  · intro b hb S
    rw [map_prod, prod_ne_zero_iff] at hb
    have hS := hb S (mem_univ S)
    rw [eval_rename] at hS
    exact h S b hS

/-- One principal open works for every restriction of the general clauses. -/
theorem generic_subfamilies (hq : Good q) (e : I → Finset V) :
    ∃ P : MvPolynomial (LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray q e, eval (localRead q e c) P ≠ 0 →
        ∀ S : Finset I, let d := fun i : S => e i.val
          KernelFacts d (fun i => activeRows q e c i.val) (gDim q d) := by
  refine simultaneous (fun i => Word (fun v : ↥(e i) => q v.val)) (localRead q e)
    (fun c S => let d := fun i : S => e i.val
      KernelFacts d (fun i => activeRows q e c i.val) (gDim q d)) ?_
  intro S
  let d := fun i : S => e i.val
  obtain ⟨P, hp, hd⟩ := gDim_active_polynomial q d
  obtain ⟨Q, hq', hu⟩ := generic_active_pure_iff_capSDR q d
  obtain ⟨R, hr, ho⟩ := generic_obstruction hq d
  refine ⟨P * (Q * R), mul_ne_zero hp (mul_ne_zero hq' hr), fun c hc => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hc
  let a : LocalArray q d := fun i => c i.val
  exact kernelFacts hq (Or.inl rfl) (hd a hc.1) (hu a hc.2.1) (ho a hc.2.2)

/-- The same simultaneous statement in independent one-site coordinates. -/
theorem generic_product_subfamilies (hq : Good q) (e : I → Finset V) :
    ∃ P : MvPolynomial (FactorIndex q e) ℂ, P ≠ 0 ∧
      ∀ f : FactorArray q e, eval (factorRead q e f) P ≠ 0 →
        ∀ S : Finset I, let d := fun i : S => e i.val
          KernelFacts d (fun i => activeProdRows q e f i.val) (pDim q d) := by
  refine simultaneous (fun i => Σ v : ↥(e i), Fin (q v.val)) (factorRead q e)
    (fun f S => let d := fun i : S => e i.val
      KernelFacts d (fun i => activeProdRows q e f i.val) (pDim q d)) ?_
  intro S
  let d := fun i : S => e i.val
  obtain ⟨P, hp, hd⟩ := pDim_active_polynomial q d
  obtain ⟨Q, hq', hg⟩ := generalPosition_active_polynomial q d
  refine ⟨P * Q, mul_ne_zero hp hq', fun f hf => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hf
  let a : FactorArray q d := fun i => f i.val
  have h := hg a hf.2
  refine kernelFacts hq (Or.inr rfl) (hd a hf.1) ?_ ?_
  · rw [← prodRows_activeFactors]
    exact (capSDR_iff_pure h).symm
  · rw [← prodRows_activeFactors]
    exact h.obstruction hq

end Quantum3SAT.LocalDim
