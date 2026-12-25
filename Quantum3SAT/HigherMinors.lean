/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherMinorsBasic
public import Mathlib.Data.Fintype.EquivFin

/-!
# General position at all sites

For each set of at most `q v` clauses choose the same number of coordinates
at the site `v`. The selected square minor is a nonzero polynomial, since its
entries may be specialized to an identity matrix. Their product certifies
general position simultaneously for every family of supports.
-/

@[expose] public section

open Finset Filter MvPolynomial

namespace Quantum3SAT.LocalDim

variable {V I : Type}

/-- One local minor. No consistency between different identity matrix
specializations is needed to establish nonvanishing of their product. -/
private theorem site_minor (q : V → ℕ) (v : V) (S : Finset I) :
    ∃ p : MvPolynomial (I × (Σ u, Fin (q u))) ℂ, p ≠ 0 ∧
      ∀ f : I → Factors q, eval (factorVars f) p ≠ 0 → S.card ≤ q v →
        LinearIndependent ℂ (fun i : S => f i.val v) := by
  classical
  by_cases h : S.card ≤ q v
  · obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥S ≤ Fintype.card (Fin (q v)) by simpa using h)
    let j : ↥S × ↥S → I × (Σ u, Fin (q u)) := fun t => (t.1.val, ⟨v, r t.2⟩)
    have hj : Function.Injective j := by
      rintro ⟨i, k⟩ ⟨i', k'⟩ he
      have hi : i.val = i'.val := congrArg Prod.fst he
      have hk : (⟨v, r k⟩ : Σ u, Fin (q u)) = ⟨v, r k'⟩ := congrArg Prod.snd he
      exact Prod.ext (Subtype.ext hi) (r.injective (eq_of_heq (Sigma.mk.inj_iff.mp hk).2))
    let A : Matrix ↥S ↥S (MvPolynomial (I × (Σ u, Fin (q u))) ℂ) :=
      Matrix.of fun i k => X (j (i, k))
    refine ⟨A.det, ?_, ?_⟩
    · let y := Function.extend j (fun t => if t.1 = t.2 then (1 : ℂ) else 0) 0
      have hy : (eval y).mapMatrix A = 1 := by
        ext i k
        change eval y (X (j (i, k))) = _
        rw [eval_X, Matrix.one_apply]
        exact hj.extend_apply _ _ _
      intro hz
      have he := RingHom.map_det (eval y) A
      rw [hy, Matrix.det_one, hz, map_zero] at he
      exact zero_ne_one he
    · intro f hf _
      let π : (Fin (q v) → ℂ) →ₗ[ℂ] (↥S → ℂ) :=
        { toFun := fun z i => z (r i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let B : Matrix ↥S ↥S ℂ := Matrix.of fun i k => f i.val v (r k)
      have he : (eval (factorVars f)).mapMatrix A = B := by
        ext i k
        exact eval_X _
      rw [RingHom.map_det, he] at hf
      exact LinearIndependent.of_comp π (Matrix.linearIndependent_rows_of_det_ne_zero hf)
  · exact ⟨1, one_ne_zero, fun _ _ h' => (h h').elim⟩

variable [Fintype V]

theorem generalPosition_polynomial (I : Type) [Fintype I] (q : V → ℕ) :
    ∃ p : MvPolynomial (I × (Σ v, Fin (q v))) ℂ, p ≠ 0 ∧
      ∀ f : I → Factors q, eval (factorVars f) p ≠ 0 →
        ∀ e : I → Finset V, GeneralPosition e f := by
  classical
  choose p hp he using fun v (S : Finset I) => site_minor q v S
  refine ⟨∏ v, ∏ S, p v S, ?_, ?_⟩
  · exact prod_ne_zero_iff.mpr fun v _ => prod_ne_zero_iff.mpr fun S _ => hp v S
  · intro f hf e v S _ hS
    simp only [map_prod, prod_ne_zero_iff, mem_univ, forall_const] at hf
    exact he v S f (hf v S) hS

variable [Fintype I]

theorem exists_generalPosition (q : V → ℕ) (e : I → Finset V) :
    ∃ f : I → Factors q, GeneralPosition e f := by
  obtain ⟨p, hp, h⟩ := generalPosition_polynomial I q
  obtain ⟨f, hf⟩ := exists_eval_ne_zero factorVars factorVars_surjective hp
  exact ⟨f, h f hf e⟩

theorem eventually_generalPosition (q : V → ℕ) :
    ∀ᶠ f : I → Factors q in denseOpen _, ∀ e : I → Finset V, GeneralPosition e f := by
  obtain ⟨p, hp, h⟩ := generalPosition_polynomial I q
  exact (eventually_nonzero_factor hp).mono h

end Quantum3SAT.LocalDim
