/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherMinors
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Principal opens in the coefficient spaces of nonuniform sites

Local coordinates are words on the support of a particular clause, and
one-site coordinates are indexed by actual incidences. An affine section
through a good padded array keeps the certificate nonzero on these smaller
spaces.
-/

@[expose] public section

open Finset MvPolynomial

namespace Quantum3SAT.LocalDim

variable {V I : Type}

abbrev LocalArray (q : V → ℕ) (e : I → Finset V) :=
  ∀ i, Word (fun v : ↥(e i) => q v.val) → ℂ
abbrev FactorArray (q : V → ℕ) (e : I → Finset V) :=
  ∀ i, ∀ v : ↥(e i), Fin (q v.val) → ℂ
abbrev LocalIndex (q : V → ℕ) (e : I → Finset V) := Σ i, Word (fun v : ↥(e i) => q v.val)
abbrev FactorIndex (q : V → ℕ) (e : I → Finset V) := Σ i, Σ v : ↥(e i), Fin (q v.val)

noncomputable def localRead (q : V → ℕ) (e : I → Finset V) :
    LocalArray q e →ₗ[ℝ] (LocalIndex q e → ℂ) where
  toFun c j := c j.1 j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def factorRead (q : V → ℕ) (e : I → Finset V) :
    FactorArray q e →ₗ[ℝ] (FactorIndex q e → ℂ) where
  toFun f j := f j.1 j.2.1 j.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localRead_surjective (q : V → ℕ) (e : I → Finset V) :
    Function.Surjective (localRead q e) :=
  fun x => ⟨fun i w => x ⟨i, w⟩, rfl⟩

theorem factorRead_surjective (q : V → ℕ) (e : I → Finset V) :
    Function.Surjective (factorRead q e) :=
  fun x => ⟨fun i v b => x ⟨i, v, b⟩, rfl⟩

def activeRows (q : V → ℕ) (e : I → Finset V) (c : LocalArray q e) : I → Vec q :=
  fun i w => c i (fun v => w v.val)

noncomputable def activeProdRows (q : V → ℕ) (e : I → Finset V) (f : FactorArray q e) :
    I → Vec q :=
  fun i w => ∏ v : ↥(e i), f i v (w v.val)

private theorem eval_substitution {σ τ : Type} (x : τ → ℂ)
    (k : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    eval x (bind₁ k p) = eval (fun j => eval x (k j)) p :=
  eval₂Hom_bind₁ (RingHom.id ℂ) x k p

variable [DecidableEq V]

noncomputable def activeFactors (q : V → ℕ) (e : I → Finset V) (f : FactorArray q e) :
    I → Factors q :=
  fun i v => if h : v ∈ e i then f i ⟨v, h⟩ else 0

omit [DecidableEq V] in
theorem prodRows_of_active (q : V → ℕ) (e : I → Finset V) (f : FactorArray q e)
    (g : I → Factors q)
    (h : ∀ i (v : ↥(e i)), g i v.val = f i v) :
    prodRows e g = activeProdRows q e f := by
  funext i w
  rw [prodRows, ← Finset.prod_attach (e i)]
  exact prod_congr rfl fun v _ => congrFun (h i v) _

theorem prodRows_activeFactors (q : V → ℕ) (e : I → Finset V) (f : FactorArray q e) :
    prodRows e (activeFactors q e f) = activeProdRows q e f :=
  prodRows_of_active q e f _ fun i v => by simp [activeFactors, v.property]

/-- Descend an arbitrary principal open condition to true local coordinates.
The conclusion supplies a padded witness to the original condition. -/
theorem local_active_polynomial (q : V → ℕ) (e : I → Finset V)
    {p : MvPolynomial (I × Word q) ℂ}
    (hp : p ≠ 0) :
    ∃ Q : MvPolynomial (LocalIndex q e) ℂ, Q ≠ 0 ∧
      ∀ a : LocalArray q e, eval (localRead q e a) Q ≠ 0 →
        ∃ c : I → Vec q, rows q e c = activeRows q e a ∧
          eval (Function.uncurry c) p ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero localVars localVars_surjective hp
  let trim (i : I) (w : Word q) : Word q :=
    fun v => if v ∈ e i then w v else ⟨0, Nat.zero_lt_of_lt (w v).isLt⟩
  let rest (i : I) (w : Word q) (v : ↥(e i)) := w v.val
  have hf (i : I) : Function.FactorsThrough (fun w => y i (trim i w)) (rest i) := by
    intro x z h
    refine congrArg (y i) (funext fun v => ?_)
    by_cases hv : v ∈ e i
    · simpa [trim, hv, rest] using congrFun h ⟨v, hv⟩
    · simp [trim, hv]
  let b : LocalArray q e :=
    fun i => Function.extend (rest i) (fun w => y i (trim i w)) 0
  let lift (a : LocalArray q e) (i : I) (w : Word q) :=
    a i (rest i w) + (y i w - y i (trim i w))
  have hb : lift b = y := by
    funext i w
    simp only [lift, b, (hf i).extend_apply]
    exact add_sub_cancel _ _
  have hl (a : LocalArray q e) : rows q e (lift a) = activeRows q e a := by
    funext i w
    have he : trim i (trim i w) = trim i w := by
      funext v
      by_cases h : v ∈ e i <;> simp [trim, h]
    change a i (fun v => trim i w v.val) + (y i (trim i w) - y i (trim i (trim i w))) = _
    rw [he, sub_self, add_zero]
    exact congrArg (a i) (funext fun v => by simp [trim, v.property])
  let k (j : I × Word q) : MvPolynomial (LocalIndex q e) ℂ :=
    X ⟨j.1, fun v => j.2 v.val⟩ + C (y j.1 j.2 - y j.1 (trim j.1 j.2))
  have he (a : LocalArray q e) :
      eval (localRead q e a) (bind₁ k p) = eval (Function.uncurry (lift a)) p := by
    simp only [eval_substitution, k, map_add, eval_X, eval_C]
    rfl
  refine ⟨bind₁ k p, ?_, fun a ha => ⟨lift a, hl a, (he a) ▸ ha⟩⟩
  intro h
  have hz := he b
  rw [h, map_zero, hb] at hz
  exact hy hz.symm

/-- Descend a principal open condition to the factor coordinates of each incidence. -/
theorem factor_active_polynomial (q : V → ℕ) (e : I → Finset V)
    {p : MvPolynomial (I × (Σ v, Fin (q v))) ℂ}
    (hp : p ≠ 0) :
    ∃ Q : MvPolynomial (FactorIndex q e) ℂ, Q ≠ 0 ∧
      ∀ a : FactorArray q e, eval (factorRead q e a) Q ≠ 0 →
        ∃ f : I → Factors q, (∀ i (v : ↥(e i)), f i v.val = a i v) ∧
          eval (factorVars f) p ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero factorVars factorVars_surjective hp
  let b : FactorArray q e := fun i v => y i v.val
  let lift (a : FactorArray q e) (i : I) (v : V) :=
    if h : v ∈ e i then a i ⟨v, h⟩ else y i v
  have hb : lift b = y := by
    funext i v
    simp [lift, b]
  let k (j : I × (Σ v, Fin (q v))) : MvPolynomial (FactorIndex q e) ℂ :=
    if h : j.2.1 ∈ e j.1 then X ⟨j.1, ⟨j.2.1, h⟩, j.2.2⟩ else C (y j.1 j.2.1 j.2.2)
  have he (a : FactorArray q e) :
      eval (factorRead q e a) (bind₁ k p) = eval (factorVars (lift a)) p := by
    rw [eval_substitution]
    refine congrArg (fun x => eval x p) (funext fun j => ?_)
    by_cases h : j.2.1 ∈ e j.1 <;> simp [k, lift, factorRead, factorVars, h]
  refine ⟨bind₁ k p, ?_, fun a ha => ⟨lift a, ?_, (he a) ▸ ha⟩⟩
  · intro h
    have hz := he b
    rw [h, map_zero, hb] at hz
    exact hy hz.symm
  · intro i v
    simp [lift, v.property]

/-- Transfer any generic statement about localized rows to the unpadded model. -/
theorem generic_active_rows (q : V → ℕ) (e : I → Finset V) (P : (I → Vec q) → Prop)
    (h : ∃ p : MvPolynomial (I × Word q) ℂ, p ≠ 0 ∧
      ∀ c : I → Vec q, eval (Function.uncurry c) p ≠ 0 → P (rows q e c)) :
    ∃ p : MvPolynomial (LocalIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : LocalArray q e, eval (localRead q e a) p ≠ 0 → P (activeRows q e a) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨Q, hQ, k⟩ := local_active_polynomial q e hp
  refine ⟨Q, hQ, fun a ha => ?_⟩
  obtain ⟨c, hc, hc'⟩ := k a ha
  rw [← hc]
  exact hp' c hc'

/-- Transfer any generic statement about product rows to the actual incidences. -/
theorem generic_active_prodRows (q : V → ℕ) (e : I → Finset V) (P : (I → Vec q) → Prop)
    (h : ∃ p : MvPolynomial (I × (Σ v, Fin (q v))) ℂ, p ≠ 0 ∧
      ∀ f : I → Factors q, eval (factorVars f) p ≠ 0 → P (prodRows e f)) :
    ∃ p : MvPolynomial (FactorIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : FactorArray q e, eval (factorRead q e a) p ≠ 0 → P (activeProdRows q e a) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨Q, hQ, k⟩ := factor_active_polynomial q e hp
  refine ⟨Q, hQ, fun a ha => ?_⟩
  obtain ⟨f, hf, hf'⟩ := k a ha
  rw [← prodRows_of_active q e a f hf]
  exact hp' f hf'

theorem GeneralPosition.of_active {q : V → ℕ} {e : I → Finset V}
    {f : I → Factors q} (h : GeneralPosition e f) (a : FactorArray q e)
    (hf : ∀ i (v : ↥(e i)), f i v.val = a i v) :
    GeneralPosition e (activeFactors q e a) := by
  intro v S hs hc
  have he : (fun i : S => activeFactors q e a i.val v) = (fun i : S => f i.val v) := by
    funext i
    have hv := hs i.val i.property
    simp only [activeFactors, hv, ↓reduceDIte]
    exact (hf i.val ⟨v, hv⟩).symm
  rw [he]
  exact h v S hs hc

/-- Retain general position as well as the polynomial condition on the rows. -/
theorem generic_active_factors (q : V → ℕ) (e : I → Finset V) (P : (I → Vec q) → Prop)
    (h : ∃ p : MvPolynomial (I × (Σ v, Fin (q v))) ℂ, p ≠ 0 ∧
      ∀ f : I → Factors q, eval (factorVars f) p ≠ 0 →
        GeneralPosition e f ∧ P (prodRows e f)) :
    ∃ p : MvPolynomial (FactorIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : FactorArray q e, eval (factorRead q e a) p ≠ 0 →
        GeneralPosition e (activeFactors q e a) ∧ P (activeProdRows q e a) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨Q, hQ, k⟩ := factor_active_polynomial q e hp
  refine ⟨Q, hQ, fun a ha => ?_⟩
  obtain ⟨f, hf, hf'⟩ := k a ha
  rw [← prodRows_of_active q e a f hf]
  exact ⟨(hp' f hf').1.of_active a hf, (hp' f hf').2⟩

variable [Fintype V] [Fintype I]

theorem generalPosition_active_polynomial (q : V → ℕ) (e : I → Finset V) :
    ∃ p : MvPolynomial (FactorIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : FactorArray q e, eval (factorRead q e a) p ≠ 0 →
        GeneralPosition e (activeFactors q e a) := by
  obtain ⟨p, hp, h⟩ := generalPosition_polynomial I q
  obtain ⟨Q, hQ, k⟩ := factor_active_polynomial q e hp
  refine ⟨Q, hQ, fun a ha => ?_⟩
  obtain ⟨f, hf, hf'⟩ := k a ha
  exact (h f hf' e).of_active a hf

theorem gDim_active_polynomial (q : V → ℕ) (e : I → Finset V) :
    ∃ p : MvPolynomial (LocalIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : LocalArray q e, eval (localRead q e a) p ≠ 0 →
        dim e (activeRows q e a) = gDim q e :=
  generic_active_rows q e (fun c => dim e c = gDim q e) (gDim_polynomial q e)

theorem pDim_active_polynomial (q : V → ℕ) (e : I → Finset V) :
    ∃ p : MvPolynomial (FactorIndex q e) ℂ, p ≠ 0 ∧
      ∀ a : FactorArray q e, eval (factorRead q e a) p ≠ 0 →
        dim e (activeProdRows q e a) = pDim q e :=
  generic_active_prodRows q e (fun c => dim e c = pDim q e) (pDim_polynomial q e)

end Quantum3SAT.LocalDim
