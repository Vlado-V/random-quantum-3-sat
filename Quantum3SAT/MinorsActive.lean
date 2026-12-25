/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransversePolynomial
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Principal open sets in the actual coefficient spaces

A general clause on a triple has eight free coefficients. A product clause
has two for each incidence. A polynomial in padded coordinates might vanish
identically under zero padding. Instead, pass an affine section through a
point where the polynomial does not vanish. This gives a nonzero certificate
in the free coefficients for any property of the localized rows.
-/

@[expose] public section

open Finset MvPolynomial

namespace Quantum3SAT

variable {V I : Type}

abbrev LocalArray (e : I → Finset V) := ∀ i, Word ↥(e i) → ℂ
abbrev FactorArray (e : I → Finset V) := ∀ i, ↥(e i) → LocalVec
abbrev LocalIndex (e : I → Finset V) := Σ i, Word ↥(e i)
abbrev FactorIndex (e : I → Finset V) := Σ i, ↥(e i) × Bit

noncomputable def localRead (e : I → Finset V) :
    LocalArray e →ₗ[ℝ] (LocalIndex e → ℂ) where
  toFun c j := c j.1 j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def factorRead (e : I → Finset V) :
    FactorArray e →ₗ[ℝ] (FactorIndex e → ℂ) where
  toFun f j := f j.1 j.2.1 j.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localRead_surjective (e : I → Finset V) : Function.Surjective (localRead e) :=
  fun x => ⟨fun i w => x ⟨i, w⟩, rfl⟩

theorem factorRead_surjective (e : I → Finset V) : Function.Surjective (factorRead e) :=
  fun x => ⟨fun i v b => x ⟨i, v, b⟩, rfl⟩

def activeRows (e : I → Finset V) (c : LocalArray e) : I → Vec V :=
  fun i w => c i (fun v => w v.val)

noncomputable def activeProdRows (e : I → Finset V) (f : FactorArray e) : I → Vec V :=
  fun i w => ∏ v : ↥(e i), f i v (w v.val)

private theorem eval_substitution {σ τ : Type} (x : τ → ℂ)
    (k : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    eval x (bind₁ k p) = eval (fun j => eval x (k j)) p :=
  eval₂Hom_bind₁ (RingHom.id ℂ) x k p

variable [DecidableEq V]

noncomputable def activeFactors (e : I → Finset V) (f : FactorArray e) : I → V → LocalVec :=
  fun i v => if h : v ∈ e i then f i ⟨v, h⟩ else 0

omit [DecidableEq V] in
theorem prodRows_of_active (e : I → Finset V) (f : FactorArray e) (g : I → V → LocalVec)
    (h : ∀ i (v : ↥(e i)), g i v.val = f i v) :
    prodRows e g = activeProdRows e f := by
  funext i w
  rw [prodRows, prodRow, ← Finset.prod_attach (e i)]
  exact prod_congr rfl fun v _ => congrFun (h i v) _

theorem prodRows_activeFactors (e : I → Finset V) (f : FactorArray e) :
    prodRows e (activeFactors e f) = activeProdRows e f :=
  prodRows_of_active e f _ fun i v => by simp [activeFactors, v.property]

/-- Descend an arbitrary principal open condition to true local coordinates.
The conclusion supplies a padded witness to the original condition. -/
theorem local_active_polynomial (e : I → Finset V) {p : MvPolynomial (I × Word V) ℂ}
    (hp : p ≠ 0) :
    ∃ q : MvPolynomial (LocalIndex e) ℂ, q ≠ 0 ∧
      ∀ a : LocalArray e, eval (localRead e a) q ≠ 0 →
        ∃ c : I → Vec V, rows e c = activeRows e a ∧ eval (Function.uncurry c) p ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero localVars localVars_surjective hp
  let trim (i : I) (w : Word V) : Word V := fun v => if v ∈ e i then w v else 0
  let ext (i : I) (w : Word ↥(e i)) : Word V :=
    fun v => if h : v ∈ e i then w ⟨v, h⟩ else 0
  let b : LocalArray e := fun i w => y i (ext i w)
  let lift (a : LocalArray e) (i : I) (w : Word V) :=
    a i (fun v => w v.val) + (y i w - y i (trim i w))
  have hb : lift b = y := by
    funext i w
    have he : ext i (fun v => w v.val) = trim i w := by
      funext v
      by_cases h : v ∈ e i <;> simp [ext, trim, h]
    simp [lift, b, he]
  have hl (a : LocalArray e) : rows e (lift a) = activeRows e a := by
    funext i w
    have he : trim i (trim i w) = trim i w := by
      funext v
      by_cases h : v ∈ e i <;> simp [trim, h]
    change a i (fun v => trim i w v.val) + (y i (trim i w) - y i (trim i (trim i w))) = _
    rw [he, sub_self, add_zero]
    exact congrArg (a i) (funext fun v => by simp [trim, v.property])
  let k (j : I × Word V) : MvPolynomial (LocalIndex e) ℂ :=
    X ⟨j.1, fun v => j.2 v.val⟩ + C (y j.1 j.2 - y j.1 (trim j.1 j.2))
  have he (a : LocalArray e) :
      eval (localRead e a) (bind₁ k p) = eval (Function.uncurry (lift a)) p := by
    simp only [eval_substitution, k, map_add, eval_X, eval_C]
    rfl
  refine ⟨bind₁ k p, ?_, fun a ha => ⟨lift a, hl a, (he a) ▸ ha⟩⟩
  intro h
  have hz := he b
  rw [h, map_zero, hb] at hz
  exact hy hz.symm

/-- Descend a principal open condition to the two coordinates per incidence. -/
theorem factor_active_polynomial (e : I → Finset V) {p : MvPolynomial (I × V × Bit) ℂ}
    (hp : p ≠ 0) :
    ∃ q : MvPolynomial (FactorIndex e) ℂ, q ≠ 0 ∧
      ∀ a : FactorArray e, eval (factorRead e a) q ≠ 0 →
        ∃ f : I → V → LocalVec, (∀ i (v : ↥(e i)), f i v.val = a i v) ∧
          eval (factorVars f) p ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_eval_ne_zero factorVars factorVars_surjective hp
  let b : FactorArray e := fun i v => y i v.val
  let lift (a : FactorArray e) (i : I) (v : V) :=
    if h : v ∈ e i then a i ⟨v, h⟩ else y i v
  have hb : lift b = y := by
    funext i v
    simp [lift, b]
  let k (j : I × V × Bit) : MvPolynomial (FactorIndex e) ℂ :=
    if h : j.2.1 ∈ e j.1 then X ⟨j.1, ⟨j.2.1, h⟩, j.2.2⟩ else C (y j.1 j.2.1 j.2.2)
  have he (a : FactorArray e) :
      eval (factorRead e a) (bind₁ k p) = eval (factorVars (lift a)) p := by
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

variable [Fintype V] [Fintype I]

/-- Generic dimension in the free local coefficients. -/
theorem gDim_active_polynomial (e : I → Finset V) :
    ∃ q : MvPolynomial (LocalIndex e) ℂ, q ≠ 0 ∧
      ∀ a : LocalArray e, eval (localRead e a) q ≠ 0 → dim e (activeRows e a) = gDim e := by
  obtain ⟨p, hp, h⟩ := gDim_polynomial e
  obtain ⟨q, hq, k⟩ := local_active_polynomial e hp
  refine ⟨q, hq, fun a ha => ?_⟩
  obtain ⟨c, hc, hc'⟩ := k a ha
  rw [← hc]
  exact h c hc'

/-- Generic dimension in the true incidence coordinates. -/
theorem pDim_active_polynomial (e : I → Finset V) :
    ∃ q : MvPolynomial (FactorIndex e) ℂ, q ≠ 0 ∧
      ∀ f : FactorArray e, eval (factorRead e f) q ≠ 0 →
        dim e (activeProdRows e f) = pDim e := by
  obtain ⟨p, hp, h⟩ := pDim_polynomial e
  obtain ⟨q, hq, k⟩ := factor_active_polynomial e hp
  refine ⟨q, hq, fun a ha => ?_⟩
  obtain ⟨f, hf, hf'⟩ := k a ha
  rw [← prodRows_of_active e a f hf]
  exact h f hf'

/-- Nonproportionality on every incidence holds generically, without
assigning genericity to any dummy one-site coordinates. -/
theorem transverse_active_polynomial (e : I → Finset V) :
    ∃ q : MvPolynomial (FactorIndex e) ℂ, q ≠ 0 ∧
      ∀ f : FactorArray e, eval (factorRead e f) q ≠ 0 →
        Transverse e (activeFactors e f) := by
  obtain ⟨p, hp, h⟩ := transverse_polynomial I V
  obtain ⟨q, hq, k⟩ := factor_active_polynomial e hp
  refine ⟨q, hq, fun a ha => ?_⟩
  obtain ⟨f, hf, hf'⟩ := k a ha
  have he (i : I) (v : V) (hv : v ∈ e i) : activeFactors e a i v = f i v := by
    simp only [activeFactors, hv, ↓reduceDIte]
    exact (hf i ⟨v, hv⟩).symm
  refine ⟨fun i v hv => ?_, fun i j hij v hv => ?_⟩
  · rw [he i v hv]
    exact (h f hf' e).1 i v hv
  · obtain ⟨hi, hj⟩ := mem_inter.mp hv
    rw [he i v hi, he j v hj]
    exact (h f hf' e).2 i j hij v hv

end Quantum3SAT
