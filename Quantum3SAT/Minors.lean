/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Order.Lattice.Nat

/-!
# Generic solution dimensions for general and product clauses

The same determinant construction applies to both models. The general model
reads the local coefficients from a padded array, while the product model
multiplies coordinates of one-site factors. Unused entries of the two arrays
do not affect the rows or the conclusions.
-/

@[expose] public section

open Finset Filter Topology Module

namespace Quantum3SAT

variable {V I : Type}

/-- Flattened coordinates of the general rows. -/
noncomputable def localVars : (I → Vec V) →ₗ[ℝ] (I × Word V → ℂ) where
  toFun := Function.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flattened coordinates of the product factors. -/
noncomputable def factorVars : (I → V → LocalVec) →ₗ[ℝ] (I × V × Bit → ℂ) where
  toFun f j := f j.1 j.2.1 j.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localVars_surjective : Function.Surjective (localVars (I := I) (V := V)) :=
  fun x => ⟨fun i w => x (i, w), rfl⟩

theorem factorVars_surjective : Function.Surjective (factorVars (I := I) (V := V)) :=
  fun x => ⟨fun i v b => x (i, v, b), rfl⟩

/-- A nonzero polynomial has a nonvanishing specialization whenever every
coordinate assignment can be realized by the parameters. -/
theorem exists_eval_ne_zero {X σ : Type} (read : X → σ → ℂ) (hr : Function.Surjective read)
    {p : MvPolynomial σ ℂ} (hp : p ≠ 0) : ∃ y, MvPolynomial.eval (read y) p ≠ 0 := by
  by_contra! h
  apply hp
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨y, rfl⟩ := hr x
  rw [h, map_zero]

variable [Fintype V] [DecidableEq V]

theorem gDim_le (e : I → Finset V) (c : I → Vec V) : gDim e ≤ dim e (rows e c) :=
  Nat.sInf_le ⟨c, rfl⟩

theorem pDim_le (e : I → Finset V) (f : I → V → LocalVec) :
    pDim e ≤ dim e (prodRows e f) :=
  Nat.sInf_le ⟨f, rfl⟩

theorem exists_gDim (e : I → Finset V) : ∃ c, dim e (rows e c) = gDim e :=
  Nat.sInf_mem (Set.range_nonempty (fun c => dim e (rows e c)))

theorem exists_pDim (e : I → Finset V) : ∃ f, dim e (prodRows e f) = pDim e :=
  Nat.sInf_mem (Set.range_nonempty (fun f => dim e (prodRows e f)))

omit [Fintype V] in
theorem rows_prodRows (e : I → Finset V) (f : I → V → LocalVec) :
    rows e (prodRows e f) = prodRows e f := by
  funext i w
  simp only [rows, localize, prodRows, prodRow]
  exact prod_congr rfl fun v hv => by simp [hv]

/-- Specialize the general model to minimizing product rows. -/
theorem gDim_le_pDim (e : I → Finset V) : gDim e ≤ pDim e := by
  obtain ⟨f, hf⟩ := exists_pDim e
  simpa only [rows_prodRows, hf] using gDim_le e (prodRows e f)

/-- Assemble all equations defining the common kernel. -/
noncomputable def constraintMap (e : I → Finset V) (c : I → Vec V) :
    Vec V →ₗ[ℂ] (I × Word V → ℂ) where
  toFun ψ j := ∑ w, lifted (e j.1) (c j.1) j.2 w * ψ w
  map_add' ψ φ := by
    funext j
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem ker_constraintMap (e : I → Finset V) (c : I → Vec V) :
    LinearMap.ker (constraintMap e c) = solution e c := by
  apply Submodule.ext
  intro ψ
  rw [LinearMap.mem_ker, mem_solution, funext_iff]
  exact ⟨fun h i w => h (i, w), fun h j => h j.1 j.2⟩

variable [Fintype I]

/-- A principal open neighborhood on which the solution dimension cannot
exceed the dimension at the given point of a polynomial family of rows. -/
theorem exists_solution_polynomial {X σ : Type} (read : X → σ → ℂ) (e : I → Finset V)
    (c : X → I → Vec V)
    (h : ∀ i w, ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = c x i w)
    (y : X) :
    ∃ p : MvPolynomial σ ℂ, MvPolynomial.eval (read y) p ≠ 0 ∧
      ∀ x, MvPolynomial.eval (read x) p ≠ 0 → dim e (c x) ≤ dim e (c y) := by
  let H := fun x => constraintMap e (c x)
  have hH (ψ : Vec V) (j : I × Word V) :
      ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = H x ψ j := by
    choose P hP using h j.1
    refine ⟨∑ w, (if ∀ v ∉ e j.1, w v = j.2 v then P w else 0) *
      MvPolynomial.C (ψ w), ?_⟩
    intro x
    rw [map_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [map_mul, MvPolynomial.eval_C, lifted]
    split <;> simp [hP]
  obtain ⟨p, hp, hp'⟩ := exists_kernel_polynomial read H hH y
  refine ⟨p, hp, ?_⟩
  intro x hx
  rw [dim, dim, ← ker_constraintMap, ← ker_constraintMap]
  exact hp' x hx

theorem rows_polynomial_at (e : I → Finset V) (y : I → Vec V) :
    ∃ p : MvPolynomial (I × Word V) ℂ, MvPolynomial.eval (localVars y) p ≠ 0 ∧
      ∀ c, MvPolynomial.eval (localVars c) p ≠ 0 → dim e (rows e c) ≤ dim e (rows e y) :=
  exists_solution_polynomial localVars e (rows e)
    (fun i w => ⟨MvPolynomial.X (i, fun v => if v ∈ e i then w v else 0),
      fun _ => MvPolynomial.eval_X _⟩) y

theorem prodRows_polynomial_at (e : I → Finset V) (y : I → V → LocalVec) :
    ∃ p : MvPolynomial (I × V × Bit) ℂ, MvPolynomial.eval (factorVars y) p ≠ 0 ∧
      ∀ f, MvPolynomial.eval (factorVars f) p ≠ 0 →
        dim e (prodRows e f) ≤ dim e (prodRows e y) := by
  refine exists_solution_polynomial factorVars e (prodRows e) ?_ y
  intro i w
  refine ⟨∏ v ∈ e i, MvPolynomial.X (i, v, w v), ?_⟩
  intro f
  rw [map_prod]
  exact prod_congr rfl fun _ _ => MvPolynomial.eval_X _

/-- Minimal solution dimension on a nonempty principal open of general rows. -/
theorem gDim_polynomial (e : I → Finset V) :
    ∃ p : MvPolynomial (I × Word V) ℂ, p ≠ 0 ∧
      ∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) p ≠ 0 →
        dim e (rows e c) = gDim e := by
  obtain ⟨y, hy⟩ := exists_gDim e
  obtain ⟨p, hp, hp'⟩ := rows_polynomial_at e y
  exact ⟨p, fun h => hp (by rw [h, map_zero]), fun c hc =>
    le_antisymm ((hp' c hc).trans_eq hy) (gDim_le e c)⟩

/-- Minimal solution dimension on a nonempty principal open of product factors. -/
theorem pDim_polynomial (e : I → Finset V) :
    ∃ p : MvPolynomial (I × V × Bit) ℂ, p ≠ 0 ∧
      ∀ f : I → V → LocalVec, MvPolynomial.eval (fun j => f j.1 j.2.1 j.2.2) p ≠ 0 →
        dim e (prodRows e f) = pDim e := by
  obtain ⟨y, hy⟩ := exists_pDim e
  obtain ⟨p, hp, hp'⟩ := prodRows_polynomial_at e y
  exact ⟨p, fun h => hp (by rw [h, map_zero]), fun f hf =>
    le_antisymm ((hp' f hf).trans_eq hy) (pDim_le e f)⟩

private theorem isOpen_of_polynomial {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (read : X →ₗ[ℝ] (σ → ℂ)) (D : X → ℕ)
    (h : ∀ y, ∃ p : MvPolynomial σ ℂ, MvPolynomial.eval (read y) p ≠ 0 ∧
      ∀ x, MvPolynomial.eval (read x) p ≠ 0 → D x ≤ D y) (d : ℕ) :
    IsOpen {x | D x ≤ d} := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨p, hp, hp'⟩ := h y
  have ho : IsOpen {x | MvPolynomial.eval (read x) p ≠ 0} :=
    isOpen_ne_fun (p.continuous_eval.comp read.continuous_of_finiteDimensional)
      (continuous_const (y := 0))
  exact Filter.mem_of_superset (ho.mem_nhds hp) fun x hx => (hp' x hx).trans hy

/-- Upper semicontinuity of general solution dimension. -/
theorem isOpen_dim_rows_le (e : I → Finset V) (d : ℕ) :
    IsOpen {c | dim e (rows e c) ≤ d} :=
  isOpen_of_polynomial (X := I → Vec V) (σ := I × Word V)
    localVars (fun c => dim e (rows e c)) (rows_polynomial_at e) d

/-- Upper semicontinuity of product solution dimension. -/
theorem isOpen_dim_prodRows_le (e : I → Finset V) (d : ℕ) :
    IsOpen {f | dim e (prodRows e f) ≤ d} :=
  isOpen_of_polynomial (X := I → V → LocalVec) (σ := I × V × Bit)
    factorVars (fun f => dim e (prodRows e f)) (prodRows_polynomial_at e) d

theorem eventually_nonzero_local {p : MvPolynomial (I × Word V) ℂ} (hp : p ≠ 0) :
    ∀ᶠ c : I → Vec V in denseOpen _, MvPolynomial.eval (Function.uncurry c) p ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_eval_ne_zero localVars localVars_surjective hp
  exact eventually_polynomial_ne_zero (X := I → Vec V) (σ := I × Word V) localVars p c hc

omit [DecidableEq V] in
theorem eventually_nonzero_factor {p : MvPolynomial (I × V × Bit) ℂ} (hp : p ≠ 0) :
    ∀ᶠ f : I → V → LocalVec in denseOpen _, MvPolynomial.eval (factorVars f) p ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_eval_ne_zero factorVars factorVars_surjective hp
  exact eventually_polynomial_ne_zero (X := I → V → LocalVec) (σ := I × V × Bit)
    factorVars p f hf

theorem eventually_gDim (e : I → Finset V) :
    ∀ᶠ c : I → Vec V in denseOpen _, dim e (rows e c) = gDim e := by
  obtain ⟨p, hp, hp'⟩ := gDim_polynomial e
  exact (eventually_nonzero_local hp).mono hp'

theorem eventually_pDim (e : I → Finset V) :
    ∀ᶠ f : I → V → LocalVec in denseOpen _, dim e (prodRows e f) = pDim e := by
  obtain ⟨p, hp, hp'⟩ := pDim_polynomial e
  exact (eventually_nonzero_factor hp).mono hp'

end Quantum3SAT
