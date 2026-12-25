/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

/-! # Rank-one constraints on qubits and uniform support sampling -/
@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {n m : ℕ}

abbrev Bit := Fin 2

abbrev Word (V : Type) := V → Bit

abbrev Vec (V : Type) := Word V → ℂ

abbrev Plane (V : Type) := Submodule ℂ (Vec V)

abbrev LocalVec := Bit → ℂ

noncomputable def pureState (z : V → LocalVec) : Vec V := fun x => ∏ v, z v (x v)

noncomputable def prodRow (E : Finset V) (f : V → LocalVec) : Vec V := fun x => ∏ v ∈ E, f v (x v)

noncomputable def lifted (E : Finset V) (c : Vec V) (y : Word V) : Vec V := fun x => if (∀ v ∉ E, x v = y v) then c x else 0

noncomputable def rowSpace (e : I → Finset V) (c : I → Vec V) : Plane V := Submodule.span ℂ (Set.range fun p : I × Word V => lifted (e p.1) (c p.1) p.2)

noncomputable def solution (e : I → Finset V) (c : I → Vec V) : Plane V where
  carrier := {ψ | ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0}
  zero_mem' := by intro i y; simp
  add_mem' := by
    intro ψ φ hψ hφ i y
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hψ i y, hφ i y, zero_add]
  smul_mem' := by
    intro z ψ hψ i y
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum, hψ i y, mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem mem_solution {e : I → Finset V} {c : I → Vec V} {ψ : Vec V} :
    ψ ∈ solution e c ↔ ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0 := Iff.rfl

noncomputable def prodRows (e : I → Finset V) (f : I → V → LocalVec) : I → Vec V := fun i => prodRow (e i) (f i)

noncomputable def localize (E : Finset V) (c : Vec V) : Vec V := fun x => c (fun v => if v ∈ E then x v else 0)

noncomputable def rows (e : I → Finset V) (f : I → Vec V) := fun i => localize (e i) (f i)

noncomputable def dim (e : I → Finset V) (c : I → Vec V) := Module.finrank ℂ (solution e c)

noncomputable def gDim (e : I → Finset V) := sInf (Set.range fun f : I → Vec V => dim e (rows e f))

noncomputable def pDim (e : I → Finset V) := sInf (Set.range fun f : I → V → LocalVec => dim e (prodRows e f))

def SDR (e : I → Finset V) : Prop := ∃ a : I → V, Function.Injective a ∧ ∀ i, a i ∈ e i

def deg (e : I → Finset V) (S : Finset I) (v : V) := (S.filter fun i => v ∈ e i).card

def heavy (e : I → Finset V) (S : Finset I) := univ.filter fun v => 3 ≤ deg e S v

def Sparse (e : I → Finset V) : Prop := ∀ S : Finset I, 2 ≤ S.card → (heavy e S).card + 2 ≤ S.card

def formula (e : I → Finset V) : ℤ := ∑ S : Finset I, (-1:ℤ)^S.card * ∏ v, (2 - (deg e S v:ℤ))

def Spanned (e : I → Finset V) (c : I → Vec V) : Prop := solution e c = Submodule.span ℂ {ψ | ψ ∈ solution e c ∧ ∃ z, pureState z = ψ}

def Transverse (e : I → Finset V) (f : I → V → LocalVec) : Prop := (∀ i v, v ∈ e i → f i v ≠ 0) ∧ ∀ i j, i ≠ j → ∀ v ∈ e i ∩ e j, f i v 0 * f j v 1 - f i v 1 * f j v 0 ≠ 0

abbrev Triple (n : ℕ) := {s : Finset (Fin n) // s.card = 3}

abbrev supports (w : Fin m → Triple n) := fun i => (w i).1

noncomputable def pr {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (∑ w, if P w then (1:ℝ) else 0) / Fintype.card Ω

def horizon (n : ℕ) : ℕ := 5*n/4

abbrev Toss (n m : ℕ) := Fin m → Fin 3 → Fin n

def ends (w : Toss n m) (i : Fin m) : Finset (Fin n) := univ.image (w i)

/-! ## Sampling laws -/

/-- Sampling with or without replacement. -/
inductive Sampling
  | iid
  | distinct

/-- Probability of a property of an ordered list of supports. -/
noncomputable def sampleProb (s : Sampling) (P : (Fin m → Triple n) → Prop) : ℝ :=
  match s with
  | .iid => pr P
  | .distinct => pr (fun w : Fin m ↪ Triple n => P w)

/-- Choose supports according to `s` and an independent uniform binary
right-hand side. All tests on this pair see the same list of triples. -/
noncomputable def coupledProb (s : Sampling)
    (P : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) : ℝ :=
  match s with
  | .iid => pr (fun z : (Fin m → Triple n) × (Fin m → ZMod 2) => P z.1 z.2)
  | .distinct => pr (fun z : (Fin m ↪ Triple n) × (Fin m → ZMod 2) => P z.1 z.2)

/-- A single support of size `k` on `n` sites. -/
abbrev SizedEdge (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Sampling uniformly on this type draws the supports independently,
with their sizes fixed by the list `d`. -/
abbrev Mixture (n : ℕ) {m : ℕ} (d : Fin m → ℕ) := ∀ i, SizedEdge n (d i)

abbrev mixSupports {n m : ℕ} {d : Fin m → ℕ} (w : Mixture n d) :=
  fun i => (w i).val

variable {d : Fin m → ℕ}

/-- Independent uniform supports or the uniform distribution on lists
with no repeats. Distinct sizes can never yield equal supports. -/
noncomputable def mixtureProb (s : Sampling) (P : Mixture n d → Prop) : ℝ :=
  match s with
  | .iid => pr P
  | .distinct => pr (fun w : {w : Mixture n d // Function.Injective (mixSupports w)} => P w.val)

end Quantum3SAT
