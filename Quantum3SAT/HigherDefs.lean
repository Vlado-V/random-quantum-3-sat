/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.Model
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

/-! # Local vector spaces of varying finite dimensions -/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
noncomputable section

variable {V I : Type} {q : V → ℕ}

abbrev Word (q : V → ℕ) := ∀ v : V, Fin (q v)
abbrev Vec (q : V → ℕ) := Word q → ℂ
abbrev Factors (q : V → ℕ) := ∀ v : V, Fin (q v) → ℂ
abbrev Plane (q : V → ℕ) := Submodule ℂ (Vec q)

def pair {d : ℕ} (a b : Fin d → ℂ) : ℂ := ∑ i, a i * b i

def Good (q : V → ℕ) : Prop := ∀ v, 2 ≤ q v

def GeneralPosition (e : I → Finset V) (f : I → Factors q) : Prop :=
  ∀ (v : V) (S : Finset I), (∀ i ∈ S, v ∈ e i) → S.card ≤ q v →
    LinearIndependent ℂ (fun i : S => f i.1 v)

def Clean (e : I → Finset V) (f : I → Factors q) (a : I → V) (z : Factors q) : Prop :=
  (∀ v, z v ≠ 0) ∧ (∀ i, a i ∈ e i) ∧
    ∀ i v, v ∈ e i → (pair (f i v) (z v) = 0 ↔ a i = v)

variable [Fintype V] [DecidableEq V]

def pureState (z : Factors q) : Vec q := fun x => ∏ v, z v (x v)

def prodRows (e : I → Finset V) (f : I → Factors q) : I → Vec q :=
  fun i x => ∏ v ∈ e i, f i v (x v)

def lifted (E : Finset V) (c : Vec q) (y : Word q) : Vec q :=
  fun x => if ∀ v ∉ E, x v = y v then c x else 0

def solution (e : I → Finset V) (c : I → Vec q) : Plane q where
  carrier := {ψ | ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0}
  zero_mem' := by intro i y; simp
  add_mem' := by
    intro ψ φ hψ hφ i y
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hψ i y, hφ i y, add_zero]
  smul_mem' := by
    intro z ψ hψ i y
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum, hψ i y, mul_zero]

theorem mem_solution {e : I → Finset V} {c : I → Vec q} {ψ : Vec q} :
    ψ ∈ solution e c ↔ ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0 := Iff.rfl

def Spanned (e : I → Finset V) (c : I → Vec q) : Prop :=
  solution e c = Submodule.span ℂ {ψ | ψ ∈ solution e c ∧ ∃ z, pureState z = ψ}

def dim (e : I → Finset V) (c : I → Vec q) : ℕ := Module.finrank ℂ (solution e c)

def rows (q : V → ℕ) (e : I → Finset V) (c : I → Vec q) : I → Vec q :=
  fun i x => c i (fun v => if v ∈ e i then x v else ⟨0, Nat.zero_lt_of_lt (x v).isLt⟩)

def gDim (q : V → ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun c : I → Vec q => dim e (rows q e c))

def pDim (q : V → ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun f : I → Factors q => dim e (prodRows e f))

def W (f : I → Factors q) (T : Finset (I × V)) : Plane q :=
  Submodule.span ℂ {ψ | ∃ z : Factors q, pureState z = ψ ∧
      ∀ t ∈ T, pair (f t.1 t.2) (z t.2) = 0}

variable [Fintype I] [DecidableEq I]

def Assignment (q : V → ℕ) (e : I → Finset V) (a : I → V) : Prop :=
  (∀ i, a i ∈ e i) ∧ ∀ v, (univ.filter fun i => a i = v).card < q v

def CapSDR (q : V → ℕ) (e : I → Finset V) : Prop := ∃ a, Assignment q e a

def flags (e : I → Finset V) (F : Finset I) : Finset (I × V) :=
  univ.filter fun t => t.1 ∈ F ∧ t.2 ∈ e t.1

def load (L : Finset (I × V)) (v : V) : ℕ := (L.filter fun t => t.2 = v).card

def admissible (q : V → ℕ) (e : I → Finset V) (F : Finset I) : Prop :=
  ∀ v, deg e F v ≤ 1 ∨ q v < deg e F v

def heavySum (q : V → ℕ) (e : I → Finset V) (F : Finset I) : ℕ :=
  ∑ v, if q v < deg e F v then q v - 1 else 0

def NoObstruction (q : V → ℕ) (e : I → Finset V) : Prop :=
  ∀ F : Finset I, 2 ≤ F.card → admissible q e F → heavySum q e F + 1 ≠ F.card

def Strong (q : V → ℕ) (e : I → Finset V) : Prop :=
  ∀ F : Finset I, 2 ≤ F.card → admissible q e F → heavySum q e F + 2 ≤ F.card

def siteWeight (d j : ℕ) : ℚ :=
  (∏ i ∈ range (d-1), ((d:ℚ) - j - i)) / (d-1).factorial

def formula (q : V → ℕ) (e : I → Finset V) : ℚ :=
  ∑ F : Finset I, (-1:ℚ)^F.card * ∏ v, siteWeight (q v) (deg e F v)

end
end Quantum3SAT.LocalDim
