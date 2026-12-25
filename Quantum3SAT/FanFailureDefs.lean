/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Failure of simultaneous product spanning

Coefficients are indexed by all sites or all words, with the unsupported
coordinates ignored by each clause. Thus coefficient space is fixed while
the support list varies. A generic assertion means it holds wherever one
nonzero polynomial does not vanish.
-/

@[expose] public section
open Finset MvPolynomial
namespace Quantum3SAT

/-- A property holds on a nonempty principal open in complex affine space. -/
def Generically {A : Type} (P : (A → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial A ℂ, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → P x

namespace Generically
variable {A B : Type} {P Q : (A → ℂ) → Prop}

theorem of_forall (h : ∀ x, P x) : Generically P :=
  ⟨1, one_ne_zero, fun x _ => h x⟩

theorem mono (hp : Generically P) (h : ∀ x, P x → Q x) : Generically Q := by
  obtain ⟨p, hn, hs⟩ := hp
  exact ⟨p, hn, fun x hx => h _ (hs x hx)⟩

theorem and (hp : Generically P) (hq : Generically Q) :
    Generically (fun x => P x ∧ Q x) := by
  obtain ⟨p, hn, hs⟩ := hp
  obtain ⟨q, hm, ht⟩ := hq
  refine ⟨p * q, mul_ne_zero hn hm, ?_⟩
  intro x hx
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨hs _ hx.1, ht _ hx.2⟩

theorem exists_point (hp : Generically P) : ∃ x, P x := by
  obtain ⟨p, hn, hs⟩ := hp
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact Classical.byContradiction fun hx => h x (hs _ hx)

/-- Finitely many generic requirements can use one common polynomial. -/
theorem all [Fintype B] {R : B → (A → ℂ) → Prop} (h : ∀ b, Generically (R b)) :
    Generically (fun x => ∀ b, R b x) := by
  classical
  unfold Generically at h
  choose p hn hs using h
  refine ⟨∏ b, p b, prod_ne_zero_iff.mpr fun b _ => hn b, ?_⟩
  intro x hx b
  rw [map_prod, prod_ne_zero_iff] at hx
  exact hs b x (hx b (mem_univ _))

end Generically

variable {I J V : Type} [Fintype V] [DecidableEq V]

/-- At least one indexed subfamily has a kernel larger than the span of
the products it contains. -/
def SubfamilyFailure (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ S : Finset I, ¬ Spanned (fun i : S => e i.val) (fun i : S => c i.val)

/-- A witness indexed by any embedded finite set supplies a subfamily. -/
theorem SubfamilyFailure.of_embedding [Fintype J]
    {e : I → Finset V} {c : I → Vec V} (a : J ↪ I)
    (h : ¬ Spanned (e ∘ a) (c ∘ a)) : SubfamilyFailure e c := by
  let S := univ.map a
  have he : solution (fun i : S => e i.val) (fun i : S => c i.val) =
      solution (e ∘ a) (c ∘ a) := by
    ext ψ
    simp only [mem_solution, Function.comp_apply]
    constructor
    · exact fun hψ j => hψ ⟨a j, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩
    · intro hψ i
      obtain ⟨j, _, hj⟩ := mem_map.mp i.property
      rw [← hj]
      exact hψ j
  refine ⟨S, fun hs => h ?_⟩
  unfold Spanned at hs ⊢
  rwa [he] at hs

/-- General rank-one constraints and products of one-qubit tests. -/
inductive ClauseModel
  | general
  | product

namespace ClauseModel

/-- The independent coefficient coordinates for the given model. -/
def Variables (M : ClauseModel) (I V : Type) : Type :=
  match M with
  | .general => I × Word V
  | .product => I × V × Bit

/-- Realize an array of coefficients on the specified supports. -/
noncomputable def constraints (M : ClauseModel) (e : I → Finset V)
    (x : M.Variables I V → ℂ) : I → Vec V :=
  match M with
  | .general => rows e (fun i w => x (i, w))
  | .product => prodRows e (fun i v b => x (i, v, b))

/-- The support family generically exhibits failure on some subfamily. -/
def genericFailure (M : ClauseModel) (e : I → Finset V) : Prop :=
  Generically (fun x => SubfamilyFailure e (M.constraints e x))

end ClauseModel
end Quantum3SAT
