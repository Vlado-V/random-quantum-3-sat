/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.Model

/-! # Finite transition identities for the exploration process -/
@[expose] public section
open Finset
open scoped BigOperators
namespace Quantum3SAT

/-- Only one-time marginals enter the estimates. The next-step kernel may have
different descriptions on states outside the support of the process. -/
structure Chain {Ω S V : Type} [Fintype Ω] [Fintype V] (K : ℕ)
    (X : ℕ → Ω → S) (p : ℕ → S → V → ℝ) (step : ℕ → S → V → S) : Prop where
  nonneg : ∀ i < K, ∀ w v, 0 ≤ p i (X i w) v
  total : ∀ i < K, ∀ w, ∑ v, p i (X i w) v = 1
  transition : ∀ i < K, ∀ f : S → ℝ,
    ∑ w, f (X (i+1) w) = ∑ w, ∑ v, p i (X i w) v * f (step i (X i w) v)

variable {S V : Type} [Fintype V]

noncomputable def change (step : ℕ → S → V → S) (F : ℕ → S → ℝ)
    (i : ℕ) (s : S) (v : V) : ℝ := F (i+1) (step i s v) - F i s

noncomputable def drift (p : ℕ → S → V → ℝ) (step : ℕ → S → V → S)
    (F : ℕ → S → ℝ) (i : ℕ) (s : S) : ℝ :=
  ∑ v, p i s v * change step F i s v

noncomputable def secondMoment (p : ℕ → S → V → ℝ) (step : ℕ → S → V → S)
    (F : ℕ → S → ℝ) (i : ℕ) (s : S) : ℝ :=
  ∑ v, p i s v * (change step F i s v)^2

end Quantum3SAT
