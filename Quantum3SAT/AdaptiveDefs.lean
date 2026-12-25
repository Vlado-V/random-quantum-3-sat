/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferDefs

/-! # Support-dependent product clauses

The choice may inspect the whole list of supports. No compatibility is
required between its choices at different lengths. To measure first failure,
choose the rows once and then restrict those same rows to each prefix.
-/

@[expose] public section
open Filter Topology Finset
namespace Quantum3SAT

variable {n m : ℕ}

/-- A deterministic choice of product factors after seeing the supports. -/
abbrev ProductChoice := ∀ n m : ℕ, (Fin m → Triple n) → Fin m → Fin n → LocalVec

/-- Every possible output is transverse at the sites where its rows meet. -/
def TransverseChoice (f : ProductChoice) : Prop :=
  ∀ n m w, Transverse (supports w) (f n m w)

/-- Probability of a nonzero kernel for the rows actually chosen. -/
noncomputable def adaptiveRate (s : Sampling) (f : ProductChoice) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n =>
    0 < dim (supports w) (prodRows (supports w) (f n m w)))

/-- First prefix on which the chosen rows have zero joint kernel.
The value is one beyond the list if all its prefixes have a nonzero kernel. -/
noncomputable def rowFailure (w : Fin m → Triple n) (r : Fin m → Vec (Fin n)) : ℕ :=
  sInf {j : ℕ | ¬ ∃ h : j ≤ m, 0 < dim (supports (fun i => w (Fin.castLE h i)))
    (fun i => r (Fin.castLE h i))}

/-- First failure of the actual product rows. -/
noncomputable def productFailure (w : Fin m → Triple n) (f : Fin m → Fin n → LocalVec) : ℕ :=
  rowFailure w (prodRows (supports w) f)

/-- The first-failure law with the same observation length as the generic tests. -/
noncomputable def adaptiveStoppingProb (s : Sampling) (f : ProductChoice) (n : ℕ)
    (P : ℕ → Prop) : ℝ :=
  sampleProb s (fun w : Fin (6*n) → Triple n => P (productFailure w (f n (6*n) w)))

/-- Every transverse choice on the given list fixes the same first failure
for all continuations, even if their appended rows are arbitrary. -/
def StableProducts (w : Fin m → Triple n) : Prop :=
  ∀ f, Transverse (supports w) f → ∀ b : ℕ, ∀ hb : m ≤ b,
    ∀ (v : Fin b → Triple n) (r : Fin b → Vec (Fin n)),
      (fun i => v (Fin.castLE hb i)) = w →
      (fun i => r (Fin.castLE hb i)) = prodRows (supports w) f →
      rowFailure v r = firstFailure .matching w

end Quantum3SAT
