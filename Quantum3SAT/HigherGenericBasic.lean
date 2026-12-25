/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherPureSDR
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Positivity in a product-spanned solution space -/
@[expose] public section
namespace Quantum3SAT.LocalDim
variable {I V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {c : I → Vec q} {f : I → Factors q}

/-- The kernel contains a nonzero pure state. -/
def HasPureSolution (e : I → Finset V) (c : I → Vec q) : Prop :=
  ∃ z, pureState z ≠ 0 ∧ pureState z ∈ solution e c

theorem HasPureSolution.dim_pos (h : HasPureSolution e c) : 0 < dim e c := by
  obtain ⟨z, hn, hz⟩ := h
  rw [dim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact fun hb => hn ((Submodule.eq_bot_iff _).mp hb _ hz)

/-- A nonzero space spanned by pure states contains a nonzero pure state. -/
theorem Spanned.pos_iff_pure (hs : Spanned e c) : 0 < dim e c ↔ HasPureSolution e c := by
  refine ⟨fun hd => ?_, HasPureSolution.dim_pos⟩
  by_contra hn
  rw [dim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero] at hd
  apply hd
  rw [show solution e c = _ from hs]
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨hm, z, rfl⟩
  change pureState z = 0
  exact Classical.byContradiction fun hz => hn ⟨z, hz, hm⟩

theorem GeneralPosition.pos_iff_capSDR [Fintype I] (hf : GeneralPosition e f)
    (hs : Spanned e (prodRows e f)) : 0 < dim e (prodRows e f) ↔ CapSDR q e :=
  hs.pos_iff_pure.trans (capSDR_iff_pure hf).symm

end Quantum3SAT.LocalDim
