/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherPureAssign
public import Quantum3SAT.HigherDual

/-! # Capacitated assignments and nonzero product solutions -/

@[expose] public section
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype I] [DecidableEq V] {q : V → ℕ}
    {e : I → Finset V} {f : I → Factors q}

theorem CapSDR.exists_clean (hs : CapSDR q e) (hf : GeneralPosition e f) :
    ∃ a z, Clean e f a z := by
  obtain ⟨a, ha⟩ := hs
  exact ⟨a, hf.exists_clean ha⟩

/-- No sparsity assumption is needed for the product-solution criterion. -/
theorem capSDR_iff_pure [Fintype V] (hf : GeneralPosition e f) :
    CapSDR q e ↔ ∃ z : Factors q, pureState z ≠ 0 ∧ pureState z ∈ solution e (prodRows e f) := by
  constructor
  · intro hs
    obtain ⟨a, z, hc⟩ := hs.exists_clean hf
    exact ⟨z, pureState_ne_zero_iff.mpr hc.1, hc.mem⟩
  · rintro ⟨z, hz, hs⟩
    obtain ⟨a, ha, _⟩ := hf.extract_assignment hz hs
    exact ⟨a, ha⟩

end Quantum3SAT.LocalDim
