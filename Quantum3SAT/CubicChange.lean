/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CubicNormalization
public import Quantum3SAT.CubicChangeRows

/-! # A coordinate description of the cubic kernel -/

@[expose] public section
namespace Quantum3SAT

/-- In a matched cubic family, a tensor product of local basis changes
identifies the kernel with functions invariant under source flips. Its
inverse carries product states to product states. -/
theorem cubic_change {I : Type} [Fintype I] [DecidableEq I] {e : I → Finset I}
    {out : I → Bit → I} {f : I → I → LocalVec} (h : Compatible e out) (hf : Transverse e f) :
    ∃ T : Vec I ≃ₗ[ℂ] Vec I, (∀ ψ, ψ ∈ solution e (prodRows e f) ↔ FlipInvariant out (T ψ)) ∧
      ∀ z, ∃ z', pureState z' = T.symm (pureState z) := by
  obtain ⟨u, hd, hs, hu⟩ := exists_normal_tests h hf
  obtain ⟨T, ht, hp⟩ := cubic_transform u hu
  exact ⟨T, CubicChange.mem_iff h hd hs hu ht, hp⟩

end Quantum3SAT
