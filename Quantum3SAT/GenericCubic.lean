/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCubicSpan
public import Quantum3SAT.CubicDataCompatible
public import Quantum3SAT.CubicChange

/-!
# Product spanning on matched degree-three sites

The matched clause at each vertex is the vertex itself. In the other two
incident forms as coordinates, each clause enforces invariance under a flip.
The obstruction hypothesis provides precisely the no-trap condition.
-/
@[expose] public section
open Finset
namespace Quantum3SAT
variable {I : Type} [Fintype I] [DecidableEq I]
  {e : I → Finset I} {f : I → I → LocalVec}

/-- This argument only needs a matching and three incidences at each site.
The sizes of individual clauses may vary. -/
theorem matched_degree_three_spanned (ho : NoObstruction e)
    (hd : ∀ i, deg e univ i = 3) (ha : ∀ i, i ∈ e i) (hf : Transverse e f) :
    Spanned e (prodRows e f) := by
  obtain ⟨out, h⟩ := exists_compatible hd ha
  obtain ⟨T, hT, hp⟩ := cubic_change h hf
  let P := Submodule.span ℂ {ψ | ψ ∈ solution e (prodRows e f) ∧ ∃ z, pureState z = ψ}
  have hle : Submodule.span ℂ {ξ | FlipInvariant out ξ ∧ ∃ z, pureState z = ξ} ≤
      Submodule.comap T.symm.toLinearMap P := by
    apply Submodule.span_le.mpr
    rintro ξ ⟨hi, z, rfl⟩
    have hm : T.symm (pureState z) ∈ solution e (prodRows e f) :=
      (hT _).mpr (by rwa [T.apply_symm_apply])
    exact Submodule.subset_span ⟨hm, hp z⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hψ => hψ.1)
  intro ψ hψ
  have hm : T.symm (T ψ) ∈ P :=
    hle (Cubic.span_invariant (h.noTrap ho) h.2.1 ((hT ψ).mp hψ))
  rwa [T.symm_apply_apply] at hm

/-- Cubic matched instances in the absence of an admissible obstruction. -/
theorem cubic_spanned (ho : NoObstruction e) (_hc : ∀ i, (e i).card = 3)
    (hd : ∀ i, deg e univ i = 3) (ha : ∀ i, i ∈ e i) (hf : Transverse e f) :
    Spanned e (prodRows e f) :=
  matched_degree_three_spanned ho hd ha hf

end Quantum3SAT
