/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsRate

/-!
# Sampling from the unit sphere

The following definitions write the sphere laws using only Lebesgue measure
on a finite product of copies of ℂ. The squared length in these definitions
is Euclidean even though the underlying array type has a supremum norm.
-/
@[expose] public section
open Finset MeasureTheory
namespace Quantum3SAT

/-- Normalize a point drawn uniformly from the Euclidean unit ball. -/
noncomputable def direction (J : Type) [Fintype J] : Measure (J → ℂ) :=
  let B := {x : J → ℂ | (∑ j, ‖x j‖ ^ 2) ≤ (1 : ℝ)}
  let μ := (volume B)⁻¹ • volume.restrict B
  μ.map (fun x => (Real.sqrt (∑ j, ‖x j‖ ^ 2) : ℂ)⁻¹ • x)

/-- One independent uniform direction per clause in its active coordinates. -/
noncomputable def clauseLaw {V I : Type} [DecidableEq V] [Fintype I] (e : I → Finset V) :
    Measure (LocalArray e) :=
  Measure.pi (fun i => direction (Word ↥(e i)))

/-- One independent qubit direction per incidence. -/
noncomputable def incidenceLaw {V I : Type} [Fintype I] (e : I → Finset V) :
    Measure (FactorArray e) :=
  Measure.pi (fun i => Measure.pi (fun _ : ↥(e i) => direction Bit))

theorem clauseLaw_eq {V I : Type} [DecidableEq V] [Fintype I] (e : I → Finset V) :
    clauseLaw e = localHaar e := rfl

theorem incidenceLaw_eq {V I : Type} [Fintype I] (e : I → Finset V) :
    incidenceLaw e = factorHaar e := rfl

end Quantum3SAT
