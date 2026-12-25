/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.HigherDualBasic
public import Quantum3SAT.HigherProjectDual
public import Quantum3SAT.HigherResonanceLoad

/-! # Incidence projections under local general position

Saturation of any site forces the entire coefficient space to vanish. Below saturation
of the mandatory flags, a family that still fits into the local dimension admits the
two complementary projections used in the chain filling argument.
-/
@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] {q : V → ℕ}
    {e : I → Finset V} {f : I → Factors q} {D L : Finset (I × V)} {i : I × V}

/-- A full local load of mandatory flags forces every pure generator to vanish. -/
theorem W_eq_bot_of_load (hf : GeneralPosition e f) (hd : ∀ t ∈ D, t.2 ∈ e t.1)
    (v : V) (hv : q v ≤ load D v) : W f D = ⊥ := by
  rw [load_eq_card_filter] at hv
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro ψ ⟨z, rfl, hz⟩
  have hzero : z v = 0 := hf.eq_zero
    (fun a ha => hd (a,v) (mem_filter.mp ha).2) hv
    (fun a ha => hz (a,v) (mem_filter.mp ha).2)
  change pureState z = 0
  funext x
  exact prod_eq_zero (mem_univ v) (by simp [hzero])

/-- A projection onto the kernel of one active incidence. It preserves all mandatory
constraints and fixes the faces that already contain this incidence. The complementary
projection imposes every other active incidence at the site. -/
theorem exists_project (hf : GeneralPosition e f) (h : ∀ t ∈ D ∪ L, t.2 ∈ e t.1)
    (hi : i ∈ L) (hl : load D i.2 + load L i.2 ≤ q i.2) :
    ∃ P : Vec q →ₗ[ℂ] Vec q,
      (∀ T ⊆ L, ∀ x ∈ W f (D ∪ T), P x ∈ W f (insert i (D ∪ T))) ∧
      (∀ T ⊆ L, i ∈ T → ∀ x ∈ W f (D ∪ T), P x = x) ∧
      ∀ j ∈ L, j ≠ i → j.2 = i.2 →
        ∀ T ⊆ L, ∀ x ∈ W f (D ∪ T), x - P x ∈ W f (insert j (D ∪ T)) := by
  have hc : load (D ∪ L) i.2 ≤ q i.2 := by
    unfold load
    rw [filter_union]
    exact (card_union_le _ _).trans hl
  rw [load_eq_card_filter] at hc
  obtain ⟨u, hu, hd⟩ := hf.exists_dual
    (fun a ha => h (a,i.2) (mem_filter.mp ha).2) hc
    (show i.1 ∈ univ.filter fun a => (a,i.2) ∈ D ∪ L from
      mem_filter.mpr ⟨mem_univ _, mem_union_right _ hi⟩)
  exact project_of_dual u hu fun b hb => hd b (mem_filter.mpr ⟨mem_univ _, hb⟩)

end Quantum3SAT.LocalDim
