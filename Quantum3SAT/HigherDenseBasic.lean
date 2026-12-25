/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dense systems in varying local dimensions

If every active site has degree greater than its dimension, each site used
by a capacitated assignment would contribute its full capacity to the heavy
sum. The strong bound excludes this, even when there is just one clause.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype V] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V}

theorem Strong.noObstruction (hs : Strong q e) : NoObstruction q e := by
  intro S hS hA
  have := hs S hS hA
  omega

/-- With no clauses the full tensor product is available. -/
theorem dim_empty [IsEmpty I] (e : I → Finset V) (c : I → Vec q) :
    dim e c = ∏ v, q v := by
  have ht : solution e c = ⊤ := by
    apply top_unique
    intro ψ _
    exact mem_solution.mpr fun i => isEmptyElim i
  rw [dim, ht, finrank_top, Module.finrank_pi, Fintype.card_pi]
  simp only [Fintype.card_fin]

variable [Fintype I]

/-- All the assigned clauses must fit into the total heavy-site capacity.
Sites of degree zero receive no assignments. -/
theorem Assignment.card_le_heavySum {a : I → V} (ha : Assignment q e a)
    (hd : ∀ v, deg e univ v = 0 ∨ q v < deg e univ v) :
    (univ : Finset I).card ≤ heavySum q e univ := by
  have hsum : ∑ v, (univ.filter fun i => a i = v).card = (univ : Finset I).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← hsum, heavySum]
  refine sum_le_sum fun v _ => ?_
  rcases hd v with hv | hv
  · have hsub : (univ.filter fun i => a i = v) ⊆ (univ.filter fun i => v ∈ e i) := by
      intro i hi
      obtain ⟨hi', rfl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi', ha.1 i⟩
    exact (card_le_card hsub).trans (hv.trans_le (Nat.zero_le _))
  · rw [ite_eq_left hv]
    have := ha.2 v
    omega

/-- A nonempty dense family satisfying the strong bound has no capacitated
assignment. An assigned clause would exhibit an active site, forcing at
least three clauses in the family. -/
theorem no_capSDR_of_dense (hs : Strong q e) (hq : Good q) (hne : Nonempty I)
    (hd : ∀ v, deg e univ v = 0 ∨ q v < deg e univ v) : ¬ CapSDR q e := by
  rintro ⟨a, ha⟩
  obtain ⟨i⟩ := hne
  have hp : 0 < deg e univ (a i) := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ha.1 i⟩⟩
  have hdeg := (hd (a i)).resolve_left hp.ne'
  have hcard : 2 ≤ (univ : Finset I).card :=
    (hq (a i)).trans (hdeg.le.trans (card_filter_le _ _))
  have hadm : admissible q e univ :=
    fun v => (hd v).imp_left fun h => h.trans_le (by decide)
  have h₁ := hs univ hcard hadm
  have h₂ := ha.card_le_heavySum hd
  omega

end Quantum3SAT.LocalDim
