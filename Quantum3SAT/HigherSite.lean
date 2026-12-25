/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSiteClause
public import Quantum3SAT.HigherDualBasic

/-! # The initial incidence decomposition for each clause -/
@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim
variable {V I : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {f : I → Factors q} {ψ : Vec q}

omit [Fintype V] in
/-- Choose one vector pairing to one at every site of the given clause. -/
theorem GeneralPosition.section_of_clause (hf : GeneralPosition e f)
    (hq : Good q) (i : I) : ∃ z : Factors q, ∀ v ∈ e i, pair (f i v) (z v) = 1 := by
  have h : ∀ v, ∃ z : Fin (q v) → ℂ, v ∈ e i → pair (f i v) z = 1 := by
    intro v
    by_cases hv : v ∈ e i
    · have hS : ∀ j ∈ ({i} : Finset I), v ∈ e j := by simpa using hv
      have hc : ({i} : Finset I).card ≤ q v := by
        rw [card_singleton]
        exact (show 1 ≤ 2 by decide).trans (hq v)
      obtain ⟨z, hz, _⟩ := hf.exists_dual hS hc (mem_singleton_self i)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose z hz using h
  exact ⟨z, hz⟩

/-- In degree one the boundary is the sum of the coefficients. The projected
component vanishes on every solution, leaving one kernel contribution per site. -/
theorem singleton_solution (hq : Good q) (hf : GeneralPosition e f) (i : I)
    (hψ : ψ ∈ solution e (prodRows e f)) :
    ∃ c : V → Vec q, (∀ v, c v ∈ W f {(i,v)}) ∧ (∑ v ∈ e i, c v) = ψ := by
  obtain ⟨z, hz⟩ := hf.section_of_clause hq i
  obtain ⟨c, hc⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
    (s := e i) (fun v => W f {(i, v)}) ψ).mp (SingleClause.mem_sum i z hz hψ)
  exact ⟨fun v => (c v).val, fun v => (c v).property, hc⟩

end Quantum3SAT.LocalDim
