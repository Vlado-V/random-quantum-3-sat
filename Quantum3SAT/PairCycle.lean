/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairCycleBasic
public import Quantum3SAT.PairConnectedBasic
public import Quantum3SAT.PairKernelBasic

/-!
# A connected unicyclic component contributes two

Delete an edge while keeping the graph connected. The remaining graph is a
tree, and either endpoint of the deleted edge can be its root. A matching
on the original graph chooses that endpoint and is then forced on the tree.
This counts the two orientations even if the cycle is a doubled edge.
-/

@[expose] public section

namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V}

/-- The two choices for the removed edge give all systems of distinct representatives. -/
theorem PairConnected.sdrCount_cycle (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) : sdrCount e = 2 := by
  obtain ⟨i, hi⟩ := hc.exists_delete hp h
  have hn : Fintype.card {j : I // j ≠ i} + 1 = Fintype.card V := by
    have hv := Fintype.card_pos_iff.mpr hc.1
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq, h]
    omega
  have hf := hp.comp (Function.Embedding.subtype (· ≠ i))
  exact (sdrCount_eq_card_of_rooted_delete (e := e) i
    (fun v _ => hi.existsUnique_root hf hn v)).trans (hp.1 i)

/-- The dimension formula equals two on each connected unicyclic component. -/
theorem PairConnected.formula_cycle (hc : PairConnected e) (hp : PairFamily e)
    (h : Fintype.card I = Fintype.card V) : formula e = 2 := by
  rw [formula_square e h, hc.sdrCount_cycle hp h]
  norm_num

end Quantum3SAT
