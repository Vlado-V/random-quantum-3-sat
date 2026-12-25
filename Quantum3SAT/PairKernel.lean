/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelComponents
public import Quantum3SAT.PairKernelSharp

/-!
# Deterministic quantum two-site constraints

* `PairFamily.simultaneous` gives product spanning, the signed dimension
  formula, its component evaluation and the SDR criterion on every subgraph.
* `PairFamily.sdr_iff` tests the number of edges and vertices in each component.
* `PairConnected.cycle_generic_line_basis` and its product analogue identify
  the two product lines on a connected unicyclic graph.
* `TriplePair.generic` and `TriplePair.transverse` prove that three generic
  tests on a single pair leave an entangled line in both models.
* `generic_failure_iff_repeated_pair` characterizes exactly when simultaneous
  spanning fails in a loopless multigraph with arbitrary multiplicities.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {e : I → Finset V}

/-- In both models one nonempty principal open suffices for every subgraph. -/
theorem PairFamily.generic_subfamilies [DecidableEq I] (hp : PairFamily e) (M : ClauseModel) :
    Generically (fun x => PairSubfamilyRanks e (M.constraints e x)) := by
  cases M with
  | general =>
    obtain ⟨P, hn, hh⟩ := hp.simultaneous.1
    exact ⟨P, hn, fun x hx => hh (fun i w => x (i, w)) hx⟩
  | product =>
    obtain ⟨P, hn, hh⟩ := transverse_polynomial I V
    exact ⟨P, hn, fun x hx => hp.simultaneous.2 _ (hh (fun i v b => x (i, v, b)) hx e)⟩

/-- For three copies of one pair, either model generically gives a single
entangled line. -/
theorem TriplePair.generic_line (h : TriplePair e) (M : ClauseModel) :
    Generically (fun x => dim e (M.constraints e x) = 1 ∧
      ¬ HasPureSolution e (M.constraints e x) ∧ ¬ Spanned e (M.constraints e x)) := by
  cases M with
  | general =>
    obtain ⟨P, hn, hh⟩ := h.generic
    exact ⟨P, hn, fun x hx => hh (fun i w => x (i, w)) hx⟩
  | product =>
    obtain ⟨P, hn, hh⟩ := transverse_polynomial I V
    exact ⟨P, hn, fun x hx => h.transverse (hh (fun i v b => x (i, v, b)) hx e)⟩

/-- One common exceptional polynomial even suffices for all assignments of
two-site supports to the fixed list of tests. -/
theorem generic_pair_classification (M : ClauseModel) (I V : Type)
    [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] :
    Generically (fun x => ∀ e : I → Finset V, (∀ i, (e i).card = 2) →
      (PairFamily e → PairSubfamilyRanks e (M.constraints e x)) ∧
      (¬ PairFamily e → SubfamilyFailure e (M.constraints e x))) := by
  apply Generically.all
  intro e
  by_cases he : ∀ i, (e i).card = 2
  · by_cases hp : PairFamily e
    · exact (hp.generic_subfamilies M).mono fun _ hx _ => ⟨fun _ => hx, fun hn => (hn hp).elim⟩
    · have hf := (generic_failure_iff_repeated_pair M he).mpr hp
      exact Generically.mono hf fun _ hx _ => ⟨fun hh => (hp hh).elim, fun _ => hx⟩
  · exact Generically.of_forall fun _ h => (he h).elim

end Quantum3SAT
