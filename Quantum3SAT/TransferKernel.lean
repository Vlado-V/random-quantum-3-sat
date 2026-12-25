/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferKernelPath
public import Quantum3SAT.Generic

/-! # Random quantum 3-SAT and the matching problem

In both sampling models, except with probability at most `7548 / n`,
every indexed subfamily through `⌊5n/4⌋` satisfies the rank formula and
has product spanning. On the same event the two generic tests first fail
at the matching obstruction. The continuation statement for actual rows
is `SubfamilyRanks.all_prefixes`.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem sparseCriterion : SparseCriterion := fun _ _ _ hs => hs.sdr_iff

/-- A common choice of generic parameters suffices over all subfamilies. -/
theorem Sparse.uniformKernels {e : I → Finset V} (hs : Sparse e) : UniformKernels e := by
  constructor
  · obtain ⟨P, hP, hgood⟩ := hs.generic_subfamilies
    refine ⟨P, hP, fun c hc S => ?_⟩
    obtain ⟨hspan, hdim⟩ := hgood c hc S
    have h := (hs.comp (Function.Embedding.subtype (· ∈ S))).generic_dims
    exact ⟨hspan, (congrArg Int.ofNat hdim).trans h.2.1,
      (iff_of_eq (congrArg (0 < ·) hdim)).trans h.2.2.1⟩
  · intro f hf S
    let u := Function.Embedding.subtype (· ∈ S)
    exact product_kernel (hs.comp u) (hf.comp u)

variable {n : ℕ}

theorem jointEvent_of_sparse (hn : 4 ≤ n) {w : Fin (horizon n) → Triple n}
    (h : Sparse (supports w)) : JointEvent w :=
  ⟨h.uniformKernels, firstFailure_matching_le w, fun d =>
    ((SparseInitial.iff_of_le w le_rfl).mpr h).firstFailure_eq sparseCriterion hn d⟩

/-- Simultaneous quantum rank, product spanning and first failure for either sampling law. -/
theorem random_quantum_prefix (s : Sampling) (hn : 1000 ≤ n) :
    1 - 7548 / (n:ℝ) ≤ sampleProb s (JointEvent (n := n)) :=
  sampleProb_of_sparse s hn le_rfl (fun _ => jointEvent_of_sparse (by omega))

/-- The error bound has no dependence on the number of clauses. -/
theorem quantum_matching_comparison (s : Sampling) (d : Test) (hn : 1000 ≤ n) (m : ℕ) :
    |rate s d n m - rate s .matching n m| ≤ 7548 / n :=
  rate_diff_le sparseCriterion s d hn m

/-- The entire distribution, including nonmonotone events, is approximated. -/
theorem quantum_matching_first (s : Sampling) (d : Test) (hn : 1000 ≤ n) (P : ℕ → Prop) :
    |firstProb s d n P - firstProb s .matching n P| ≤ 7548 / n :=
  firstProb_diff_le sparseCriterion s d hn P

/-- A single Gaussian window theorem for independent triples implies all four quantum laws. -/
theorem matching_to_quantum_window {α σ : ℝ}
    (h : GaussianWindow (rate .iid .matching) α σ) (s : Sampling) (d : Test) :
    GaussianWindow (rate s d) α σ :=
  gaussianWindow_rate sparseCriterion h s d

end Quantum3SAT
