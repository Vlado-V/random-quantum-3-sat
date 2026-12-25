/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelDefs
public import Quantum3SAT.SlotsBasic
public import Quantum3SAT.DimFormulaPseudoforest
public import Quantum3SAT.TransferKernel

/-!
# Why pairs of multiplicity at most two satisfy the sparsity criterion

If `m` pair supports have `m - 1` sites of degree at least three, the
incidence count gives `3(m - 1) ≤ 2m`. As a heavy site needs at least three
edges, equality holds. All three edges are then the very same pair.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I J V : Type} [Fintype I] [DecidableEq V] {e : I → Finset V}

/-- Taking a subfamily preserves both the arity and multiplicity requirements. -/
theorem PairFamily.comp [Fintype J] (hp : PairFamily e) (a : J ↪ I) : PairFamily (e ∘ a) := by
  refine ⟨fun j => hp.1 (a j), fun E => ?_⟩
  rw [← card_map (f := a)]
  refine (card_le_card ?_).trans (hp.2 E)
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

variable [Fintype V]

theorem PairFamily.sparse (hp : PairFamily e) : Sparse e := by
  by_contra hn
  obtain ⟨S, hS, _, T, hT, ht⟩ := exists_sparse_obstruction hn
  have hcount : T.card * 3 ≤ S.card * 2 := by
    calc
      _ = ∑ _v ∈ T, 3 := by simp
      _ ≤ ∑ v ∈ T, deg e S v := sum_le_sum fun _ hv => (mem_filter.mp (ht hv)).2
      _ = ∑ i ∈ S, (e i ∩ T).card := sum_deg_eq_incidence e S T
      _ ≤ ∑ i ∈ S, (e i).card := sum_le_sum fun _ _ => card_le_card inter_subset_left
      _ = S.card * 2 := by simp [hp.1]
  have h3 : S.card = 3 := by omega
  have hsub : S ⊆ univ.filter (fun i => e i = T) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ i, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro v hv
      have hdeg := (mem_filter.mp (ht hv)).2
      have he : S.filter (fun j => v ∈ e j) = S :=
        eq_of_subset_of_card_le (filter_subset _ _) (h3.trans_le hdeg)
      have hm : i ∈ S.filter (fun j => v ∈ e j) := he.symm ▸ hi
      exact (mem_filter.mp hm).2
    · rw [hp.1]
      omega
  have := (card_le_card hsub).trans (hp.2 T)
  omega

/-- In either clause model the alternating formula, product spanning and
SDR criterion hold simultaneously on every indexed subgraph. -/
theorem PairFamily.uniformKernels [DecidableEq I] (hp : PairFamily e) :
    UniformKernels e :=
  hp.sparse.uniformKernels

end Quantum3SAT
