/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # The leading obstruction to simultaneous product spanning

A fan consists of three distinct triples through a common pair of sites.
Each support contains exactly one site outside that pair, so distinct
triples have distinct third sites. -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

/-- A common pair and pairwise distinct supports on the specified indices. -/
def FanOn (w : Fin m → Triple n) (S : Finset (Fin m)) : Prop :=
  ∃ P : Finset (Fin n), P.card = 2 ∧ (∀ i ∈ S, P ⊆ supports w i) ∧ Set.InjOn w (↑S)

/-- Some three indexed clauses form a fan. -/
def Fan (w : Fin m → Triple n) : Prop :=
  ∃ S ∈ (univ : Finset (Fin m)).powersetCard 3, FanOn w S

/-- A violation of the sparse-subfamily condition on at least four clauses. -/
def HeavyFour (w : Fin m → Triple n) : Prop :=
  ∃ S : Finset (Fin m), 4 ≤ S.card ∧ 2 ≤ S.card ∧ S.card < (heavy (supports w) S).card + 2

end Quantum3SAT
