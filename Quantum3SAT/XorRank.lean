/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorRankBasic
public import Quantum3SAT.XorLinear

/-! # Full rank of the binary incidence matrix on triples -/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {n m : ℕ} {u : Toss n m} {w : Fin m → Triple n}

/-- The binary matrix is unchanged by choosing any ordering of each triple. -/
theorem binaryIncidence_eq (h : supports w = ends u) :
    binaryIncidence w = Matrix.of (xorRow u) := by
  ext i v
  change (if v ∈ supports w i then (1 : ZMod 2) else 0) = xorRow u i v
  rw [xorRow_eq_sum, ← sum_supports_eq_endpoints h (fun k => if k = v then (1 : ZMod 2) else 0) i,
    sum_ite_eq']

/-- A rank deficit is equivalent to a nonempty even set of ordered rows. -/
theorem fullBinaryRank_iff (h : supports w = ends u) : FullBinaryRank w ↔ ¬ xorBad u := by
  rw [FullBinaryRank, binaryIncidence_eq h, not_xorBad_iff_rank_eq_card, Fintype.card_fin]

/-- Independent binary rows give a system of distinct representatives. -/
theorem FullBinaryRank.sdr (hw : FullBinaryRank w) : SDR (supports w) := by
  obtain ⟨u, h⟩ := supports_eq_ends w
  rw [h]
  exact sdr_of_not_xorBad ((fullBinaryRank_iff h).mp hw)

end Quantum3SAT
