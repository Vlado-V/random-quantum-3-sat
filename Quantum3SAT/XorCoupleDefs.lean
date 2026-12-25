/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorRankDefs
public import Quantum3SAT.TransferDefs

/-! # Quantum and binary systems on the same random triples -/

@[expose] public section
namespace Quantum3SAT
variable {n m : ℕ}

/-- Simultaneous agreement of generic quantum satisfiability in both row
models, existence of an SDR, full binary row rank and XORSAT. -/
def XorAgreement (w : Fin m → Triple n) (b : Fin m → ZMod 2) : Prop :=
  (0 < gDim (supports w) ↔ SDR (supports w)) ∧
  (0 < pDim (supports w) ↔ SDR (supports w)) ∧
  (FullBinaryRank w ↔ SDR (supports w)) ∧ (XorConsistent w b ↔ SDR (supports w))

end Quantum3SAT
