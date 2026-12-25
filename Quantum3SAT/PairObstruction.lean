/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocWitness
public import Quantum3SAT.PairCover

/-!
# Hall obstructions in the two-choice allocation

A minimal obstruction of size `k` uses `k - 1` sites. Each such site is
incident to at least two of the rows, so it receives at least two slots.
The count allows loops and repeated pairs. The range includes `k = m`
since the full list can itself be a minimal obstruction.
-/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT

open Allocation

/-- A first-moment bound for the failure of two-choice matching. -/
theorem pair_obstruction_le {n m : ℕ} (hn : 0 < n) :
    pr (fun w : PairDraw n m => ¬ SDR (pairEnds w)) ≤
      ∑ k ∈ Icc 1 m, (m.choose k : ℝ) * n.choose (k-1) *
        (((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k))) := by
  let P (k : ℕ) (w : PairDraw n m) :=
    ∃ S ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k-1) (univ : Finset (Fin n)), Witness (pairEnds w) S T
  have h (w : PairDraw n m) (hw : ¬ SDR (pairEnds w)) : ∃ k ∈ Icc 1 m, P k w := by
    obtain ⟨S, T, hsize, hwit⟩ := hall_witness hw
    have hSm := (card_le_univ S).trans_eq (Fintype.card_fin m)
    exact ⟨S.card, mem_Icc.mpr ⟨by omega, hSm⟩, S,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
      mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, hwit⟩
  refine le_trans ((pr_mono h).trans (pr_exists_mem_le _ P)) (sum_le_sum fun k hk => ?_)
  have hk' := (mem_Icc.mp hk).1
  have hfixed (S : Finset (Fin m)) (hS : S.card = k)
      (T : Finset (Fin n)) (hT : T.card = k-1) :=
    pr_pair_witness_le hn (T := T) hS (by omega)
  simpa only [Fintype.card_fin] using witness_level_le (fun w : PairDraw n m =>
    pairEnds w) hfixed

end Quantum3SAT
