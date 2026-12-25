/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AdaptiveDefs
public import Quantum3SAT.TransferKernel

/-! # One event controls all transverse product choices

The common event depends only on the supports. An initial segment of
length `n+1` already determines first failure for every possible continuation.
-/

@[expose] public section
open Filter Topology Finset
namespace Quantum3SAT

variable {n m : ℕ} {w : Fin m → Triple n} {f : Fin m → Fin n → LocalVec}

/-- Passing the matching test at the same prefixes gives the same stopping time. -/
theorem rowFailure_eq_matching {r : Fin m → Vec (Fin n)}
    (h : ∀ j, ∀ hj : j ≤ m,
      0 < dim (supports (fun i => w (Fin.castLE hj i))) (fun i => r (Fin.castLE hj i)) ↔
        SDR (supports (fun i => w (Fin.castLE hj i)))) :
    rowFailure w r = firstFailure .matching w := by
  unfold rowFailure firstFailure
  congr 1
  ext j
  exact not_congr (exists_congr (h j))

/-- An overloaded sparse list determines first failure, even for an extension
by rows which need not have product form. -/
theorem stableProducts_of_sparse (hs : Sparse (supports w)) (hm : n < m) :
    StableProducts w := by
  intro f hf b hb v r hv hr
  have h := hs.uniformKernels.2 f hf
  calc
    rowFailure v r = firstFailure .matching v :=
      rowFailure_eq_matching fun j hj => (h.all_prefixes hm hb v r hv hr j hj).2.1
    _ = firstFailure .matching w := by
      rw [← hv, firstFailure_prefix, min_eq_left ((firstFailure_matching_le v).trans (by omega))]

/-- A prefix of length `n+1` suffices to determine first failure simultaneously
for every transverse product choice and all later rows. -/
theorem adaptive_stability (s : Sampling) (hn : 1000 ≤ n) :
    1 - 7548 / (n:ℝ) ≤ sampleProb s (StableProducts (n := n) (m := n+1)) :=
  sampleProb_of_sparse s hn (by unfold horizon; omega)
    (fun _ hs => stableProducts_of_sparse hs (by omega))

/-- Once the initial segment is sparse, the product-span and matching tests
apply at the full list length, however long it may be. -/
theorem SparseInitial.transverse_test (hw : SparseInitial w) (hn : 4 ≤ n)
    (hf : Transverse (supports w) f) :
    Spanned (supports w) (prodRows (supports w) f) ∧
    (0 < dim (supports w) (prodRows (supports w) f) ↔ SDR (supports w)) := by
  rcases le_total m (horizon n) with hm | hm
  · obtain ⟨hspan, _, hpos⟩ := product_kernel ((iff_of_le w hm).mp hw) hf
    exact ⟨hspan, hpos⟩
  · let hk := min_le_left m (horizon n)
    let v := fun i => w (Fin.castLE hk i)
    have hsp : Sparse (supports v) := hw
    have h := hsp.uniformKernels.2 _ (hf.comp (Fin.castLEEmb hk))
    have hl : n < min m (horizon n) := by unfold horizon at *; omega
    have hp := h.all_prefixes hl hk w (prodRows (supports w) f) rfl rfl m le_rfl
    exact ⟨hp.1, hp.2.1⟩

/-- Agreement holds for the prefixes of the chosen rows themselves. -/
theorem SparseInitial.productFailure_eq (hw : SparseInitial w) (hn : 4 ≤ n)
    (hf : Transverse (supports w) f) :
    productFailure w f = firstFailure .matching w :=
  rowFailure_eq_matching fun _ hj =>
    ((hw.restrict hj).transverse_test hn (hf.comp (Fin.castLEEmb hj))).2

end Quantum3SAT
