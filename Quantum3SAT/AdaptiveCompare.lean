/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AdaptivePath
public import Quantum3SAT.TransferStopping

/-! # Finite comparisons for the actual product rows

The observation length may be chosen freely once it exceeds the number of
sites. It is enough for the first `n+1` rows to be transverse products.
All later rows may depend arbitrarily on the observed supports.
-/

@[expose] public section
open Filter Topology Finset
namespace Quantum3SAT

variable {n m : ℕ}

/-- The choice of factors may vary with the length as well as the realized list. -/
theorem adaptive_rate_diff_le (s : Sampling) (hn : 1000 ≤ n) (m : ℕ)
    {f : ProductChoice} (hf : TransverseChoice f) :
    |adaptiveRate s f n m - rate s .matching n m| ≤ 7548 / (n:ℝ) :=
  (sampleProb_diff_le s (fun w : Fin m → Triple n => ¬ SparseInitial w)
    (fun w hw => ((not_not.mp hw).transverse_test (by omega) (hf n m w)).2)).trans
      (sampleProb_not_sparseInitial_le s hn m)

/-- Total variation bound at every finite list length, including censored lists. -/
theorem productFailure_diff_le (s : Sampling) (hn : 1000 ≤ n) (m : ℕ)
    {f : ProductChoice} (hf : TransverseChoice f) (P : ℕ → Prop) :
    |sampleProb s (fun w : Fin m → Triple n => P (productFailure w (f n m w))) -
      sampleProb s (fun w : Fin m → Triple n => P (firstFailure .matching w))| ≤
        7548 / (n:ℝ) := by
  refine (sampleProb_diff_le s (fun w => ¬ SparseInitial w) ?_).trans
    (sampleProb_not_sparseInitial_le s hn m)
  intro w hw
  rw [(not_not.mp hw).productFailure_eq (by omega) (hf n m w)]

/-- Agreement of the first-failure distributions up to the sparsity exception. -/
theorem adaptive_stopping_diff_le (s : Sampling) (hn : 1000 ≤ n)
    {f : ProductChoice} (hf : TransverseChoice f) (P : ℕ → Prop) :
    |adaptiveStoppingProb s f n P - stoppingProb s .matching n P| ≤ 7548 / (n:ℝ) :=
  productFailure_diff_le s hn (6*n) hf P

/-- A selector of rows is constrained only on the initial overloaded segment. -/
def InitiallyTransverse (hm : n+1 ≤ m)
    (r : (Fin m → Triple n) → Fin m → Vec (Fin n)) : Prop :=
  ∀ w, ∃ f : Fin (n+1) → Fin n → LocalVec,
    let e := supports (fun i => w (Fin.castLE hm i))
    Transverse e f ∧ (fun i => r w (Fin.castLE hm i)) = prodRows e f

/-- Restricting a transverse choice to the first overloaded segment. -/
theorem TransverseChoice.initially {f : ProductChoice} (hf : TransverseChoice f)
    (hm : n+1 ≤ m) :
    InitiallyTransverse hm (fun w => prodRows (supports w) (f n m w)) :=
  fun w => ⟨_, (hf n m w).comp (Fin.castLEEmb hm), rfl⟩

/-- Arbitrary continuations of arbitrary feasible length have the same law
up to a single sparsity error. No compatibility of row choices is needed. -/
theorem rowFailure_stopping_diff_le (s : Sampling) (hn : 1000 ≤ n) (hm : n+1 ≤ m)
    (hb : s = .distinct → m ≤ Fintype.card (Triple n))
    {r : (Fin m → Triple n) → Fin m → Vec (Fin n)} (hr : InitiallyTransverse hm r)
    (P : ℕ → Prop) :
    |sampleProb s (fun w => P (rowFailure w (r w))) - stoppingProb s .matching n P| ≤
      7548 / (n:ℝ) := by
  let H := fun v : Fin (n+1) → Triple n => P (firstFailure .matching v)
  have he : sampleProb s H = stoppingProb s .matching n P := by
    have hl : n+1 ≤ 6*n := by omega
    rw [← sampleProb_prefix s (by omega) hl (fun _ => six_le_triples (by omega))]
    refine sampleProb_congr s fun v => ?_
    unfold H
    rw [firstFailure_prefix, min_eq_left ((firstFailure_matching_le v).trans (Nat.le_succ _))]
  rw [← he, ← sampleProb_prefix s (by omega) hm hb]
  refine (sampleProb_diff_le s
    (fun w => ¬ Sparse (supports (fun i => w (Fin.castLE hm i)))) ?_).trans ?_
  · intro w hw
    obtain ⟨f, hf, hrows⟩ := hr w
    rw [stableProducts_of_sparse (w := fun i => w (Fin.castLE hm i))
      (not_not.mp hw) (by omega) f hf m hm w (r w) rfl hrows]
  · exact (sampleProb_prefix_le s (by omega) hm
      (fun v => ¬ Sparse (supports v))).trans
        (sampleProb_not_sparse_le s hn (by unfold horizon; omega))

end Quantum3SAT
