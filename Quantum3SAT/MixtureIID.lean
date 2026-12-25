/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MixtureCoupling
public import Quantum3SAT.TransferKernel

/-!
# Simultaneous kernels for independent supports of sizes at most three

A single coupling controls all subfamilies. For each position, shorten
a uniform triple to the prescribed size. Shrinking supports can only
remove sites of degree at least three from each subfamily.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n m : ℕ} {d : Fin m → ℕ}

/-- The sparsity failure probability for a list of smaller supports
is bounded by that for independent uniform triples. -/
theorem pr_mixture_not_sparse_le (hn : 1000 ≤ n) (hm : m ≤ horizon n) (hd : ∀ i, d i ≤ 3) :
    pr (fun w : Mixture n d => ¬ Sparse (mixSupports w)) ≤ 7500 / n := by
  have h : ∀ i, d i ≤ n := fun i => (hd i).trans (by omega)
  have g : ∀ i : Fin m, 3 ≤ n := fun _ => by omega
  refine le_trans ?_ (pr_not_sparse_le hn hm)
  rw [← pr_initialSupports h, ← pr_initialSupports (d := fun _ : Fin m => 3) g
    (fun w => ¬ Sparse (mixSupports w))]
  exact pr_mono fun w hw hs => hw (hs.shrink (initialSupports_subset h g hd w))

/-- A single open condition on general rows and every transverse choice
of product rows give the rank and spanning conclusions for all subfamilies. -/
theorem pr_mixture_iid (hn : 1000 ≤ n) (hm : m ≤ horizon n) (hd : ∀ i, d i ≤ 3) :
    1 - 7500 / (n:ℝ) ≤ pr (fun w : Mixture n d => UniformKernels (mixSupports w)) := by
  have h : ∀ i, d i ≤ n := fun i => (hd i).trans (by omega)
  have : Nonempty (Mixture n d) := ⟨initialSupports h (fun _ => Equiv.refl _)⟩
  refine le_trans ?_ (pr_mono (P := fun w : Mixture n d => Sparse (mixSupports w))
    (fun _ hw => hw.uniformKernels))
  have he := pr_mixture_not_sparse_le hn hm hd
  rw [pr_not] at he
  linarith

end Quantum3SAT
