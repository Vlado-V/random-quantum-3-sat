/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MixtureIID
public import Quantum3SAT.MixtureDistinct
public import Quantum3SAT.MixtureLimit

/-!
# Random pairs, triples and their mixtures

The exceptional probability is bounded uniformly over lists of sizes.
In particular, the same bound applies after averaging over a random
list chosen independently of the subsequent sampling of the supports.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT

variable {n m : ℕ} {d : Fin m → ℕ}

/-- For every list of pairs and triples through the horizon, the rank
formula, product spanning and matching criterion hold simultaneously on
all indexed subfamilies, outside an event of probability at most
`750000 / n`. This holds under either sampling convention. -/
theorem random_quantum_mixture (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) :
    1 - 750000 / (n:ℝ) ≤ mixtureProb s (fun w : Mixture n d => UniformKernels (mixSupports w)) := by
  have h := pr_mixture_iid hn hm (fun i => (hd i).2)
  cases s with
  | iid =>
    exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (by norm_num : (7500:ℝ) ≤ 750000) (Nat.cast_nonneg n)) 1) h
  | distinct =>
    rw [show (750000:ℝ) = 100 * 7500 by norm_num, mul_div_assoc]
    exact pr_conditional_distinct_ge hn hm hd _ h

/-- A random size sequence with an arbitrary finite law inherits the
same bound, provided the conditional support law is uniform. -/
theorem random_quantum_mixture_weighted (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (D : Ω → Fin m → ℕ) (hd : ∀ ω i, 2 ≤ D ω i ∧ D ω i ≤ 3) :
    1 - 750000 / (n:ℝ) ≤ ∑ ω, p ω * mixtureProb s
      (fun w : Mixture n (D ω) => UniformKernels (mixSupports w)) := by
  calc
    _ = ∑ ω, p ω * (1 - 750000 / (n:ℝ)) := by rw [← sum_mul, ht, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (random_quantum_mixture s hn hm (hd ω)) (hp ω)

end Quantum3SAT
