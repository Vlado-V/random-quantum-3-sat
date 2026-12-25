/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoupleDefs
public import Quantum3SAT.TransferKernel
public import Quantum3SAT.ProbTendsto

/-! # Comparison on a common space of triples and binary right-hand sides -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ} {P Q : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop}

private lemma pr_prod_average {Ω B : Type} [Fintype Ω] [Fintype B] (P : Ω → B → Prop) :
    pr (fun z : Ω × B => P z.1 z.2) =
      (∑ b, pr (fun w => P w b)) / Fintype.card B := by
  classical
  simp only [pr, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [sum_comm, ← sum_div, div_div]

/-- The uniform product law averages the support probabilities over the
independent choices of the right-hand side. -/
theorem coupledProb_average (s : Sampling) (P : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) :
    coupledProb s P =
      (∑ b, sampleProb s (fun w => P w b)) / Fintype.card (Fin m → ZMod 2) := by
  cases s with
  | iid => exact pr_prod_average P
  | distinct => exact pr_prod_average (fun w : Fin m ↪ Triple n => P w)

theorem coupledProb_support (s : Sampling) (A : (Fin m → Triple n) → Prop) :
    coupledProb s (fun w _ => A w) = sampleProb s A := by
  cases s with
  | iid => exact pr_left (A := Fin m → ZMod 2) A
  | distinct => exact pr_left (A := Fin m → ZMod 2) (fun w : Fin m ↪ Triple n => A w)

theorem coupledProb_diff_le (s : Sampling) (B : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop)
    (h : ∀ w b, ¬ B w b → (P w b ↔ Q w b)) :
    |coupledProb s P - coupledProb s Q| ≤ coupledProb s B := by
  cases s with
  | iid => exact pr_diff_le _ (fun z => h z.1 z.2)
  | distinct => exact pr_diff_le _ (fun z => h z.1 z.2)

theorem coupledProb_not (s : Sampling) (hn : 100 ≤ n) (hm : m ≤ horizon n)
    (P : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) :
    coupledProb s (fun w b => ¬ P w b) = 1 - coupledProb s P := by
  cases s with
  | iid =>
    have : Nonempty (Triple n) := triple_nonempty (by omega)
    exact pr_not (fun z : (Fin m → Triple n) × (Fin m → ZMod 2) => P z.1 z.2)
  | distinct =>
    have : Nonempty (Fin m ↪ Triple n) :=
      Function.Embedding.nonempty_of_card_le (by
        simpa using hm.trans (horizon_le_triples (by omega)))
    exact pr_not (fun z : (Fin m ↪ Triple n) × (Fin m → ZMod 2) => P z.1 z.2)

/-- Disagreement of the binary tests with the matching criterion. -/
def XorError (w : Fin m → Triple n) (b : Fin m → ZMod 2) : Prop :=
  ¬ ((FullBinaryRank w ↔ SDR (supports w)) ∧ (XorConsistent w b ↔ SDR (supports w)))

/-- Adding both quantum tests to the binary comparison costs at most the
probability that the sparsity criterion fails. -/
theorem iid_xor_disagreement_le (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    coupledProb .iid (fun w b => ¬ XorAgreement (n := n) (m := m) w b) ≤
      coupledProb .iid (XorError (n := n) (m := m)) + 7500 / n := by
  let B (z : (Fin m → Triple n) × (Fin m → ZMod 2)) := XorError z.1 z.2
  let S (w : Fin m → Triple n) := ¬ Sparse (supports w)
  refine le_trans ?_ ((pr_or_le B (fun z => S z.1)).trans
    (add_le_add le_rfl ((pr_left (A := Fin m → ZMod 2) S).le.trans (pr_not_sparse_le hn hm))))
  apply pr_mono
  intro z hz
  by_cases hs : Sparse (supports z.1)
  · left
    intro ha
    exact hz ⟨hs.sdr_iff.1, hs.sdr_iff.2, ha⟩
  · exact .inr hs

section Pair

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]

private lemma pr_map_first (f : U → A)
    (hf : ∀ P, pr (fun u => P (f u)) = pr P) (P : A → B → Prop) :
    pr (fun z : U × B => P (f z.1) z.2) = pr (fun z : A × B => P z.1 z.2) := by
  rw [pr_prod_average (fun u b => P (f u) b), pr_prod_average P]
  exact congrArg (· / (Fintype.card B : ℝ)) (sum_congr rfl (fun b _ => hf (fun a => P a b)))

/-- Uniform marginals are preserved by separate maps on a product space
when the two inputs are independent and each map preserves its own uniform law. -/
theorem pr_independent_map (f : U → A) (g : V → B)
    (hf : ∀ P, pr (fun u => P (f u)) = pr P)
    (hg : ∀ P, pr (fun v => P (g v)) = pr P) (P : A → B → Prop) :
    pr (fun z : U × V => P (f z.1) (g z.2)) = pr (fun z : A × B => P z.1 z.2) := by
  rw [pr_map_first f hf (fun a v => P a (g v))]
  exact (pr_equiv (Equiv.prodComm V A) (fun z => P z.1 (g z.2))).symm.trans
    ((pr_map_first g hg (fun b a => P a b)).trans
      (pr_equiv (Equiv.prodComm B A) (fun z => P z.1 z.2)))

end Pair

/-- Restrict both the support list and the right-hand side. -/
theorem coupledProb_prefix {k : ℕ} (s : Sampling) (hn : 3 ≤ n) (hk : k ≤ m)
    (hm : s = .distinct → m ≤ Fintype.card (Triple n))
    (P : (Fin k → Triple n) → (Fin k → ZMod 2) → Prop) :
    coupledProb s (fun w : Fin m → Triple n => fun b =>
      P (fun i => w (Fin.castLE hk i)) (fun i => b (Fin.castLE hk i))) = coupledProb s P := by
  have : Nonempty (Triple n) := triple_nonempty hn
  cases s with
  | iid =>
    exact pr_independent_map
      (fun w : Fin m → Triple n => fun i => w (Fin.castLE hk i))
      (fun b : Fin m → ZMod 2 => fun i => b (Fin.castLE hk i))
      (pr_prefix hk) (pr_prefix hk) P
  | distinct =>
    exact pr_independent_map
      (fun w : Fin m ↪ Triple n => (Fin.castLEEmb hk).trans w)
      (fun b : Fin m → ZMod 2 => fun i => b (Fin.castLE hk i))
      (pr_embedding_sublist _ (by simpa using hm rfl)) (pr_prefix hk)
      (fun w : Fin k ↪ Triple n => P w)

end Quantum3SAT
