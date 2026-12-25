/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferLaws
public import Quantum3SAT.Minors

/-! # A deterministic stopping bound for generic triples

Choose a product basis row independently at every clause. A given word
survives a row with probability `7/8`. If the expected number of surviving
words is below one then some such rows annihilate the entire kernel, so
both generic dimensions vanish. In particular six clauses per site suffice
for every list, even if the same triple occurs many times.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {V : Type} [Fintype V] [DecidableEq V] {n m : ℕ}

private theorem miss_basis_prob (E : Finset V) (hE : E.card = 3) (x : Word V) :
    pr (fun y : Word V => ¬ ∀ v ∈ E, y v = x v) = 7/8 := by
  rw [pr_not, pr_all_mem E (fun v b => b = x v)]
  simp only [pr_eq_value, Bit, Fintype.card_fin, prod_const, hE]
  norm_num

private theorem exists_basis_cover (w : Fin m → Triple n)
    (h : (2:ℝ)^n * (7/8)^m < 1) :
    ∃ f : Fin m → Word (Fin n), ∀ x : Word (Fin n), ∃ i,
      ∀ v ∈ supports w i, f i v = x v := by
  let A (x : Word (Fin n)) (f : Fin m → Word (Fin n)) :=
    ∀ i, ¬ ∀ v ∈ supports w i, f i v = x v
  have hp (x : Word (Fin n)) : pr (A x) = (7/8)^m := by
    unfold A
    rw [pr_pi (fun i (y : Word (Fin n)) => ¬ ∀ v ∈ supports w i, y v = x v)]
    have hi (i : Fin m) := miss_basis_prob (supports w i) (w i).2 x
    simp only [hi, prod_const, card_univ, Fintype.card_fin]
  have hk : pr (fun f => ∃ x, A x f) < 1 := by
    refine (pr_exists_le A).trans_lt ?_
    simp only [hp, sum_const, card_univ, Word, Bit, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  by_contra! hh
  have hfull : pr (fun f => ∃ x, A x f) = 1 :=
    (pr_congr (P := fun f => ∃ x, A x f) (Q := fun _ => True)
      (fun f => iff_true_intro (by simpa [A] using hh f))).trans pr_true
  exact hk.ne hfull

private theorem lifted_basis (E : Finset V) (f x : Word V) (h : ∀ v ∈ E, f v = x v) :
    lifted E (prodRow E (fun v t => if t = f v then 1 else 0)) x =
      fun y => if y = x then 1 else 0 := by
  funext y
  by_cases he : y = x
  · subst y
    simp only [lifted, prodRow, ite_true, implies_true]
    exact prod_eq_one fun v hv => ite_eq_left (h v hv).symm
  rw [ite_eq_right he]
  unfold lifted
  split
  · rename_i h'
    have hex : ∃ v ∈ E, y v ≠ f v := by
      by_contra! ha
      refine he (funext fun v => ?_)
      by_cases hv : v ∈ E
      · exact (ha v hv).trans (h v hv)
      · exact h' v hv
    obtain ⟨v, hv, hne⟩ := hex
    exact prod_eq_zero hv (ite_eq_right hne)
  · rfl

/-- Deterministic first-moment criterion for an empty generic kernel. -/
theorem pDim_zero_of_few_survivors (w : Fin m → Triple n)
    (h : (2:ℝ)^n * (7/8)^m < 1) : pDim (supports w) = 0 := by
  obtain ⟨f, hf⟩ := exists_basis_cover w h
  let a : Fin m → Fin n → LocalVec := fun i v t => if t = f i v then 1 else 0
  have hz : solution (supports w) (prodRows (supports w) a) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun ψ hψ => ?_
    funext x
    obtain ⟨i, hi⟩ := hf x
    have hx := mem_solution.mp hψ i x
    rw [prodRows, lifted_basis _ _ _ hi] at hx
    simpa using hx
  exact Nat.eq_zero_of_le_zero ((pDim_le _ a).trans (Submodule.finrank_eq_zero.mpr hz).le)

/-- Six clauses per site force both generic tests and the matching test to fail. -/
theorem test_fails_six (d : Test) (w : Fin m → Triple n) (hn : 0 < n) (hm : 6*n ≤ m) :
    ¬ d.holds (supports w) := by
  have h : (2:ℝ)^n * (7/8)^m < 1 := by
    calc
      _ ≤ (2:ℝ)^n * (7/8)^(6*n) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
      _ = ((2:ℝ) * (7/8)^6)^n := by rw [pow_mul, mul_pow]
      _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hp := pDim_zero_of_few_survivors w h
  cases d with
  | general => exact not_lt.mpr ((gDim_le_pDim _).trans hp.le)
  | product => exact not_lt.mpr hp.le
  | matching =>
    rintro ⟨a, ha, _⟩
    have : m ≤ n := by simpa using Fintype.card_le_of_injective a ha
    omega

/-- All possible lists have failed by this many clauses. -/
theorem firstFailure_le_six (d : Test) (w : Fin m → Triple n) (hn : 0 < n) :
    firstFailure d w ≤ 6*n := by
  by_contra! hh
  obtain ⟨_, h⟩ := (lt_firstFailure_iff _ _ _).mp hh
  exact test_fails_six d _ hn le_rfl h

end Quantum3SAT
