/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoupleProb
public import Quantum3SAT.XorRank

/-! # Prefix laws for full rank and consistency -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ}
  {P Q : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop}

theorem coupledProb_mono (s : Sampling) (h : ∀ w b, P w b → Q w b) :
    coupledProb s P ≤ coupledProb s Q := by
  cases s with
  | iid => exact pr_mono (fun z => h z.1 z.2)
  | distinct => exact pr_mono (fun z => h z.1 z.2)

theorem coupledProb_mem (s : Sampling) (P : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) :
    coupledProb s P ∈ Set.Icc (0:ℝ) 1 := by
  cases s <;> exact ⟨pr_nonneg _, pr_le_one _⟩

/-- Both a support list and its right-hand side have uniform prefixes.
A test preserved by restriction has nonincreasing success probabilities. -/
theorem prefixLaw_coupledProb (s : Sampling)
    (P : (n m : ℕ) → (Fin m → Triple n) → (Fin m → ZMod 2) → Prop)
    (h : ∀ n m k (hk : k ≤ m) w b, P n m w b →
      P n k (fun i => w (Fin.castLE hk i)) (fun i => b (Fin.castLE hk i))) :
    PrefixLaw (fun n m => coupledProb s (P n m)) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine ⟨?_, fun _ => coupledProb_mem s _⟩
  intro k m hk
  change coupledProb s (P n m) ≤ coupledProb s (P n k)
  by_cases hm : s = .distinct → m ≤ Fintype.card (Triple n)
  · rw [← coupledProb_prefix s hn hk hm]
    exact coupledProb_mono s (h _ _ _ hk)
  obtain ⟨rfl, hlt⟩ := not_imp.mp hm
  have he (w : Fin m ↪ Triple n) : False :=
    hlt (by simpa using Fintype.card_le_of_embedding w)
  simp only [coupledProb]
  rw [(pr_eq_zero_iff (fun z : (Fin m ↪ Triple n) × (Fin m → ZMod 2) =>
    P n m z.1 z.2)).mpr (fun z _ => he z.1)]
  exact pr_nonneg _

theorem prefixLaw_fullBinaryRank (s : Sampling) :
    PrefixLaw (fun n m => sampleProb s (FullBinaryRank (n := n) (m := m))) := by
  have h := prefixLaw_coupledProb s
    (fun n m w _ => FullBinaryRank (n := n) (m := m) w)
    (fun _ _ _ hk _ _ hw => hw.prefix hk)
  simpa only [coupledProb_support] using h

theorem prefixLaw_xorConsistent (s : Sampling) :
    PrefixLaw (fun n m => coupledProb s (XorConsistent (n := n) (m := m))) :=
  prefixLaw_coupledProb s (fun _ _ => XorConsistent) (fun _ _ _ hk _ _ hw => hw.prefix hk)

theorem coupledProb_or_le (s : Sampling) (P Q : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) :
    coupledProb s (fun w b => P w b ∨ Q w b) ≤ coupledProb s P + coupledProb s Q := by
  cases s <;> exact pr_or_le _ _

private lemma pr_sub_of_imp {Ω : Type} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ w, P w → Q w) :
    pr (fun w => Q w ∧ ¬ P w) = pr Q - pr P := by
  classical
  rw [pr_eq_sum, pr_eq_sum, pr_eq_sum, ← sub_div, ← sum_sub_distrib]
  apply congrArg (· / (Fintype.card Ω : ℝ))
  refine sum_congr rfl fun w _ => ?_
  by_cases hp : P w
  · simp [hp, h w hp]
  · simp [hp]

theorem coupledProb_sub_of_imp (s : Sampling) (h : ∀ w b, P w b → Q w b) :
    coupledProb s (fun w b => Q w b ∧ ¬ P w b) = coupledProb s Q - coupledProb s P := by
  cases s with
  | iid => exact pr_sub_of_imp (fun z => h z.1 z.2)
  | distinct => exact pr_sub_of_imp (fun z => h z.1 z.2)

end Quantum3SAT
