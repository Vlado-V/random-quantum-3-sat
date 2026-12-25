/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferMonotone
public import Quantum3SAT.ProbPrefix
public import Quantum3SAT.LimitsDefs

/-! # Marginal laws and monotonicity of satisfiability probabilities

The distinct model uses the uniform law on embeddings. As in the definition
of `pr`, a probability is zero if the sample space is empty. This convention
preserves monotonicity even beyond the last possible distinct sample size.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m b : ℕ} {P Q : (Fin m → Triple n) → Prop}

theorem sampleProb_mono (s : Sampling) (h : ∀ w, P w → Q w) :
    sampleProb s P ≤ sampleProb s Q := by
  cases s with
  | iid => exact pr_mono h
  | distinct => exact pr_mono (fun w => h w)

theorem sampleProb_congr (s : Sampling) (h : ∀ w, P w ↔ Q w) :
    sampleProb s P = sampleProb s Q :=
  congrArg _ (funext fun w => propext (h w))

theorem sampleProb_diff_le (s : Sampling) (B : (Fin m → Triple n) → Prop)
    (h : ∀ w, ¬ B w → (P w ↔ Q w)) :
    |sampleProb s P - sampleProb s Q| ≤ sampleProb s B := by
  cases s with
  | iid => exact pr_diff_le B h
  | distinct => exact pr_diff_le (fun w : Fin m ↪ Triple n => B w) (fun w => h w)

theorem sampleProb_mem (s : Sampling) (P : (Fin m → Triple n) → Prop) :
    sampleProb s P ∈ Set.Icc (0:ℝ) 1 := by
  cases s <;> exact ⟨pr_nonneg _, pr_le_one _⟩

theorem sampleProb_zero (s : Sampling) (h : ∀ w, ¬ P w) :
    sampleProb s P = 0 := by
  cases s with
  | iid => exact (pr_eq_zero_iff _).mpr h
  | distinct => exact (pr_eq_zero_iff _).mpr fun w => h w

theorem sampleProb_not (s : Sampling) (hn : 3 ≤ n) (hm : m ≤ Fintype.card (Triple n))
    (P : (Fin m → Triple n) → Prop) :
    sampleProb s (fun w => ¬ P w) = 1 - sampleProb s P := by
  cases s with
  | iid =>
    have : Nonempty (Triple n) := triple_nonempty hn
    exact pr_not P
  | distinct =>
    have : Nonempty (Fin m ↪ Triple n) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hm)
    exact pr_not (fun w : Fin m ↪ Triple n => P w)

theorem sampleProb_prefix (s : Sampling) (hn : 3 ≤ n) (h : m ≤ b)
    (hb : s = .distinct → b ≤ Fintype.card (Triple n)) (P : (Fin m → Triple n) → Prop) :
    sampleProb s (fun w : Fin b → Triple n => P (fun i => w (Fin.castLE h i))) =
      sampleProb s P := by
  cases s with
  | iid =>
    have : Nonempty (Triple n) := triple_nonempty hn
    exact pr_prefix h P
  | distinct => exact pr_embedding_prefix h (hb rfl) P

theorem rate_antitone (s : Sampling) (d : Test) (hn : 3 ≤ n) : Antitone (rate s d n) := by
  intro a b h
  unfold rate
  by_cases hb : s = .distinct → b ≤ Fintype.card (Triple n)
  · rw [← sampleProb_prefix s hn h hb]
    exact sampleProb_mono _ fun _ hw => hw.comp (Fin.castLEEmb h)
  · obtain ⟨rfl, hlt⟩ := not_imp.mp hb
    have hempty (w : Fin b ↪ Triple n) : False := hlt (by simpa using Fintype.card_le_of_embedding w)
    unfold sampleProb
    rw [(pr_eq_zero_iff _).mpr (fun w _ => hempty w)]
    exact pr_nonneg _

theorem prefixLaw_rate (s : Sampling) (d : Test) : PrefixLaw (rate s d) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact ⟨rate_antitone s d hn, fun _ => sampleProb_mem s _⟩

theorem firstProb_mono (s : Sampling) (d : Test) :
    ∀ᶠ n : ℕ in atTop, ∀ P Q : ℕ → Prop, (∀ t, P t → Q t) →
      firstProb s d n P ≤ firstProb s d n Q :=
  Eventually.of_forall fun _ _ _ h => sampleProb_mono s (fun _ => h _)

/-- An SDR cannot use more representatives than vertices. -/
theorem rate_matching_zero (s : Sampling) (hm : n < m) :
    rate s .matching n m = 0 := by
  apply sampleProb_zero
  rintro _ ⟨a, ha, _⟩
  exact hm.not_ge (by simpa using Fintype.card_le_of_injective a ha)

end Quantum3SAT
