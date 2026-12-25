/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanFailureUpper
public import Quantum3SAT.FanObstructionEmbedding
public import Quantum3SAT.FanLift

/-!
# A fan detects generic failure outside the larger obstructions

Each fan witnesses a nonspanning subfamily in both models. Conversely, if
the larger obstruction and the fan are absent, product solutions span every
subfamily on a nonempty principal open. The opens can be chosen uniformly
over the finitely many support lists of a fixed size.
-/

@[expose] public section
namespace Quantum3SAT
variable {n m : ℕ} {w : Fin m → Triple n}

/-- Three distinct clauses sharing a pair of sites generically fail product spanning. -/
theorem Fan.failure (h : Fan w) (M : ClauseModel) :
    M.genericFailure (supports w) := by
  obtain ⟨a, b, he⟩ := h.exists_embedding
  cases M with
  | general =>
    obtain ⟨P, hn, hp⟩ := flower_generic_failure (supports w) a b he
    exact ⟨P, hn, fun x hx => SubfamilyFailure.of_embedding a
      (hp (fun i u => x (i, u)) hx)⟩
  | product =>
    obtain ⟨P, hn, hp⟩ := flower_product_failure (supports w) a b he
    exact ⟨P, hn, fun x hx => SubfamilyFailure.of_embedding a
      (hp (fun i v c => x (i, v, c)) hx)⟩

/-- Among lists with no larger obstruction, fans are exactly the support
lists exhibiting generic failure of simultaneous spanning. -/
theorem failure_iff_fan (M : ClauseModel) (h : ¬ HeavyFour w) :
    M.genericFailure (supports w) ↔ Fan w :=
  ⟨fun hf => (fan_or_heavy_of_failure M hf).resolve_right h, fun hf => hf.failure M⟩

/-- One polynomial certifies the detection result for all lists simultaneously. -/
theorem generic_fan_detection (M : ClauseModel) (m n : ℕ) :
    Generically (fun x => ∀ w : Fin m → Triple n, ¬ HeavyFour w →
      (SubfamilyFailure (supports w) (M.constraints (supports w) x) ↔ Fan w)) := by
  apply Generically.all
  intro w
  by_cases h : HeavyFour w
  · exact Generically.of_forall fun _ h' => (h' h).elim
  by_cases hf : Fan w
  · exact Generically.mono (hf.failure M) fun _ hx _ => ⟨fun _ => hf, fun _ => hx⟩
  have ho : NoObstruction (supports w) := by
    by_contra hn
    exact h ((fan_or_bad_of_obstruction hn).resolve_left hf)
  exact (ho.generic_success (fun i => (w i).property.le) M).mono
    fun _ hx _ => ⟨fun h' => (hx h').elim, fun h' => (hf h').elim⟩

end Quantum3SAT
