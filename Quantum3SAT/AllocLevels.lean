/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocWitness
public import Quantum3SAT.AllocSwitch

/-! # First moments by size of the minimal Hall obstruction -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT.Allocation

variable (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

noncomputable def level (l : ℕ) : ℝ :=
  pr (fun w : Core I V => ∃ S ∈ powersetCard l (univ : Finset I),
    ∃ T ∈ powersetCard (l-1) (univ : Finset V), Witness (allocEnds w.val) S T)

theorem failure_le (hMN : Fintype.card I ≤ Fintype.card V) :
    pr (fun w : Core I V => ¬ SDR (allocEnds w.val)) ≤
      ∑ l ∈ Ico 1 (Fintype.card I), level I V l :=
  le_trans (pr_mono fun w => exists_witness w hMN)
    (pr_exists_mem_le _ fun l (w : Core I V) =>
      ∃ S ∈ powersetCard l (univ : Finset I),
      ∃ T ∈ powersetCard (l-1) (univ : Finset V), Witness (allocEnds w.val) S T)

theorem level_le {l : ℕ} {p : ℝ}
    (hp : ∀ S : Finset I, S.card = l → ∀ T : Finset V, T.card = l-1 →
      pr (fun w : Core I V => Witness (allocEnds w.val) S T) ≤ p) :
    level I V l ≤ ((Fintype.card I).choose l : ℝ) * (Fintype.card V).choose (l-1) * p :=
  witness_level_le (fun w : Core I V => allocEnds w.val) hp

variable {I V}

/-- A witness maps every selected slot into the selected bins. -/
theorem witness_le_hits (S : Finset I) (T : Finset V) :
    pr (fun w : Core I V => Witness (allocEnds w.val) S T) ≤
      pr (fun w : {w : I × Fin 3 → V // ∀ b, 2 ≤ allocLoad w b} =>
        ∀ i ∈ S ×ˢ (univ : Finset (Fin 3)), w.val i ∈ T) := by
  rw [← pr_equiv (coreEquiv I V)]
  refine pr_mono fun w h a ha => ?_
  rw [← h.1]
  exact mem_biUnion.mpr ⟨a.1, (mem_product.mp ha).1, mem_image.mpr ⟨a.2, mem_univ _, rfl⟩⟩

/-- For bounded obstruction sizes the elementary switching estimate suffices. -/
theorem small_level_bound {M N l : ℕ} (hMN : M ≤ N)
    (hl : 1 ≤ l) (hl' : l < 20) (hN : 1 ≤ N) :
    (M.choose l : ℝ) * N.choose (l-1) * (3 * ((l-1 : ℕ) : ℝ) / N)^(3*l)
      ≤ 60^60 / (N:ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by positivity
  have h1 : (M.choose l : ℝ) ≤ (N:ℝ)^l := by
    exact_mod_cast (Nat.choose_le_pow M l).trans (Nat.pow_le_pow_left hMN _)
  have h2 : (N.choose (l-1) : ℝ) ≤ (N:ℝ)^(l-1) := by
    exact_mod_cast Nat.choose_le_pow N (l-1)
  have h3 : (3 * ((l-1 : ℕ) : ℝ))^(3*l) ≤ 60^60 :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 3*(l-1) ≤ 60 by omega)) (3*l)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn']
  calc
    _ ≤ (N:ℝ)^l * (N:ℝ)^(l-1) * 60^60 * (N:ℝ) := by gcongr
    _ = 60^60 * (N:ℝ)^(l+(l-1)+1) := by
      rw [pow_succ, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) (by positivity)

theorem small_levels (hMN : Fintype.card I ≤ Fintype.card V) (hN : 1 ≤ Fintype.card V) :
    ∑ l ∈ Ico 1 20, level I V l ≤ (19 : ℝ) * (60^60 / (Fintype.card V : ℝ)) := by
  have h (l : ℕ) (hl : l ∈ Ico 1 20) :
      level I V l ≤ 60^60 / (Fintype.card V : ℝ) := by
    refine le_trans (level_le I V ?_) (small_level_bound hMN (mem_Ico.mp hl).1
      (mem_Ico.mp hl).2 hN)
    intro S hS T hT
    refine (witness_le_hits S T).trans ?_
    simpa only [card_product, card_univ, Fintype.card_fin, hS, hT, Nat.mul_comm l 3] using
      alloc_switch (S ×ˢ (univ : Finset (Fin 3))) T
  simpa only [Nat.card_Ico, show 20 - 1 = (19 : ℕ) by decide, nsmul_eq_mul,
    Nat.cast_ofNat] using sum_le_card_nsmul (Ico 1 20) (level I V) _ h

theorem small_sum_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, M ≤ N → (19 : ℝ) * (60^60 / (N : ℝ)) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((19 : ℝ) * 60^60 / ε)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with M hKM hM
  intro N hMN
  have hN : 0 < N := by omega
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε, ← div_le_iff₀ hε]
  exact hK.le.trans (Nat.cast_le.mpr (hKM.trans hMN))

end Quantum3SAT.Allocation
