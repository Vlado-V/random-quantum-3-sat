/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Quantum3SAT.AllocSwitch
public import Quantum3SAT.AllocWitness

/-!
# Small binary dependences in a constrained allocation

If every selected load is even, there can be at most half as many occupied
bins as selected slots. The minimum-load switching estimate then bounds the
probability of concentrating those slots in any prescribed set of bins.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT.XorSmall

variable {I V : Type} [DecidableEq V]

theorem image_card_le {A : Type} [Fintype A] (u : A → V)
    (hu : ∀ v, Even (allocLoad u v)) :
    2 * (univ.image u).card ≤ Fintype.card A := by
  have hmin (v) (hv : v ∈ univ.image u) : 2 ≤ allocLoad u v := by
    obtain ⟨a, ha, h⟩ := mem_image.mp hv
    have hp : 0 < allocLoad u v := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
    obtain ⟨k, hk⟩ := hu v
    omega
  calc
    _ = ∑ _v ∈ univ.image u, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ univ.image u, allocLoad u v := sum_le_sum hmin
    _ ≤ Fintype.card A := by
      unfold allocLoad
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_le_univ _

variable [Fintype V] {l t : ℕ}

/-- Enlarge the occupied bins to a set of a specified cardinality. -/
theorem evenRows_cover {w : I → Fin 3 → V} {S : Finset I} (h : evenRows w S)
    (hl : S.card = l) (ht : 3*l/2 ≤ t) (htV : t ≤ Fintype.card V) :
    ∃ T ∈ powersetCard t (univ : Finset V),
      ∀ p ∈ S ×ˢ (univ : Finset (Fin 3)), w p.1 p.2 ∈ T := by
  let u : S × Fin 3 → V := Function.uncurry (fun i : S => w i.val)
  have hu := image_card_le u h
  rw [Fintype.card_prod, Fintype.card_coe, hl, Fintype.card_fin] at hu
  obtain ⟨T, hT, hsub, hcard⟩ := exists_subsuperset_card_eq (subset_univ (univ.image u))
    (show (univ.image u).card ≤ t by omega) (by simpa using htV)
  refine ⟨T, mem_powersetCard.mpr ⟨hsub, hcard⟩, fun p hp => hT ?_⟩
  exact mem_image.mpr ⟨(⟨p.1, (mem_product.mp hp).1⟩, p.2), mem_univ _, rfl⟩

variable [Fintype I]

theorem fixed_rows (S : Finset I) (hS : S.card = l)
    (ht : 3*l/2 ≤ t) (htV : t ≤ Fintype.card V) :
    pr (fun w : Allocation.Core I V => evenRows w.val S) ≤
      (Fintype.card V).choose t * (3 * (t:ℝ) / Fintype.card V)^(3*l) := by
  let E (T : Finset V) (w : Allocation.Core I V) :=
    ∀ p ∈ S ×ˢ (univ : Finset (Fin 3)), w.val p.1 p.2 ∈ T
  have hbound (T : Finset V) (hT : T ∈ powersetCard t univ) :
      pr (E T) ≤ (3 * (t:ℝ) / Fintype.card V)^(3*l) := by
    have hsw := alloc_switch (S ×ˢ (univ : Finset (Fin 3))) T
    rw [← pr_equiv (Allocation.coreEquiv I V), card_product, hS, card_univ, Fintype.card_fin,
      Nat.mul_comm l 3, (mem_powersetCard.mp hT).2] at hsw
    exact hsw
  refine le_trans (pr_mono (fun _ h => evenRows_cover h hS ht htV)) ?_
  refine le_trans (pr_exists_mem_le (powersetCard t univ) E) ?_
  simpa only [nsmul_eq_mul, card_powersetCard, card_univ] using
    sum_le_card_nsmul (powersetCard t univ) (fun T => pr (E T)) _ hbound

theorem level_le (I V : Type) [Fintype I] [Fintype V] [DecidableEq V]
    (ht : 3*l/2 ≤ t) (htV : t ≤ Fintype.card V) :
    xorLevel (I := I) (V := V) l ≤
      ((Fintype.card I).choose l : ℝ) * (Fintype.card V).choose t *
        (3 * (t:ℝ) / Fintype.card V)^(3*l) := by
  let E (S : Finset I) (w : Allocation.Core I V) := evenRows w.val S
  refine le_trans ?_ (le_trans (pr_exists_mem_le (powersetCard l univ) E) ?_)
  · apply pr_mono
    rintro w ⟨S, hS, h⟩
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩, h⟩
  · simpa only [nsmul_eq_mul, card_powersetCard, card_univ, mul_assoc] using
      sum_le_card_nsmul (powersetCard l univ) (fun S => pr (E S)) _
        (fun S hS => fixed_rows S (mem_powersetCard.mp hS).2 ht htV)

end Quantum3SAT.XorSmall
