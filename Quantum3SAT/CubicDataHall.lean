/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofCubicDefs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Matching and relabelling the cubic case

When every active site has degree at least three, every clause has size
at most three, and active sites are at least as numerous as clauses,
double counting forces equality throughout. Hall's theorem then gives a
matching covering both sides. Its inverse labels active sites by clauses.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

omit [Fintype V] in
private theorem cubic_incidence_sum (e : I → Finset V) (s : Finset I) :
    ∑ i ∈ s, (e i).card = ∑ v ∈ s.biUnion e, deg e s v := by
  rw [sum_card_eq_sum_biUnion_card]
  refine sum_congr rfl fun v _ => ?_
  unfold deg
  congr 1
  ext i
  simp

/-- Both sides of the incidence graph on active sites are cubic, and a
matching covers every clause and every active site. -/
theorem cubic_matching (har : ∀ i, (e i).card ≤ 3)
    (hd : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2)
    (hc : Fintype.card I ≤ (heavy e univ).card) :
    (∀ i, (e i).card = 3) ∧ (∀ v ∈ univ.biUnion e, deg e univ v = 3) ∧
      ∃ a : I ↪ V, (∀ i, a i ∈ e i) ∧ ∀ v ∈ univ.biUnion e, ∃ i, a i = v := by
  have h3 (v : V) (hv : v ∈ univ.biUnion e) : 3 ≤ deg e univ v := by
    obtain ⟨i, hi, hiv⟩ := mem_biUnion.mp hv
    have hpos : 0 < deg e univ v := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hiv⟩⟩
    obtain ⟨h1, h2⟩ := hd v
    omega
  have hsub : heavy e univ ⊆ univ.biUnion e := by
    intro v hv
    have hpos : 0 < deg e univ v := lt_of_lt_of_le (by decide : 0 < 3) (mem_filter.mp hv).2
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    exact mem_biUnion.mpr ⟨i, mem_filter.mp hi⟩
  have hle : (∑ _i : I, (3 : ℕ)) ≤ ∑ _v ∈ univ.biUnion e, (3 : ℕ) := by
    simpa only [sum_const, smul_eq_mul, card_univ] using
      Nat.mul_le_mul_right 3 (hc.trans (card_le_card hsub))
  have hu (i : I) (_ : i ∈ univ) := har i
  have hupper := sum_le_sum hu
  have hlower := sum_le_sum h3
  have heq := cubic_incidence_sum e univ
  have hrow (i : I) : (e i).card = 3 :=
    (sum_eq_sum_iff_of_le hu).mp
      (hupper.antisymm (hle.trans (hlower.trans heq.ge))) i (mem_univ _)
  have hcol (v : V) (hv : v ∈ univ.biUnion e) : deg e univ v = 3 :=
    ((sum_eq_sum_iff_of_le h3).mp
      (hlower.antisymm (heq.ge.trans (hupper.trans hle))) v hv).symm
  have hcard : (univ.biUnion e).card ≤ Fintype.card I := by
    have h := hlower.trans (heq.ge.trans hupper)
    simp only [sum_const, smul_eq_mul, card_univ] at h
    omega
  have hall (s : Finset I) : s.card ≤ (s.biUnion e).card := by
    have hle' (v : V) (hv : v ∈ s.biUnion e) : deg e s v ≤ 3 := by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      rw [← hcol v (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have hs := sum_le_sum hle'
    rw [← cubic_incidence_sum] at hs
    simp only [hrow, sum_const, smul_eq_mul] at hs
    omega
  obtain ⟨a, hinj, ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' e).mp hall
  refine ⟨hrow, hcol, ⟨a, hinj⟩, ha, ?_⟩
  have him : univ.image a = univ.biUnion e := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨i, hi, ha i⟩
    · rwa [card_image_of_injective _ hinj, card_univ]
  intro v hv
  rw [← him] at hv
  obtain ⟨i, _, hi⟩ := mem_image.mp hv
  exact ⟨i, hi⟩

/-- Reindex the sites by their matched clauses, retaining all incidence
counts on active sites and every transversality condition. -/
theorem cubic_normalize (ho : NoObstruction e) (hf : Transverse e f)
    (hc : ∀ i, (e i).card = 3) (hd : ∀ v ∈ univ.biUnion e, deg e univ v = 3)
    (a : I ↪ V) (ha : ∀ i, a i ∈ e i) (hu : ∀ v ∈ univ.biUnion e, ∃ i, a i = v) :
    ∃ d : I → Finset I, (∀ i, (d i).map a = e i) ∧ NoObstruction d ∧
      (∀ i, (d i).card = 3) ∧ (∀ i, deg d univ i = 3) ∧ (∀ i, i ∈ d i) ∧
      Transverse d (fun i j => f i (a j)) := by
  let d : I → Finset I := fun i => univ.filter fun j => a j ∈ e i
  have hm (i j : I) : j ∈ d i ↔ a j ∈ e i := by simp [d]
  have hmap (i : I) : (d i).map a = e i := by
    ext v
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (hm i j).mp hj
    · intro hv
      obtain ⟨j, rfl⟩ := hu v (mem_biUnion.mpr ⟨i, mem_univ _, hv⟩)
      exact ⟨j, (hm i j).mpr hv, rfl⟩
  have hdeg (S : Finset I) (j : I) : deg d S j = deg e S (a j) := by
    unfold deg
    congr 1
    ext i
    simp only [mem_filter, hm]
  have hrange (S : Finset I) (v : V) (hv : 0 < deg e S v) : ∃ i, a i = v := by
    obtain ⟨i, hi⟩ := card_pos.mp hv
    exact hu v (mem_biUnion.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)
  refine ⟨d, hmap, ?_, ?_, ?_, fun i => (hm i i).mpr (ha i), ?_⟩
  · intro S hS hne
    have heq : (heavy d S).map a = heavy e S := by
      ext v
      rw [mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, by rw [← hdeg]; exact (mem_filter.mp hj).2⟩
      · intro hv
        have h3 := (mem_filter.mp hv).2
        obtain ⟨j, rfl⟩ := hrange S v (lt_of_lt_of_le (by decide : 0 < 3) h3)
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rwa [hdeg]⟩, rfl⟩
    rw [← card_map (f := a), heq]
    refine ho S hS (fun v hv => ?_)
    obtain ⟨j, rfl⟩ := hrange S v (by rw [hv]; decide)
    exact hne j ((hdeg S j).trans hv)
  · intro i
    rw [← card_map (f := a), hmap, hc]
  · intro i
    rw [hdeg]
    exact hd _ (mem_biUnion.mpr ⟨i, mem_univ _, ha i⟩)
  · refine ⟨fun i j hj => hf.1 i _ ((hm i j).mp hj), ?_⟩
    intro i j hij k hk
    obtain ⟨hi, hj⟩ := mem_inter.mp hk
    exact hf.2 i j hij _ (mem_inter.mpr ⟨(hm i k).mp hi, (hm j k).mp hj⟩)

end Quantum3SAT
