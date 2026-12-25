/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelBasic
public import Quantum3SAT.PairKernelTriple
public import Quantum3SAT.FanLiftBasic
public import Quantum3SAT.FanFailureDefs
public import Quantum3SAT.TransversePolynomial

/-!
# Sharpness of the bound on pair multiplicities

A triple of parallel edges always gives a subfamily with nonzero kernel
and no SDR. Consequently, generic simultaneous product spanning for either
model is equivalent to having at most two copies of every pair.
-/

@[expose] public section
open Finset MvPolynomial
namespace Quantum3SAT

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

/-- The witness is the same subfamily of three edges for every choice of rows,
even with unused ambient qubits. -/
theorem repeated_pair_witness (he : ∀ i, (e i).card = 2) (hn : ¬ PairFamily e) :
    ∃ S : Finset I, S.card = 3 ∧
      ¬ SDR (fun i : S => e i.val) ∧ ∀ c : S → Vec V, 0 < dim (fun i : S => e i.val) c := by
  have hm : ¬ ∀ E : Finset V, (univ.filter fun i => e i = E).card ≤ 2 :=
    fun h => hn ⟨he, h⟩
  obtain ⟨E, hE⟩ := not_forall.mp hm
  obtain ⟨S, hS, ht⟩ := exists_subset_card_eq (show 3 ≤ (univ.filter fun i => e i = E).card by
    omega)
  have hh (i : S) : e i.val = E := (mem_filter.mp (hS i.property)).2
  have hcard : E.card = 2 := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    rw [← hh ⟨i, hi⟩]
    exact he _
  let d := fun _ : S => (univ : Finset E)
  have h : TriplePair d :=
    ⟨by rw [Fintype.card_coe, ht], by rw [Fintype.card_coe, hcard], fun _ => rfl⟩
  refine ⟨S, ht, ?_, ?_⟩
  · rintro ⟨a, ha, hm⟩
    let b := fun i : S => (⟨a i, (hh i) ▸ hm i⟩ : E)
    exact h.no_sdr ⟨b, fun _ _ hij => ha (congrArg Subtype.val hij), fun _ => mem_univ _⟩
  · intro c
    let b := Function.Embedding.subtype (· ∈ E)
    have hd (i : S) : e i.val = (d i).map b := by
      rw [hh i]
      ext v
      exact ⟨fun hv => mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩,
        fun hv => by obtain ⟨u, _, rfl⟩ := mem_map.mp hv; exact u.property⟩
    let q := fun i : S => c i ∘ FanLift.pad b
    have hm := h.dim_pos q
    rw [dim, Module.finrank_pos_iff_exists_ne_zero] at hm ⊢
    obtain ⟨ψ, hψ⟩ := hm
    refine ⟨⟨FanLift.insertVec b ψ,
      FanLift.insert_mem b hd (fun _ _ => rfl) ψ.property⟩, ?_⟩
    intro hz
    have hzero : FanLift.insertVec b ψ = 0 := congrArg Subtype.val hz
    apply hψ
    apply Subtype.ext
    change (ψ : Vec E) = 0
    rw [← FanLift.restrict_insert b ψ, hzero, map_zero]

variable [DecidableEq I]

/-- Exact scope of the simultaneous SDR and dimension conclusions for pairs. -/
theorem pairFamily_iff_uniformKernels (he : ∀ i, (e i).card = 2) :
    PairFamily e ↔ UniformKernels e := by
  refine ⟨PairFamily.uniformKernels, fun h => ?_⟩
  by_contra hn
  obtain ⟨S, _, hs, hp⟩ := repeated_pair_witness he hn
  obtain ⟨f, hf⟩ := exists_transverse e
  exact hs ((h.2 f hf S).2.2.mp (hp _))

/-- In the product model no genericity beyond transversality is needed. -/
theorem transverse_failure_iff_repeated_pair (he : ∀ i, (e i).card = 2)
    (hf : Transverse e f) : SubfamilyFailure e (prodRows e f) ↔ ¬ PairFamily e := by
  constructor
  · rintro ⟨S, hs⟩ hp
    exact hs (hp.uniformKernels.2 f hf S).1
  · intro hn
    obtain ⟨S, _, hs, hp⟩ := repeated_pair_witness he hn
    let a := Function.Embedding.subtype (· ∈ S)
    exact ⟨S, fun hw => hs (((hf.comp a).pos_iff_sdr hw).mp (hp _))⟩

/-- In either model a subgraph fails product spanning generically exactly
when a pair occurs at least three times. -/
theorem generic_failure_iff_repeated_pair (M : ClauseModel) (he : ∀ i, (e i).card = 2) :
    M.genericFailure e ↔ ¬ PairFamily e := by
  cases M with
  | product =>
    obtain ⟨P, hn, hp⟩ := transverse_polynomial I V
    have h : Generically (fun x => SubfamilyFailure e (ClauseModel.product.constraints e x) ↔
        ¬ PairFamily e) :=
      ⟨P, hn, fun x hx => transverse_failure_iff_repeated_pair he
        (hp (fun i v b => x (i, v, b)) hx e)⟩
    constructor
    · intro hf
      obtain ⟨_, hs, hiff⟩ := (Generically.and hf h).exists_point
      exact hiff.mp hs
    · exact fun hn => h.mono fun _ hx => hx.mpr hn
  | general =>
    constructor
    · intro hf hp
      obtain ⟨P, hn, hw⟩ := hp.uniformKernels.1
      have h : Generically (fun x => SubfamilyRanks e (ClauseModel.general.constraints e x)) :=
        ⟨P, hn, fun x hx => hw (fun i w => x (i, w)) hx⟩
      obtain ⟨_, ⟨S, hs⟩, hh⟩ := (Generically.and hf h).exists_point
      exact hs (hh S).1
    · intro hn
      obtain ⟨S, _, hs, hp⟩ := repeated_pair_witness he hn
      obtain ⟨P, hm, hw⟩ := generic_pure_iff_sdr (fun i : S => e i.val)
      let a := Function.Embedding.subtype (· ∈ S)
      let b := a.prodMap (Function.Embedding.refl (Word V))
      refine ⟨rename b P, ?_, fun x hx => ⟨S, fun h => ?_⟩⟩
      · exact fun hz => hm (rename_injective b b.injective (hz.trans (map_zero _).symm))
      · change eval (show I × Word V → ℂ from x) (rename b P) ≠ 0 at hx
        rw [eval_rename] at hx
        exact hs ((hw (fun i w => x (i.val, w)) hx).mp (h.pos_iff_pure.mp (hp _)))

end Quantum3SAT
