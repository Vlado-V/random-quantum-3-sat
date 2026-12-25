/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericFan
public import Quantum3SAT.GenericLift
public import Quantum3SAT.FanObstructionEmbedding

/-!
# Exact dimensions for every embedded fan

Pull back the five-site certificate by projecting to the selected coefficient
coordinates. Every additional free qubit doubles both dimensions, so the
codimension of the product span in the kernel is exactly `2 ^ (n - 5)`.
-/
@[expose] public section
open Finset Module MvPolynomial
open scoped Classical
namespace Quantum3SAT

theorem Generically.pullback {A B : Type} {P : (A → ℂ) → Prop}
    (h : Generically P) (a : A ↪ B) : Generically (fun x => P (x ∘ a)) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨rename a p, fun hz => hp (rename_injective a a.injective (hz.trans (map_zero _).symm)),
    fun x hx => he _ ?_⟩
  rwa [eval_rename] at hx

namespace Flower
variable {I V : Type} [Fintype V] [DecidableEq V]

private noncomputable def subcoords (M : ClauseModel) (a : Fin 3 ↪ I) (b : Site ↪ V) :
    M.Variables (Fin 3) Site ↪ M.Variables I V :=
  match M with
  | .general => a.prodMap (FanLift.pad b)
  | .product => a.prodMap (b.prodMap (.refl Bit))

private theorem embedded_slices (M : ClauseModel) (e : I → Finset V)
    (a : Fin 3 ↪ I) (b : Site ↪ V) (h : ∀ i, e (a i) = (edge i).map b)
    (x : M.Variables I V → ℂ) (ψ : Vec V) :
    ψ ∈ solution (e ∘ a) (M.constraints e x ∘ a) ↔
      ∀ y, ProductLift.cut b y ψ ∈ solution edge (M.constraints edge (x ∘ subcoords M a b)) := by
  cases M with
  | general =>
    exact ProductLift.mem_iff_rows b (c := fun i w => x (a i, w)) (d := edge)
      (e := e ∘ a) (fun i => (h i).symm) ψ
  | product =>
    exact ProductLift.mem_iff b (f := fun i v d => x (a i, v, d)) (d := edge)
      (e := e ∘ a) (fun i => (h i).symm) ψ

/-- A fan in an ambient collection of clauses, including all unused qubits.
The kernel and its product span have dimensions `20 * 2^(n-5)` and
`19 * 2^(n-5)` on the same nonempty principal open. -/
theorem embedded_dimensions (M : ClauseModel) (e : I → Finset V)
    (a : Fin 3 ↪ I) (b : Site ↪ V) (h : ∀ i, e (a i) = (edge i).map b) :
    Generically (fun x =>
      let c := M.constraints e x ∘ a
      dim (e ∘ a) c = 20 * 2 ^ (Fintype.card V - 5) ∧
        finrank ℂ (Slices.pureSpan (solution (e ∘ a) c)) = 19 * 2 ^ (Fintype.card V - 5)) := by
  refine ((generic_dimensions M).pullback (subcoords M a b)).mono ?_
  intro x hx
  obtain ⟨hk, hp⟩ := hx
  have hs := embedded_slices M e a b h x
  have hc : Fintype.card Site = 5 := by simp [Site]
  constructor
  · change finrank ℂ _ = _
    unfold dim at hk
    rw [ProductLift.rank_of_slices b hs, hc, hk, mul_comm]
  · rw [ProductLift.rank_of_slices b (ProductLift.pure_slices b hs), hc, hp, mul_comm]

/-- All embedded fans in a given finite instance share one certificate. -/
theorem simultaneous_dimensions [Fintype I] (M : ClauseModel) (e : I → Finset V) :
    Generically (fun x =>
      ∀ (a : Fin 3 ↪ I) (b : Site ↪ V), (∀ i, e (a i) = (edge i).map b) →
        let c := M.constraints e x ∘ a
        dim (e ∘ a) c = 20 * 2 ^ (Fintype.card V - 5) ∧
          finrank ℂ (Slices.pureSpan (solution (e ∘ a) c)) = 19 * 2 ^ (Fintype.card V - 5)) := by
  apply Generically.all
  intro a
  apply Generically.all
  intro b
  by_cases h : ∀ i, e (a i) = (edge i).map b
  · exact (embedded_dimensions M e a b h).mono fun _ hx _ => hx
  · exact Generically.of_forall fun _ h' => (h h').elim

end Flower

variable {n m : ℕ} {w : Fin m → Triple n} {S : Finset (Fin m)}

private theorem FanOn.exact_embedding (h : FanOn w S) (hc : S.card = 3) :
    ∃ a : Fin 3 ↪ Fin m, ∃ b : Flower.Site ↪ Fin n,
      (∀ i, supports w (a i) = (Flower.edge i).map b) ∧
        ∀ i, i ∈ S ↔ ∃ j, a j = i := by
  let r := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hc)).symm
  let u : Fin 3 ↪ Fin m := r.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hf : Fan (w ∘ u) := by
    obtain ⟨P, hp, hd, hi⟩ := h
    refine ⟨univ, mem_powersetCard.mpr ⟨Subset.rfl, by simp⟩, P, hp, fun i _ => hd _ (r i).property,
      fun i _ j _ he => u.injective (hi (r i).property (r j).property he)⟩
  obtain ⟨a, b, he⟩ := hf.exists_embedding
  refine ⟨a.trans u, b, he, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective a.injective (r.symm ⟨i, hi⟩)
    exact ⟨j, congrArg Subtype.val ((congrArg r hj).trans (r.apply_symm_apply _))⟩
  · rintro ⟨j, rfl⟩
    exact (r (a j)).property

/-- Exact kernel dimension, product-span dimension, and codimension simultaneously
for all three-clause fans in a finite support sequence. -/
theorem fan_dimensions (M : ClauseModel) (w : Fin m → Triple n) :
    Generically (fun x => ∀ S : Finset (Fin m), S.card = 3 → FanOn w S →
      let d := fun i : S => supports w i.val
      let c := fun i : S => M.constraints (supports w) x i.val
      dim d c = 20 * 2 ^ (n - 5) ∧
        finrank ℂ (Slices.pureSpan (solution d c)) = 19 * 2 ^ (n - 5) ∧
        dim d c - finrank ℂ (Slices.pureSpan (solution d c)) = 2 ^ (n - 5)) := by
  refine (Flower.simultaneous_dimensions M (supports w)).mono ?_
  intro x hx S hS hf
  obtain ⟨a, b, he, ha⟩ := hf.exact_embedding hS
  let c := M.constraints (supports w) x
  have hk : solution (fun i : S => supports w i.val) (fun i : S => c i.val) =
      solution (supports w ∘ a) (c ∘ a) := by
    ext ψ
    rw [mem_solution, mem_solution]
    constructor
    · exact fun h j => h ⟨a j, (ha _).mpr ⟨j, rfl⟩⟩
    · intro h i
      obtain ⟨j, hj⟩ := (ha i.val).mp i.property
      rw [← hj]
      exact h j
  obtain ⟨hK, hP⟩ := hx a b he
  rw [Fintype.card_fin] at hK hP
  dsimp only
  rw [dim, hk]
  exact ⟨hK, hP, by rw [show finrank ℂ (solution (supports w ∘ a) (c ∘ a)) = _ from hK, hP]; omega⟩

end Quantum3SAT
