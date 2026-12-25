/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanFailureDefs
public import Quantum3SAT.ProductProofCubic
public import Quantum3SAT.TransversePolynomial
public import Quantum3SAT.FanObstruction

/-!
# The upper obstruction for simultaneous spanning

In the absence of a combinatorial obstruction, pull back the generic
spanning condition along the restriction of coefficients to each subfamily.
A finite intersection handles every indexed subfamily at once.
-/

@[expose] public section
open Finset MvPolynomial
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {e : I → Finset V} {m n : ℕ}

omit [Fintype I] in
private theorem generic_spanning_on (ho : NoObstruction e)
    (har : ∀ i, (e i).card ≤ 3) (S : Finset I) :
    Generically (fun x : I × Word V → ℂ =>
      Spanned (fun i : S => e i.val) (fun i : S => rows e (fun k w => x (k, w)) i.val)) := by
  let a := Function.Embedding.subtype (· ∈ S)
  obtain ⟨P, hn, hp⟩ := (ho.comp a).generic_kernel (fun i => har (a i))
  let b : S × Word V → I × Word V := fun p => (p.1.val, p.2)
  have hb : Function.Injective b := by
    intro i j hij
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg Prod.snd hij
    exact Prod.ext (Subtype.ext h₁) h₂
  refine ⟨rename b P, ?_, ?_⟩
  · exact fun h => hn (rename_injective b hb (h.trans (map_zero _).symm))
  intro x hx
  rw [eval_rename] at hx
  exact (hp (fun i w => x (i.val, w)) hx).1

/-- Outside a single polynomial exceptional set no indexed subfamily
fails product spanning. -/
theorem NoObstruction.generic_success (ho : NoObstruction e) (har : ∀ i, (e i).card ≤ 3)
    (M : ClauseModel) :
    Generically (fun x => ¬ SubfamilyFailure e (M.constraints e x)) := by
  cases M with
  | general =>
    have h := Generically.all (generic_spanning_on ho har)
    exact h.mono fun x hx ⟨S, hS⟩ => hS (hx S)
  | product =>
    obtain ⟨P, hn, hp⟩ := transverse_polynomial I V
    refine ⟨P, hn, ?_⟩
    rintro x hx ⟨S, hS⟩
    let a := Function.Embedding.subtype (· ∈ S)
    have ht := hp (fun i v b => x (i, v, b)) hx e
    exact hS (product_spanned_of_no_obstruction (ho.comp a) (fun i => har (a i)) (ht.comp a))

/-- A generic failure on triples needs a fan or an obstruction of size at least four. -/
theorem fan_or_heavy_of_failure {w : Fin m → Triple n} (M : ClauseModel)
    (h : M.genericFailure (supports w)) : Fan w ∨ HeavyFour w := by
  apply fan_or_bad_of_obstruction
  intro ho
  have hp := ho.generic_success (fun i => (w i).property.le) M
  obtain ⟨_, hf, hn⟩ := (Generically.and h hp).exists_point
  exact hn hf

end Quantum3SAT
