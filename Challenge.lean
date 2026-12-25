/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The exact threshold and Gaussian window for random quantum 3-SAT

Vlado Vojdanovski

Each row of an indexed list selects a support and a local covector. A solution
is an arbitrary vector in the common kernel. It need not be a product.
The general model varies all local coefficients. The product model varies
one two-dimensional factor at each incidence.

All probabilities on finite types are uniform. Supports are uniform triples
of distinct sites, with or without replacement across rows. The auxiliary
core theorem uses independent endpoints within rows. A generic property
holds off the zero set of a nonzero polynomial. The sphere laws implement
the sampling of actual coefficient directions.
-/

@[expose] public section
open Finset Filter Topology ProbabilityTheory MeasureTheory
open scoped BigOperators
namespace Quantum3SAT

/-! ## Qubits and random supports -/

section

open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {n m : ℕ}

/-- A qubit basis label. -/
abbrev Bit := Fin 2

/-- One basis label per site. -/
abbrev Word (V : Type) := V → Bit

/-- The state space, expressed in the product basis. -/
abbrev Vec (V : Type) := Word V → ℂ

/-- A linear subspace of states. -/
abbrev Plane (V : Type) := Submodule ℂ (Vec V)

/-- Coordinates of a one-qubit vector or covector. -/
abbrev LocalVec := Bit → ℂ

/-- A tensor product of one-site vectors. -/
noncomputable def pureState (z : V → LocalVec) : Vec V := fun x => ∏ v, z v (x v)

/-- A product covector evaluated on the restriction of a word to E. -/
noncomputable def prodRow (E : Finset V) (f : V → LocalVec) : Vec V := fun x => ∏ v ∈ E, f v (x v)

/-- Extend a row by a coordinate functional on the complementary sites. -/
noncomputable def lifted (E : Finset V) (c : Vec V) (y : Word V) : Vec V := fun x => if (∀ v ∉ E, x v = y v) then c x else 0

/-- The common kernel of all rows, for every choice of exterior labels. -/
noncomputable def solution (e : I → Finset V) (c : I → Vec V) : Plane V where
  carrier := {ψ | ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0}
  zero_mem' := by intro i y; simp
  add_mem' := by
    intro ψ φ hψ hφ i y
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hψ i y, hφ i y, zero_add]
  smul_mem' := by
    intro z ψ hψ i y
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum, hψ i y, mul_zero]

/-- One product constraint on each support. -/
noncomputable def prodRows (e : I → Finset V) (f : I → V → LocalVec) : I → Vec V := fun i => prodRow (e i) (f i)

/-- Evaluate a local row by fixing exterior coordinates to the first basis label. -/
noncomputable def localize (E : Finset V) (c : Vec V) : Vec V := fun x => c (fun v => if v ∈ E then x v else 0)

/-- One general local row on each support. Unused coordinates have no effect. -/
noncomputable def rows (e : I → Finset V) (f : I → Vec V) := fun i => localize (e i) (f i)

/-- Complex dimension of the common kernel. -/
noncomputable def dim (e : I → Finset V) (c : I → Vec V) := Module.finrank ℂ (solution e c)

/-- Minimum dimension over all general local rows on the given supports. -/
noncomputable def gDim (e : I → Finset V) := sInf (Set.range fun f : I → Vec V => dim e (rows e f))

/-- Minimum dimension over product rows with independent one-site factors. -/
noncomputable def pDim (e : I → Finset V) := sInf (Set.range fun f : I → V → LocalVec => dim e (prodRows e f))

/-- A system of distinct representatives, assigning each row to a different incident site. -/
def SDR (e : I → Finset V) : Prop := ∃ a : I → V, Function.Injective a ∧ ∀ i, a i ∈ e i

/-- Number of indexed rows of S using site v. -/
def deg (e : I → Finset V) (S : Finset I) (v : V) := (S.filter fun i => v ∈ e i).card

/-- Alternating dimension sum over all subfamilies. -/
def formula (e : I → Finset V) : ℤ := ∑ S : Finset I, (-1:ℤ)^S.card * ∏ v, (2 - (deg e S v:ℤ))

/-- All solutions are linear combinations of product solutions. -/
def Spanned (e : I → Finset V) (c : I → Vec V) : Prop :=
  solution e c = Submodule.span ℂ {ψ | ψ ∈ solution e c ∧ ∃ z, pureState z = ψ}

/-- All incident factors are nonzero, and any two at one site are independent. -/
def Transverse (e : I → Finset V) (f : I → V → LocalVec) : Prop :=
  (∀ i v, v ∈ e i → f i v ≠ 0) ∧
    ∀ i j, i ≠ j → ∀ v ∈ e i ∩ e j, f i v 0 * f j v 1 - f i v 1 * f j v 0 ≠ 0

/-- An unordered three-element set of sites. -/
abbrev Triple (n : ℕ) := {s : Finset (Fin n) // s.card = 3}

/-- The support list with the size witnesses removed. -/
abbrev supports (w : Fin m → Triple n) := fun i => (w i).1

/-- Uniform probability on a finite type, extended by zero on the empty type. -/
noncomputable def pr {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (∑ w, if P w then (1:ℝ) else 0) / Fintype.card Ω

/-- The length of the simultaneous spanning interval. -/
def horizon (n : ℕ) : ℕ := 5*n/4

/-- Three ordered endpoints per row. Repetitions are allowed in this auxiliary model. -/
abbrev Toss (n m : ℕ) := Fin m → Fin 3 → Fin n

end

section

variable {n m : ℕ}

/-- Sampling with or without replacement. -/
inductive Sampling
  | iid
  | distinct

/-- Probability of a property of an ordered list of supports. -/
noncomputable def sampleProb (s : Sampling) (P : (Fin m → Triple n) → Prop) : ℝ :=
  match s with
  | .iid => pr P
  | .distinct => pr (fun w : Fin m ↪ Triple n => P w)

/-- Choose supports according to `s` and an independent uniform binary
right-hand side. All tests on this pair see the same list of triples. -/
noncomputable def coupledProb (s : Sampling)
    (P : (Fin m → Triple n) → (Fin m → ZMod 2) → Prop) : ℝ :=
  match s with
  | .iid => pr (fun z : (Fin m → Triple n) × (Fin m → ZMod 2) => P z.1 z.2)
  | .distinct => pr (fun z : (Fin m ↪ Triple n) × (Fin m → ZMod 2) => P z.1 z.2)

/-- A single support of size `k` on `n` sites. -/
abbrev SizedEdge (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Sampling uniformly on this type draws the supports independently,
with their sizes fixed by the list `d`. -/
abbrev Mixture (n : ℕ) {m : ℕ} (d : Fin m → ℕ) := ∀ i, SizedEdge n (d i)

/-- The indexed supports of a sample with prescribed sizes. -/
abbrev mixSupports {n m : ℕ} {d : Fin m → ℕ} (w : Mixture n d) :=
  fun i => (w i).val

variable {d : Fin m → ℕ}

/-- Independent uniform supports or the uniform distribution on lists
with no repeats. Distinct sizes can never yield equal supports. -/
noncomputable def mixtureProb (s : Sampling) (P : Mixture n d → Prop) : ℝ :=
  match s with
  | .iid => pr P
  | .distinct => pr (fun w : {w : Mixture n d // Function.Injective (mixSupports w)} => P w.val)

/-- Three tests on a common indexed support family. -/
inductive Test
  | general
  | product
  | matching

/-- Satisfiability for either family of rows, or existence of a matching. -/
def Test.holds {I V : Type} [Fintype V] [DecidableEq V] (d : Test)
    (e : I → Finset V) : Prop :=
  match d with
  | .general => 0 < gDim e
  | .product => 0 < pDim e
  | .matching => SDR e

/-- Probability that the selected test succeeds on the first `m` clauses. -/
noncomputable def rate (s : Sampling) (d : Test) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n => d.holds (supports w))

/-- First failing prefix. If all prefixes pass, return one beyond the end. -/
noncomputable def firstFailure (d : Test) (w : Fin m → Triple n) : ℕ :=
  sInf {j : ℕ | ¬ ∃ h : j ≤ m, d.holds (supports (fun i => w (Fin.castLE h i)))}

/-- The full first-failure law, computed on a list long enough to force failure. -/
noncomputable def stoppingProb (s : Sampling) (d : Test) (n : ℕ) (P : ℕ → Prop) : ℝ :=
  sampleProb s (fun w : Fin (6*n) → Triple n => P (firstFailure d w))

end

section

variable {I J V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Product spanning, the exact rank formula and the matching criterion,
simultaneously on all subfamilies of the specified rows. -/
def SubfamilyRanks (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∀ S : Finset I, let d := fun i : S => e i.1
                  let b := fun i : S => c i.1
                  Spanned d b ∧ (dim d b : ℤ) = formula d ∧ (0 < dim d b ↔ SDR d)

/-- Uniform conclusion for generic full rows and all transverse product rows. -/
def UniformKernels (e : I → Finset V) : Prop :=
  (∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        SubfamilyRanks e (rows e c)) ∧
    (∀ f : I → V → LocalVec, Transverse e f → SubfamilyRanks e (prodRows e f))

/-- All ranks, spanning, and the common first failure in the first `⌊5n/4⌋` clauses. -/
def JointEvent (w : Fin (horizon n) → Triple n) : Prop :=
  UniformKernels (supports w) ∧ firstFailure .matching w ≤ n + 1 ∧
    ∀ d : Test, firstFailure d w = firstFailure .matching w

end

/-! ## The transition parameters -/

/-- At the transition, the mean under the Poisson law conditioned on at least two is three. -/
def Critical (ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ * (Real.exp ξ - 1) / (Real.exp ξ - 1 - ξ) = 3

/-- The survival probability in the peeling equations. -/
noncomputable def rho (ξ : ℝ) := 1 - Real.exp (-ξ)

/-- The critical clause density. -/
noncomputable def alpha (ξ : ℝ) := ξ / (3 * rho ξ ^ 2)

/-- The asymptotic variance of the centered core surplus divided by the number of sites. -/
noncomputable def variance (ξ : ℝ) :=
  (rho ξ)^2 * (1-rho ξ) * (rho ξ ^ 2 + rho ξ - 1) / (3 - 2 * rho ξ)

/-- The standard deviation in the normalized clause index. -/
noncomputable def sigma (ξ : ℝ) :=
  1 / (rho ξ)^2 * Real.sqrt ((1-rho ξ)*(rho ξ ^ 2 + rho ξ - 1)/(3-2*rho ξ))

/-- Standard normal distribution function. -/
noncomputable def normalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Center a clause count at load `α` and divide by the square root of the number of sites. -/
noncomputable def centeredCount (α : ℝ) (n m : ℕ) : ℝ :=
  ((m : ℝ) - α * n) / Real.sqrt n

/-- Limiting survival probabilities along sequences in the critical window. -/
def GaussianWindow (P : ℕ → ℕ → ℝ) (α σ : ℝ) : Prop :=
  ∀ (m : ℕ → ℕ) (x : ℝ), Tendsto (fun n => centeredCount α n (m n)) atTop (𝓝 x) →
    Tendsto (fun n => P n (m n)) atTop (𝓝 (normalCDF (-x / σ)))

/-! ## Product factors chosen using the supports -/

section

variable {n m : ℕ}

/-- A deterministic choice of product factors after seeing the supports. -/
abbrev ProductChoice := ∀ n m : ℕ, (Fin m → Triple n) → Fin m → Fin n → LocalVec

/-- Every possible output is transverse at the sites where its rows meet. -/
def TransverseChoice (f : ProductChoice) : Prop :=
  ∀ n m w, Transverse (supports w) (f n m w)

/-- Probability of a nonzero kernel for the rows actually chosen. -/
noncomputable def adaptiveRate (s : Sampling) (f : ProductChoice) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n =>
    0 < dim (supports w) (prodRows (supports w) (f n m w)))

/-- First prefix on which the chosen rows have zero joint kernel.
The value is one beyond the list if all its prefixes have a nonzero kernel. -/
noncomputable def rowFailure (w : Fin m → Triple n) (r : Fin m → Vec (Fin n)) : ℕ :=
  sInf {j : ℕ | ¬ ∃ h : j ≤ m, 0 < dim (supports (fun i => w (Fin.castLE h i)))
    (fun i => r (Fin.castLE h i))}

/-- First failure of the actual product rows. -/
noncomputable def productFailure (w : Fin m → Triple n) (f : Fin m → Fin n → LocalVec) : ℕ :=
  rowFailure w (prodRows (supports w) f)

/-- The first-failure law with the same observation length as the generic tests. -/
noncomputable def adaptiveStoppingProb (s : Sampling) (f : ProductChoice) (n : ℕ)
    (P : ℕ → Prop) : ℝ :=
  sampleProb s (fun w : Fin (6*n) → Triple n => P (productFailure w (f n (6*n) w)))

end

/-! ## Unit covectors and product spanning -/

section

variable {V I : Type}

/-- The local coefficients of general rows on their actual supports. -/
abbrev LocalArray (e : I → Finset V) := ∀ i, Word ↥(e i) → ℂ

/-- The one-site factors at actual incidences. -/
abbrev FactorArray (e : I → Finset V) := ∀ i, ↥(e i) → LocalVec

/-- General rows read in the active local coordinates. -/
def activeRows (e : I → Finset V) (c : LocalArray e) : I → Vec V :=
  fun i w => c i (fun v => w v.val)

/-- Product rows read in the active local coordinates. -/
noncomputable def activeProdRows (e : I → Finset V) (f : FactorArray e) : I → Vec V :=
  fun i w => ∏ v : ↥(e i), f i v (w v.val)

/-- Normalize a point drawn uniformly from the Euclidean unit ball. -/
noncomputable def direction (J : Type) [Fintype J] : Measure (J → ℂ) :=
  let B := {x : J → ℂ | (∑ j, ‖x j‖ ^ 2) ≤ (1 : ℝ)}
  let μ := (volume B)⁻¹ • volume.restrict B
  μ.map (fun x => (Real.sqrt (∑ j, ‖x j‖ ^ 2) : ℂ)⁻¹ • x)

/-- One independent uniform direction per clause in its active coordinates. -/
noncomputable def clauseLaw {V I : Type} [DecidableEq V] [Fintype I] (e : I → Finset V) :
    Measure (LocalArray e) :=
  Measure.pi (fun i => direction (Word ↥(e i)))

/-- One independent qubit direction per incidence. -/
noncomputable def incidenceLaw {V I : Type} [Fintype I] (e : I → Finset V) :
    Measure (FactorArray e) :=
  Measure.pi (fun i => Measure.pi (fun _ : ↥(e i) => direction Bit))

end

section

open MvPolynomial

/-- A property holds on a nonempty principal open in complex affine space. -/
def Generically {A : Type} (P : (A → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial A ℂ, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → P x

variable {I J V : Type} [Fintype V] [DecidableEq V]

/-- At least one indexed subfamily has a kernel larger than the span of
the products it contains. -/
def SubfamilyFailure (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ S : Finset I, ¬ Spanned (fun i : S => e i.val) (fun i : S => c i.val)

/-- General rank-one constraints and products of one-qubit tests. -/
inductive ClauseModel
  | general
  | product

namespace ClauseModel

/-- The independent coefficient coordinates for the given model. -/
def Variables (M : ClauseModel) (I V : Type) : Type :=
  match M with
  | .general => I × Word V
  | .product => I × V × Bit

/-- Realize an array of coefficients on the specified supports. -/
noncomputable def constraints (M : ClauseModel) (e : I → Finset V)
    (x : M.Variables I V → ℂ) : I → Vec V :=
  match M with
  | .general => rows e (fun i w => x (i, w))
  | .product => prodRows e (fun i v b => x (i, v, b))

/-- The support family generically exhibits failure on some subfamily. -/
def genericFailure (M : ClauseModel) (e : I → Finset V) : Prop :=
  Generically (fun x => SubfamilyFailure e (M.constraints e x))

end ClauseModel

/-- Probability that an indexed support list generically has a nonspanning subfamily. -/
noncomputable def failureProb (s : Sampling) (M : ClauseModel) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n => M.genericFailure (supports w))

end

/-! ## The core, binary systems and shorter supports -/

section

open scoped Classical

/-- The support of a row forgets multiplicity, as required for matching. -/
def allocEnds {I V : Type} [DecidableEq V] (w : I → Fin 3 → V) (i : I) : Finset V :=
  univ.image (w i)

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Slots in the selected rows that are assigned to a given site. -/
def tossSlots (w : I → Fin 3 → V) (S : Finset I) (v : V) : Finset (I × Fin 3) :=
  (S ×ˢ univ).filter fun p => w p.1 p.2 = v

/-- Degree counting multiplicities of the three slots. -/
def tossLoad (w : I → Fin 3 → V) (S : Finset I) (v : V) : ℕ := (tossSlots w S v).card

/-- No site has degree one in the chosen set of rows. -/
def IsStable (w : I → Fin 3 → V) (S : Finset I) : Prop := ∀ v, tossLoad w S v ≠ 1

/-- The union of all stable subfamilies, called the two-core. -/
noncomputable def coreRows (w : I → Fin 3 → V) : Finset I :=
  univ.filter fun i => ∃ S, i ∈ S ∧ IsStable w S

/-- Sites used by the core. -/
noncomputable def coreBins (w : I → Fin 3 → V) : Finset V :=
  (coreRows w).biUnion (allocEnds w)

/-- Number of rows in the core. -/
noncomputable def coreM (w : I → Fin 3 → V) : ℕ := (coreRows w).card

/-- Number of sites used by the core. -/
noncomputable def coreN (w : I → Fin 3 → V) : ℕ := (coreBins w).card

end

section

variable {n m : ℕ}

/-- Rows are the characteristic vectors of the triples over the field with two elements. -/
def binaryIncidence (w : Fin m → Triple n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i v => if v ∈ supports w i then 1 else 0

/-- All rows of the binary incidence matrix are independent. -/
def FullBinaryRank (w : Fin m → Triple n) : Prop :=
  (binaryIncidence w).rank = m

/-- The binary system with the specified right-hand side has a solution. -/
def XorConsistent (w : Fin m → Triple n) (b : Fin m → ZMod 2) : Prop :=
  ∃ x, (binaryIncidence w).mulVec x = b

/-- Simultaneous agreement of generic quantum satisfiability in both row
models, existence of an SDR, full binary row rank and XORSAT. -/
def XorAgreement (w : Fin m → Triple n) (b : Fin m → ZMod 2) : Prop :=
  (0 < gDim (supports w) ↔ SDR (supports w)) ∧
  (0 < pDim (supports w) ↔ SDR (supports w)) ∧
  (FullBinaryRank w ↔ SDR (supports w)) ∧ (XorConsistent w b ↔ SDR (supports w))

end

section

noncomputable section

/-- Success probability for a uniform pair at every position. -/
def pairRate (s : Sampling) (d : Test) (n m : ℕ) :=
  mixtureProb (n := n) (d := fun _ : Fin m => 2) s
    (fun w => d.holds (mixSupports w))

end

end

section

open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

/-- Each edge joins two distinct sites, and each unordered pair occurs at most twice. -/
def PairFamily (e : I → Finset V) : Prop :=
  (∀ i, (e i).card = 2) ∧ ∀ E : Finset V, (univ.filter fun i => e i = E).card ≤ 2

/-- A closed vertex set contains every edge it meets. -/
def PairClosed (e : I → Finset V) (T : Finset V) : Prop :=
  ∀ i v, v ∈ T → v ∈ e i → e i ⊆ T

/-- The connected component of a site, expressed through cuts. -/
noncomputable def pairComponent (e : I → Finset V) (x : V) : Finset V :=
  univ.filter fun y => ∀ S : Finset V, PairClosed e S → x ∈ S → y ∈ S

/-- Each component occurs once, as a vertex set. -/
noncomputable def pairComponents (e : I → Finset V) : Finset (Finset V) :=
  univ.image (pairComponent e)

/-- All indexed edges lying in a set of sites. -/
def pairEdges (e : I → Finset V) (T : Finset V) : Finset I :=
  univ.filter fun i => e i ⊆ T

/-- Dimension of a connected component with `m` edges and `t` sites. -/
def pairFactor (m t : ℕ) : ℕ :=
  if m + 1 = t then t + 1 else if m = t then 2 else 0

/-- Multiply the dimensions over the distinct connected components. -/
noncomputable def pairRank (e : I → Finset V) : ℕ :=
  ∏ T ∈ pairComponents e, pairFactor (pairEdges e T).card T.card

end

/-! ## Arbitrary local dimensions -/

namespace LocalDim
open scoped Classical
noncomputable section

section

variable {V I : Type} {q : V → ℕ}

/-- One basis label per site. -/
abbrev Word (q : V → ℕ) := ∀ v : V, Fin (q v)

/-- The state space, expressed in the product basis. -/
abbrev Vec (q : V → ℕ) := Word q → ℂ

/-- A vector at each site, in its own dimension. -/
abbrev Factors (q : V → ℕ) := ∀ v : V, Fin (q v) → ℂ

/-- A linear subspace of states. -/
abbrev Plane (q : V → ℕ) := Submodule ℂ (Vec q)

/-- Every local dimension is at least two. -/
def Good (q : V → ℕ) : Prop := ∀ v, 2 ≤ q v

variable [Fintype V] [DecidableEq V]

/-- A tensor product of one-site vectors. -/
def pureState (z : Factors q) : Vec q := fun x => ∏ v, z v (x v)

/-- One product constraint on each support. -/
def prodRows (e : I → Finset V) (f : I → Factors q) : I → Vec q :=
  fun i x => ∏ v ∈ e i, f i v (x v)

/-- Extend a row by a coordinate functional on the complementary sites. -/
def lifted (E : Finset V) (c : Vec q) (y : Word q) : Vec q :=
  fun x => if ∀ v ∉ E, x v = y v then c x else 0

/-- The common kernel of all rows, for every choice of exterior labels. -/
def solution (e : I → Finset V) (c : I → Vec q) : Plane q where
  carrier := {ψ | ∀ i y, ∑ x, lifted (e i) (c i) y x * ψ x = 0}
  zero_mem' := by intro i y; simp
  add_mem' := by
    intro ψ φ hψ hφ i y
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hψ i y, hφ i y, add_zero]
  smul_mem' := by
    intro z ψ hψ i y
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum, hψ i y, mul_zero]

/-- All solutions are linear combinations of product solutions. -/
def Spanned (e : I → Finset V) (c : I → Vec q) : Prop :=
  solution e c = Submodule.span ℂ {ψ | ψ ∈ solution e c ∧ ∃ z, pureState z = ψ}

/-- Complex dimension of the common kernel. -/
def dim (e : I → Finset V) (c : I → Vec q) : ℕ := Module.finrank ℂ (solution e c)

/-- One general local row on each support. Unused coordinates have no effect. -/
def rows (q : V → ℕ) (e : I → Finset V) (c : I → Vec q) : I → Vec q :=
  fun i x => c i (fun v => if v ∈ e i then x v else ⟨0, Nat.zero_lt_of_lt (x v).isLt⟩)

/-- Minimum dimension over all general local rows on the given supports. -/
def gDim (q : V → ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun c : I → Vec q => dim e (rows q e c))

/-- Minimum dimension over product rows with independent one-site factors. -/
def pDim (q : V → ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun f : I → Factors q => dim e (prodRows e f))

variable [Fintype I] [DecidableEq I]

/-- An incident choice for each row, with at most q v − 1 choices at site v. -/
def Assignment (q : V → ℕ) (e : I → Finset V) (a : I → V) : Prop :=
  (∀ i, a i ∈ e i) ∧ ∀ v, (univ.filter fun i => a i = v).card < q v

/-- Existence of a capacitated assignment. -/
def CapSDR (q : V → ℕ) (e : I → Finset V) : Prop := ∃ a, Assignment q e a

/-- A subfamily in which each degree is zero, one or larger than the local dimension. -/
def admissible (q : V → ℕ) (e : I → Finset V) (F : Finset I) : Prop :=
  ∀ v, deg e F v ≤ 1 ∨ q v < deg e F v

/-- Total capacity at sites whose degrees exceed their local dimensions. -/
def heavySum (q : V → ℕ) (e : I → Finset V) (F : Finset I) : ℕ :=
  ∑ v, if q v < deg e F v then q v - 1 else 0

/-- On each admissible subfamily with at least two rows the heavy capacity is at most its size minus two. -/
def Strong (q : V → ℕ) (e : I → Finset V) : Prop :=
  ∀ F : Finset I, 2 ≤ F.card → admissible q e F → heavySum q e F + 2 ≤ F.card

/-- The polynomial binomial coefficient of d − j over d − 1, also for j > d. -/
def siteWeight (d j : ℕ) : ℚ :=
  (∏ i ∈ range (d-1), ((d:ℚ) - j - i)) / (d-1).factorial

/-- Alternating dimension sum over all subfamilies. -/
def formula (q : V → ℕ) (e : I → Finset V) : ℚ :=
  ∑ F : Finset I, (-1:ℚ)^F.card * ∏ v, siteWeight (q v) (deg e F v)

end

section

variable {V I : Type}

/-- The local coefficients of general rows on their actual supports. -/
abbrev LocalArray (q : V → ℕ) (e : I → Finset V) :=
  ∀ i, Word (fun v : ↥(e i) => q v.val) → ℂ

/-- The one-site factors at actual incidences. -/
abbrev FactorArray (q : V → ℕ) (e : I → Finset V) :=
  ∀ i, ∀ v : ↥(e i), Fin (q v.val) → ℂ

/-- A clause and a word on that clause. -/
abbrev LocalIndex (q : V → ℕ) (e : I → Finset V) := Σ i, Word (fun v : ↥(e i) => q v.val)

/-- A clause, one of its sites and a local label. -/
abbrev FactorIndex (q : V → ℕ) (e : I → Finset V) := Σ i, Σ v : ↥(e i), Fin (q v.val)

/-- General rows read in the active local coordinates. -/
def activeRows (q : V → ℕ) (e : I → Finset V) (c : LocalArray q e) : I → Vec q :=
  fun i w => c i (fun v => w v.val)

/-- Product rows read in the active local coordinates. -/
noncomputable def activeProdRows (q : V → ℕ) (e : I → Finset V) (f : FactorArray q e) :
    I → Vec q :=
  fun i w => ∏ v : ↥(e i), f i v (w v.val)

end

section

variable {I V : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {c : I → Vec q} {f : I → Factors q}

/-- The kernel contains a nonzero pure state. -/
def HasPureSolution (e : I → Finset V) (c : I → Vec q) : Prop :=
  ∃ z, pureState z ≠ 0 ∧ pureState z ∈ solution e c

end

section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V} {b : I → Vec q} {n : ℕ}

/-- The conclusions of the obstruction and dimension theorems for one instance.
The minimum `n` is taken over the chosen clause model. -/
structure KernelFacts (e : I → Finset V) (b : I → Vec q) (n : ℕ) : Prop where
  minimal : dim e b = n
  pure : HasPureSolution e b ↔ CapSDR q e
  positive : Spanned e b → (0 < dim e b ↔ CapSDR q e)
  obstruction : ¬ Spanned e b →
    ∃ F : Finset I, 2 ≤ F.card ∧ admissible q e F ∧ heavySum q e F + 1 = F.card
  exact_dim : Strong q e → (dim e b : ℚ) = formula q e

end

end
end LocalDim

end Quantum3SAT

open Quantum3SAT Finset Filter Topology ProbabilityTheory MeasureTheory
namespace Quantum3SAT.Results

/-- There is a unique positive parameter. The intervals certify twelve decimal places
for both the critical density and the standard deviation. -/
theorem critical_parameters :
    (∃! ξ : ℝ, Critical ξ) ∧ ∀ ξ : ℝ, Critical ξ →
      (0.917935276658 < alpha ξ ∧ alpha ξ < 0.917935276659) ∧
      (0.321005677161 < sigma ξ ∧ sigma ξ < 0.321005677162) :=
  by sorry

/-- At any fixed density below the threshold the success probability tends to one.
At the threshold it tends to one half, and above it to zero. This covers both
clause models and the matching problem under either sampling law. -/
theorem threshold {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    (∀ a : ℝ, 0 ≤ a → a < alpha ξ →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => rate s d n ⌊alpha ξ * n⌋₊) atTop (𝓝 (1/2)) ∧
    (∀ a : ℝ, alpha ξ < a →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 0)) :=
  by sorry

/-- Window for any sequence of clause counts whose centered, rescaled limit is x. -/
theorem gaussian_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test)
    (m : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => rate s d n (m n)) atTop (𝓝 (normalCDF (-x / sigma ξ))) :=
  by sorry

/-- The error in the Gaussian approximation tends to zero uniformly in the clause count. -/
theorem uniform_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |rate s d n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε :=
  by sorry

/-- The first failing prefix has exact survival probability at every cutoff and
a centered Gaussian limit with uniform convergence of distribution functions. -/
theorem first_failure {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    (∀ n : ℕ, 100 ≤ n → ∀ m : ℕ,
      stoppingProb s d n (fun t => m < t) = rate s d n m) ∧
    TendstoUniformly
      (fun n x => stoppingProb s d n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop :=
  by sorry

/-- A finite error bound uniform in the number of clauses and in arbitrary
events of the first failure time. -/
theorem matching_comparison (s : Sampling) (d : Test) {n : ℕ} (hn : 1000 ≤ n) :
    (∀ m : ℕ, |rate s d n m - rate s .matching n m| ≤ 7548 / n) ∧
    ∀ P : ℕ → Prop,
      |stoppingProb s d n P - stoppingProb s .matching n P| ≤ 7548 / n :=
  by sorry

/-- Through ⌊5n/4⌋ clauses one event gives spanning, the dimension formula and
the matching criterion for all indexed subfamilies, and agreement of first failure
times. The same assertions about the kernels hold almost surely under each sphere law. -/
theorem simultaneous_spanning (s : Sampling) {n : ℕ} (hn : 1000 ≤ n) :
    1 - 7548 / (n:ℝ) ≤ sampleProb s (fun w : Fin (horizon n) → Triple n =>
      JointEvent w ∧
      (∀ᵐ a ∂clauseLaw (supports w),
        SubfamilyRanks (supports w) (activeRows (supports w) a)) ∧
      (∀ᵐ f ∂incidenceLaw (supports w),
        SubfamilyRanks (supports w) (activeProdRows (supports w) f))) :=
  by sorry

/-- Once a subfamily of more than n rows has the simultaneous property, the
spanning and satisfiability statements extend to every prefix of every continuation. -/
theorem all_prefixes {n m b : ℕ} {w : Fin m → Triple n} {c : Fin m → Vec (Fin n)}
    (h : SubfamilyRanks (supports w) c) (hm : n < m) (hb : m ≤ b)
    (v : Fin b → Triple n) (r : Fin b → Vec (Fin n))
    (hv : (fun i => v (Fin.castLE hb i)) = w) (hr : (fun i => r (Fin.castLE hb i)) = c)
    (j : ℕ) (hj : j ≤ b) :
    let e := supports (fun i => v (Fin.castLE hj i))
    let a := fun i => r (Fin.castLE hj i)
    Spanned e a ∧ (0 < dim e a ↔ SDR e) ∧
      (0 < dim e a ↔ j < firstFailure .matching v) :=
  by sorry

/-- For every finite support list, independent random directions give exactly the
generic dimensions with probability one, in the respective active coordinate spaces. -/
theorem random_directions {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (e : I → Finset V) :
    (∀ᵐ a ∂clauseLaw e, dim e (activeRows e a) = gDim e) ∧
    (∀ᵐ f ∂incidenceLaw e, dim e (activeProdRows e f) = pDim e) :=
  by sorry

/-- The probability of any subfamily failing product spanning has leading term
18ρ³/n. The displayed error bound is uniform up to density 5/4. -/
theorem leading_exception (s : Sampling) (M : ClauseModel) {n : ℕ} (hn : 1000 ≤ n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25) :
    |failureProb s M n ⌊ρ * n⌋₊ - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  by sorry

/-- The same bound holds for every transverse product choice, including choices
that depend on the realized support list. -/
theorem transverse_exception (s : Sampling) {n : ℕ} (hn : 1000 ≤ n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25)
    (f : (Fin ⌊ρ * n⌋₊ → Triple n) → Fin ⌊ρ * n⌋₊ → Fin n → LocalVec)
    (hf : ∀ w, Transverse (supports w) (f w)) :
    |sampleProb s (fun w => SubfamilyFailure (supports w) (prodRows (supports w) (f w)))
        - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  by sorry

/-- In the independent-endpoint model the two core densities have the same
limit, and the centered surplus has a Gaussian law with explicit mean and variance. -/
theorem core_surplus {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    (∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |(coreM w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε ∧
      |(coreN w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε)) atTop (𝓝 1)) ∧
    TendstoUniformly (fun n y => pr (fun w : Toss n (m n) =>
      ((coreM w:ℝ) - coreN w) / Real.sqrt n ≤ y))
      (cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal)) atTop :=
  by sorry

/-- On the same triples, both quantum events, matching, full binary row rank and
consistency with an independent right-hand side agree with high probability.
The error is uniform over feasible deterministic list lengths. -/
theorem binary_coupling (s : Sampling) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (s = .distinct → m ≤ Fintype.card (Triple n)) →
      1 - ε < coupledProb s (XorAgreement (n := n) (m := m)) :=
  by sorry

/-- The rank and consistency events have the same Gaussian transition curve. -/
theorem binary_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    GaussianWindow (fun n m => sampleProb s (FullBinaryRank (n := n) (m := m)))
        (alpha ξ) (sigma ξ) ∧
    GaussianWindow (fun n m => coupledProb s (XorConsistent (n := n) (m := m)))
        (alpha ξ) (sigma ξ) :=
  by sorry

/-- For arbitrary supports and local dimensions, one nonempty principal open in
each coefficient space gives all conclusions for every indexed subfamily.
This includes the obstruction to product spanning and the alternating formula. -/
theorem arbitrary_dimensions {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {q : V → ℕ} (hq : LocalDim.Good q) (e : I → Finset V) :
    (∃ P : MvPolynomial (LocalDim.LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalDim.LocalArray q e, MvPolynomial.eval (fun j => c j.1 j.2) P ≠ 0 →
        ∀ S : Finset I, let d := fun i : S => e i.val
          LocalDim.KernelFacts d (fun i => LocalDim.activeRows q e c i.val) (LocalDim.gDim q d)) ∧
    (∃ P : MvPolynomial (LocalDim.FactorIndex q e) ℂ, P ≠ 0 ∧
      ∀ f : LocalDim.FactorArray q e, MvPolynomial.eval (fun j => f j.1 j.2.1 j.2.2) P ≠ 0 →
        ∀ S : Finset I, let d := fun i : S => e i.val
          LocalDim.KernelFacts d (fun i => LocalDim.activeProdRows q e f i.val) (LocalDim.pDim q d)) :=
  by sorry

/-- Under the stronger bound on admissible subfamilies, both generic dimensions
are equal to the alternating binomial sum. Positivity is equivalent to a capacitated assignment. -/
theorem dimension_formula {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {q : V → ℕ} {e : I → Finset V} (hq : LocalDim.Good q) (hs : LocalDim.Strong q e) :
    LocalDim.gDim q e = LocalDim.pDim q e ∧
    (LocalDim.gDim q e : ℚ) = LocalDim.formula q e ∧
    (0 < LocalDim.gDim q e ↔ LocalDim.CapSDR q e) ∧
    (0 < LocalDim.pDim q e ↔ LocalDim.CapSDR q e) :=
  by sorry

/-- The simultaneous event also holds for any prescribed sequence of pairs and triples. -/
theorem mixed_supports {n m : ℕ} {d : Fin m → ℕ} (s : Sampling) (hn : 1000 ≤ n)
    (hm : m ≤ horizon n) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) :
    1 - 750000 / (n:ℝ) ≤ mixtureProb s (fun w : Mixture n d => UniformKernels (mixSupports w)) :=
  by sorry

/-- For a loopless multigraph with no edge used more than twice, the two
minimum dimensions are the product of the component factors. Triple repetition
is exactly the obstruction to simultaneous generic product spanning. -/
theorem pair_dimensions {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I]
    {e : I → Finset V} (he : ∀ i, (e i).card = 2) :
    (PairFamily e → UniformKernels e ∧ gDim e = pairRank e ∧ pDim e = pairRank e ∧
      (0 < pairRank e ↔ SDR e)) ∧
    ∀ M : ClauseModel, M.genericFailure e ↔ ¬ PairFamily e :=
  by sorry

/-- For pairs, both density thresholds equal one half. The behavior at exactly
one half is left unspecified. -/
theorem pair_threshold (s : Sampling) (d : Test) :
    sSup {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1)} = 1/2 ∧
    sInf {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0)} = 1/2 :=
  by sorry

/-- The two Gaussian laws hold uniformly over transverse product factors chosen
after the entire list of supports is revealed. For the second law, all prefixes
use the same choice of factors. -/
theorem adaptive_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ m : ℕ,
      |adaptiveRate s f n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ x : ℝ,
      dist (cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x)
        (adaptiveStoppingProb s f n (fun t => centeredCount (alpha ξ) n t ≤ x)) < ε) :=
  by sorry

end Quantum3SAT.Results
