/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Main
public import Quantum3SAT.Adaptive
public import Quantum3SAT.Directions
public import Quantum3SAT.FanFailure
public import Quantum3SAT.GenericFanAmbient
public import Quantum3SAT.DimFormulaResults
public import Quantum3SAT.HigherGenericFamilies
public import Quantum3SAT.XorCouple
public import Quantum3SAT.XorLinearCore
public import Quantum3SAT.PairKernel
public import Quantum3SAT.PairTransition

/-!
# The exact threshold and Gaussian window for random quantum 3-SAT

The statements below collect the probabilistic laws and finite-dimensional
results in the accompanying paper. Each proof imports only the development
of this project and its Mathlib dependency.
-/
@[expose] public section

open Quantum3SAT Finset Filter Topology ProbabilityTheory MeasureTheory
namespace Quantum3SAT.Results

/-- There is a unique positive parameter. The intervals certify twelve decimal places
for both the critical density and the standard deviation. -/
theorem critical_parameters :
    (∃! ξ : ℝ, Critical ξ) ∧ ∀ ξ : ℝ, Critical ξ →
      (0.917935276658 < alpha ξ ∧ alpha ξ < 0.917935276659) ∧
      (0.321005677161 < sigma ξ ∧ sigma ξ < 0.321005677162) :=
  ⟨existsUnique_critical, fun _ hc => ⟨hc.alpha_decimal, hc.sigma_decimal⟩⟩

/-- At any fixed density below the threshold the success probability tends to one.
At the threshold it tends to one half, and above it to zero. This covers both
clause models and the matching problem under either sampling law. -/
theorem threshold {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    (∀ a : ℝ, 0 ≤ a → a < alpha ξ →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ => rate s d n ⌊alpha ξ * n⌋₊) atTop (𝓝 (1/2)) ∧
    (∀ a : ℝ, alpha ξ < a →
      Tendsto (fun n : ℕ => rate s d n ⌊a * n⌋₊) atTop (𝓝 0)) :=
  hc.threshold s d

/-- Window for any sequence of clause counts whose centered, rescaled limit is x. -/
theorem gaussian_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test)
    (m : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => rate s d n (m n)) atTop (𝓝 (normalCDF (-x / sigma ξ))) :=
  hc.window s d m x hx

/-- The error in the Gaussian approximation tends to zero uniformly in the clause count. -/
theorem uniform_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |rate s d n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε :=
  hc.all_counts s d

/-- The first failing prefix has exact survival probability at every cutoff and
a centered Gaussian limit with uniform convergence of distribution functions. -/
theorem first_failure {ξ : ℝ} (hc : Critical ξ) (s : Sampling) (d : Test) :
    (∀ n : ℕ, 100 ≤ n → ∀ m : ℕ,
      stoppingProb s d n (fun t => m < t) = rate s d n m) ∧
    TendstoUniformly
      (fun n x => stoppingProb s d n (fun t => centeredCount (alpha ξ) n t ≤ x))
      (fun x => cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x) atTop :=
  ⟨fun _ hn m => stoppingProb_survival s d hn m, hc.first_failure s d⟩

/-- A finite error bound uniform in the number of clauses and in arbitrary
events of the first failure time. -/
theorem matching_comparison (s : Sampling) (d : Test) {n : ℕ} (hn : 1000 ≤ n) :
    (∀ m : ℕ, |rate s d n m - rate s .matching n m| ≤ 7548 / n) ∧
    ∀ P : ℕ → Prop,
      |stoppingProb s d n P - stoppingProb s .matching n P| ≤ 7548 / n :=
  ⟨quantum_matching_comparison s d hn, fun P =>
    firstFailure_diff_le sparseCriterion s d hn (6*n) P⟩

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
  random_quantum_prefix_haar s hn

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
  h.all_prefixes hm hb v r hv hr j hj

/-- For every finite support list, independent random directions give exactly the
generic dimensions with probability one, in the respective active coordinate spaces. -/
theorem random_directions {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (e : I → Finset V) :
    (∀ᵐ a ∂clauseLaw e, dim e (activeRows e a) = gDim e) ∧
    (∀ᵐ f ∂incidenceLaw e, dim e (activeProdRows e f) = pDim e) :=
  ⟨ae_gDim_haar e, ae_pDim_haar e⟩

/-- The probability of any subfamily failing product spanning has leading term
18ρ³/n. The displayed error bound is uniform up to density 5/4. -/
theorem leading_exception (s : Sampling) (M : ClauseModel) {n : ℕ} (hn : 1000 ≤ n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25) :
    |failureProb s M n ⌊ρ * n⌋₊ - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  failureProb_floor s M hn hρ hu

/-- The same bound holds for every transverse product choice, including choices
that depend on the realized support list. -/
theorem transverse_exception (s : Sampling) {n : ℕ} (hn : 1000 ≤ n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1.25)
    (f : (Fin ⌊ρ * n⌋₊ → Triple n) → Fin ⌊ρ * n⌋₊ → Fin n → LocalVec)
    (hf : ∀ w, Transverse (supports w) (f w)) :
    |sampleProb s (fun w => SubfamilyFailure (supports w) (prodRows (supports w) (f w)))
        - 18 * ρ^3 / n| ≤ 10^9 / (n : ℝ)^2 :=
  sharp_failure_transverse s hn hρ hu f hf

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
  hc.core_asymptotics hx

/-- On the same triples, both quantum events, matching, full binary row rank and
consistency with an independent right-hand side agree with high probability.
The error is uniform over feasible deterministic list lengths. -/
theorem binary_coupling (s : Sampling) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (s = .distinct → m ≤ Fintype.card (Triple n)) →
      1 - ε < coupledProb s (XorAgreement (n := n) (m := m)) :=
  by
    obtain ⟨ξ, hc, _⟩ := existsUnique_critical
    exact hc.xor_uniform_agreement s

/-- The rank and consistency events have the same Gaussian transition curve. -/
theorem binary_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    GaussianWindow (fun n m => sampleProb s (FullBinaryRank (n := n) (m := m)))
        (alpha ξ) (sigma ξ) ∧
    GaussianWindow (fun n m => coupledProb s (XorConsistent (n := n) (m := m)))
        (alpha ξ) (sigma ξ) :=
  hc.xor_window_laws s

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
  ⟨LocalDim.generic_subfamilies hq e, LocalDim.generic_product_subfamilies hq e⟩

/-- Under the stronger bound on admissible subfamilies, both generic dimensions
are equal to the alternating binomial sum. Positivity is equivalent to a capacitated assignment. -/
theorem dimension_formula {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {q : V → ℕ} {e : I → Finset V} (hq : LocalDim.Good q) (hs : LocalDim.Strong q e) :
    LocalDim.gDim q e = LocalDim.pDim q e ∧
    (LocalDim.gDim q e : ℚ) = LocalDim.formula q e ∧
    (0 < LocalDim.gDim q e ↔ LocalDim.CapSDR q e) ∧
    (0 < LocalDim.pDim q e ↔ LocalDim.CapSDR q e) :=
  hs.generic_dims hq

/-- The simultaneous event also holds for any prescribed sequence of pairs and triples. -/
theorem mixed_supports {n m : ℕ} {d : Fin m → ℕ} (s : Sampling) (hn : 1000 ≤ n)
    (hm : m ≤ horizon n) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) :
    1 - 750000 / (n:ℝ) ≤ mixtureProb s (fun w : Mixture n d => UniformKernels (mixSupports w)) :=
  random_quantum_mixture s hn hm hd

/-- For a loopless multigraph with no edge used more than twice, the two
minimum dimensions are the product of the component factors. Triple repetition
is exactly the obstruction to simultaneous generic product spanning. -/
theorem pair_dimensions {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I]
    {e : I → Finset V} (he : ∀ i, (e i).card = 2) :
    (PairFamily e → UniformKernels e ∧ gDim e = pairRank e ∧ pDim e = pairRank e ∧
      (0 < pairRank e ↔ SDR e)) ∧
    ∀ M : ClauseModel, M.genericFailure e ↔ ¬ PairFamily e :=
  ⟨fun hp => ⟨hp.uniformKernels, hp.generic_dims⟩, fun M => generic_failure_iff_repeated_pair M he⟩

/-- For pairs, both density thresholds equal one half. The behavior at exactly
one half is left unspecified. -/
theorem pair_threshold (s : Sampling) (d : Test) :
    sSup {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 1)} = 1/2 ∧
    sInf {a : ℝ | 0 ≤ a ∧
      Tendsto (fun n : ℕ => pairRate s d n ⌊a*n⌋₊) atTop (𝓝 0)} = 1/2 :=
  pair_threshold_values s d

/-- The two Gaussian laws hold uniformly over transverse product factors chosen
after the entire list of supports is revealed. For the second law, all prefixes
use the same choice of factors. -/
theorem adaptive_window {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ m : ℕ,
      |adaptiveRate s f n m - normalCDF (-centeredCount (alpha ξ) n m / sigma ξ)| < ε) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f : ProductChoice, TransverseChoice f → ∀ x : ℝ,
      dist (cdf (gaussianReal 0 ⟨sigma ξ ^ 2, sq_nonneg _⟩) x)
        (adaptiveStoppingProb s f n (fun t => centeredCount (alpha ξ) n t ≤ x)) < ε) :=
  ⟨hc.adaptive_all_counts s, hc.adaptive_uniform_cdf s⟩

end Quantum3SAT.Results
