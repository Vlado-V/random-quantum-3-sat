# The Exact Threshold and Gaussian Window for Random Quantum 3-SAT

*Product states span the satisfying space up to the transition.*

**Vlado Vojdanovski**

[Paper (PDF)](paper/random-quantum-3-sat.pdf) · [Theorem statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Project record](formalization.yaml)

A random rank-one constraint forbids a direction on three of $n$ qubits. The satisfying space is the common kernel of all constraints. Its vectors may be entangled. We study both general local covectors and products of one-qubit covectors. Supports are uniform triples of distinct sites, sampled independently or without replacement.

## The transition

Let $\xi$ be the unique positive solution of $\xi(e^\xi-1)/(e^\xi-1-\xi)=3$ and put $r=1-e^{-\xi}$. The critical density and fluctuation scale are

$$
\alpha_3=\frac{\xi}{3r^2}=0.917935276658\ldots,\qquad
\sigma=\frac{1}{r^2}\sqrt{\frac{(1-r)(r^2+r-1)}{3-2r}}=0.321005677161\ldots.
$$

For $m=\lfloor\alpha_3 n+x\sqrt n\rfloor$ constraints, let $D_m$ be the dimension of the satisfying space. Write $\tau_n$ for the first unsatisfiable prefix. With $\Phi$ the standard normal distribution function,

$$
\Pr(D_m>0)\longrightarrow\Phi(-x/\sigma),\qquad
\frac{\tau_n-\alpha_3 n}{\sqrt n}\ \Longrightarrow\ \mathcal N(0,\sigma^2).
$$

In particular, the limiting success probability at $\lfloor\alpha_3 n\rfloor$ is $1/2$. At fixed density below or above $\alpha_3$ it is one or zero, respectively.

## Why matching determines quantum satisfiability

A system of distinct representatives assigns each constraint to one of its sites, with no site used twice. For generic rows, [Laumann et al.](https://doi.org/10.1103/PhysRevA.81.062345) characterized **product solutions** by this condition. The remaining question is whether entangled states can keep the kernel nonzero after matching fails.

With probability $1-O(1/n)$, every indexed subfamily $E$ of the first $\lfloor5n/4\rfloor$ constraints has a kernel spanned by product solutions. On this same event,

$$
D(E)=\sum_{F\subseteq E}(-1)^{|F|}\prod_{v=1}^n(2-d_F(v)),
$$

where $d_F(v)$ counts rows of $F$ containing $v$. A matching exists exactly when $D(E)>0$. The first quantum and matching failures coincide, and every subsequent kernel is zero. The leading probability that **some** subfamily of $\lfloor\rho n\rfloor$ rows fails product spanning is $18\rho^3/n+O(n^{-2})$ for $0<\rho\le5/4$.

The density $\alpha_3$ is the [classical three-choice matching threshold](https://arxiv.org/abs/0910.5147). [Goswami](https://arxiv.org/abs/1610.07431) proved a Gaussian scaling law for XORSAT with repeated variables. The proof here computes the variance explicitly, treats triples of distinct sites, and compares the full quantum event, matching, binary rank and consistency on the same support list.

## Lean statements

The [comparison file](comparator.json) selects the following results in `Quantum3SAT.Results`. Their definitions and statements appear in [Challenge.lean](Challenge.lean), which imports Mathlib alone. The proof placeholders there are the independent specification. [Solution.lean](Solution.lean) supplies the proofs. They use only `propext`, `Classical.choice` and `Quot.sound`.

| Declarations | Content |
| --- | --- |
| `critical_parameters`, `threshold` | Unique positive root, certified decimal bounds and the three limiting probabilities. |
| `gaussian_window`, `uniform_window` | Survival along every sequence in the window and a uniform approximation over clause counts. |
| `first_failure`, `matching_comparison` | Exact survival identity, uniform convergence of the distribution function and finite error bounds for arbitrary stopping events. |
| `simultaneous_spanning`, `all_prefixes` | Product spanning, dimension and matching for every indexed subfamily through the horizon, with spanning and matching along every continuation. |
| `random_directions` | Almost sure attainment of both generic dimensions under independent uniform unit directions. |
| `leading_exception`, `transverse_exception` | Explicit error at most $10^9/n^2$ for $n\ge1000$, including transverse factors chosen after seeing the supports. |
| `core_surplus` | Joint concentration of both core densities and the Gaussian excess law in the ordered endpoint model. |
| `binary_coupling`, `binary_window` | Uniform agreement for each feasible deterministic list length and the two binary Gaussian limits. |
| `arbitrary_dimensions`, `dimension_formula` | The obstruction to spanning and the alternating binomial formula for sites of varying dimensions. |
| `mixed_supports`, `pair_dimensions`, `pair_threshold` | Mixtures, the exact component rule for multigraphs and the two-choice threshold $1/2$. |
| `adaptive_window` | Both Gaussian laws uniformly over [transverse product factors](Quantum3SAT/Adaptive.lean) selected after seeing the supports. |

The generic dimensions are minima over coefficient spaces. [The sphere laws](Quantum3SAT/Directions.lean) use only local coordinates. [The finite stopping argument](Quantum3SAT/TransferStopping.lean) proves that every list has failed by $6n$ under the generic tests, so the finite definition of the stopping law gives the actual first failure for all sufficiently large $n$. In the product model the simultaneous theorem also covers every transverse assignment, meaning all factors are nonzero and no two incident factors are proportional. The constants in the finite bounds are coarse. The results concern exact satisfiability and give no estimate on the spectral gap.

## Reading the proofs

- [The qubit criterion](Quantum3SAT/Generic.lean) and [simultaneous comparison](Quantum3SAT/TransferKernel.lean) connect product solutions to matching. [The fan](Quantum3SAT/GenericFanAmbient.lean) and [its probability](Quantum3SAT/FanFailure.lean) explain the leading exception.
- [Core fluctuations](Quantum3SAT/CLTScore.lean), [the Hall estimate](Quantum3SAT/Alloc.lean) and [completion of the rows](Quantum3SAT/ProbRepair.lean) yield the [transition laws](Quantum3SAT/Main.lean).
- [Finite chains](Quantum3SAT/HigherSpan.lean) give the varying-dimension spanning theorem of Appendix B. [Generic families](Quantum3SAT/HigherGenericFamilies.lean) pass it to arbitrary covectors. The [tree and tight-subsystem results](Quantum3SAT/DimFormulaResults.lean) include the direct-sum decomposition.
- [The binary estimate](Quantum3SAT/XorEstimate.lean) proves the range needed in Appendix C. [The coupling](Quantum3SAT/XorCouple.lean) compares all five events. [Pair components](Quantum3SAT/PairKernel.lean) and [the two-choice limit](Quantum3SAT/PairTransition.lean) cover the graph case.

## Reproducing the build

[Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned. This is a standalone development. From a checkout with Elan, run

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [manual workflow](.github/workflows/palomar.yml) runs the full Palomar mechanical preflight.

## Authorship

Vlado Vojdanovski directed the investigation and supplied the mathematical manuscripts. OpenAI Codex agents assisted with the mathematical arguments, combined and edited the paper, wrote the Lean development and reviewed the statements against the paper. [The project record](formalization.yaml) gives the sources and scope. The project is released under [Apache 2.0](LICENSE).
