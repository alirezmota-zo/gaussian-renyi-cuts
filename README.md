# Gaussian entanglement from the cost of sharing bits

Ali Reza Motavalli, independent researcher  
Preprint · 22 December 2026 · v1.0.0

[Preprint](gaussian_wire.pdf) · [LaTeX](gaussian_wire.tex) · [Lean project](lean/) · [Verification log](verification.txt) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25512415) · [GitHub](https://github.com/alirezmota-zo/gaussian-wire-cost)

This preprint studies how the cost distribution of a random product of shared bits can determine the entanglement spectra of coupled oscillators. It has not been peer reviewed. The literature comparison does not establish priority.

## Main statements

* Theorem 1.1 recovers a normalized Gaussian wavefunction matrix from the probabilities of zero cost and each single pair distance. The law is that of the specified random product of shared bits. One observation of cost is insufficient.
* Theorem 1.2 identifies order two as the unique positive Rényi order admitting nonnegative ordinary hypergraph cuts for all admissible real Gaussian states. Four modes suffice to disprove universality at any other order. The weak path can depend on the order.
* Theorem 5.1 couples the marginal distributions of the total thermal occupation across all cuts using absolute charges on individual loops. Equation (23) gives an integer-moment formula in terms of empty configurations.

## Reproduce the formal check

The project uses Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. With elan and network access for the initial dependencies, start in the folder containing this README.

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean GaussianWire.lean
lake env lean ../ProjectReplay.lean
```

The final command invokes the Lean checker on each compiled project module with its imported dependencies. This second pass succeeded for all 26 modules. Its output is in `kernel-replay.txt`. The checker is part of the same Lean release.

The recorded build used the pinned Lean executable directly, with prebuilt Mathlib and a fresh directory for all local modules. The file `verification.txt` records the order and the printed axiom lists. All main proofs depend only on propositional extensionality, classical choice and the quotient axiom. The sources use no proof placeholders, additional axioms or native decision shortcuts.

| Starting point | Content |
| --- | --- |
| `lean/QuantumLoops.lean` | The theorems `sharp_four` and `unique_order` combine positivity and both strict obstructions. |
| `lean/Entropy.lean` | The spectral definition, `Representable`, and the determinant bridge at order two. |
| `lean/Loops.lean`, `lean/Walks.lean`, `lean/Sampling.lean` | Convergent trace series, rooted walks, support weights, normalized joint Poisson law and crossing probabilities. |
| `lean/Cost.lean`, `lean/Atoms.lean`, `lean/PairRate.lean` | Boundary tallies, isolation of pair events, empty probability, and the inverse formula. |
| `lean/Secant.lean`, `lean/Concavity.lean`, `lean/Oscillators.lean` | The same four-site path for every real order above two. |
| `lean/Below.lean`, `lean/WeakPath.lean`, `lean/Transfer.lean` | The weak-coupling limit below two, with the von Neumann case treated explicitly. |
| `lean/ThirdMoment.lean`, `lean/Attenuation.lean` | The determinant of a scaled cut and the order-three identity. |
| `lean/GaussianWire.lean` | Top-level imports, spectral void probability and entropies determined by cost atoms. |

The definitions use the real roots of the characteristic polynomial of the covariance block product. The positive-definite product argument and complementary minor calculation are in the project. A cut is any injection from a finite ordinal, and each site carries one mode. The Lean cost theorem assumes the boundary incidence and arithmetic independence conditions specified by `Layout`. It treats the cost as the half-length sum with boundary multiplicities.

The article supplies the physical interpretation via Gaussian normal modes and the operational interpretation via the arithmetic tensor geometry lower bound and the exact cycle conversion theorem. The Lean project does not derive these external results, build the wavefunctions or their tensor products, prove the geometric realization of the layout, or formalize the entire marked-loop theorem. See Section 6 for the scope.

## Independent checks

Run from the folder containing the manuscript with Python 3.11 or later and NumPy installed.

```sh
python3 checks.py
```

The run in `checks.txt` used Python 3.12 with NumPy 2.3.5. Tiny roundoff differences can vary across machines. The script evaluates all 32 cuts of a five-site example, moments of orders 2 through 11, the reconstruction and projection formulas, exact rational truncated charges on a four-site path, and high-precision sign examples on both sides of two. The script is independent of Lean.

The manuscript builds with `tectonic gaussian_wire.tex`. The source is self-contained apart from standard LaTeX packages. The bibliography includes links to the relevant papers.
