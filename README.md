# Gaussian entanglement as a hypergraph cut

**The unique role of Rényi order two**  
Ali Reza Motavalli · Independent researcher · 22 December 2026 · Preprint v1.0.0

[Preprint](renyi_cuts.pdf) · [LaTeX source](renyi_cuts.tex) · [Lean](lean/) · [Verification](verification.txt) · [Zenodo](https://doi.org/10.5281/zenodo.25512415) · [GitHub](https://github.com/alirezmota-zo/gaussian-renyi-cuts)

## Can one hypergraph represent every subsystem entropy?

Take a pure real Gaussian state with one oscillator per site and a positive definite wavefunction matrix with nonpositive off-diagonal entries. Each hyperedge contributes its nonnegative weight exactly once if a cut splits it. The weights must work for every cut at the chosen order. No auxiliary vertices are allowed.

**Theorem 1.1.** The only positive Rényi order that works for every state in this class is two. Four oscillators suffice to exclude all other orders.

| Order | Mechanism |
| --- | --- |
| Above two | One fixed path violates strong subadditivity. Its proof compares the triples (2, 2, 9) and (1, 6, 6), with equal sums and products. |
| Below two | A weakly coupled path has negative tripartite information for sufficiently small coupling at each fixed order. The scaled limit at order one is log(256/729). |
| Two | The total intensity of closed walks visiting exactly a given set supplies its hyperedge weight. |

**Corollary 3.2.** Without the sign condition, no positive order is universal. A signed four-cycle has tripartite information log(8/9) at order two. This distinguishes the restricted cut cone from the unrestricted pure Gaussian cone in [Sun, Theorem 2](https://arxiv.org/abs/2612.03820).

**Theorem 4.1.** A common ensemble of loops with independent binary step marks couples the marginal laws of total thermal occupation for every cut. Equation (22) expresses integer moments using empty-ensemble probabilities.

## Reproduce the formal check

The project uses Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. With elan and network access for the initial dependencies, start in the folder containing this README.

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean RenyiCuts.lean
lake env lean ../ProjectReplay.lean
```

The final command invokes the Lean checker on each compiled project module with its imported dependencies. This second pass succeeded for all 24 modules. Its output is in `kernel-replay.txt`. The checker is part of the same Lean release.

The recorded build used the pinned Lean executable directly, with prebuilt Mathlib and a fresh directory for all local modules. The file `verification.txt` records the order and the printed axiom lists. All main proofs depend only on propositional extensionality, classical choice and the quotient axiom. The sources use no proof placeholders, additional axioms or native decision shortcuts.

| Starting point | Content |
| --- | --- |
| `lean/QuantumLoops.lean` | The theorems `sharp_four` and `unique_order` combine positivity and both strict obstructions. |
| `lean/Entropy.lean` | The spectral definition, `Representable`, and the determinant bridge at order two. |
| `lean/Loops.lean`, `lean/Walks.lean`, `lean/Sampling.lean` | Convergent trace series, rooted walks, support weights, normalized joint Poisson law and crossing probabilities. |
| `lean/Secant.lean`, `lean/Concavity.lean`, `lean/Oscillators.lean` | The same four-site path for every real order above two. |
| `lean/Below.lean`, `lean/WeakPath.lean`, `lean/Transfer.lean` | The weak-coupling limit below two, with the von Neumann case treated explicitly. |
| `lean/ThirdMoment.lean`, `lean/Attenuation.lean` | The determinant of a scaled cut and the order-three identity. |
| `lean/Signed.lean`, `lean/RenyiCuts.lean` | The signed four-cycle, unrestricted obstruction and spectral void probability. |

The Lean results use the Gaussian spectral entropy formula and injective enumerations of cuts. The formal proof covers the classification, both path witnesses, the signed four-cycle, the support weights, the Poisson zero-count law, the general attenuated determinant and the order-three spectral identity. The physical normal-mode identification, diagonal rescaling, minimality below four sites, cone closure, tensor rank interpretation and marked-loop argument are outside the Lean development. Section 5 details the scope.

## Independent checks

Run `python3 checks.py` with Python 3.11 or later and NumPy. The recorded run in [checks.txt](checks.txt) used Python 3.12 and NumPy 2.3.5. It tests both paths, the signed four-cycle, the 32 cuts of a five-site example, moments of orders 2 through 11 and rationally weighted loop enumeration. These finite tests supplement the proofs.

Build the article with `tectonic renyi_cuts.tex`. The manuscript includes the references and an AI assistance disclosure. This preprint has not been peer reviewed. Priority remains open.
