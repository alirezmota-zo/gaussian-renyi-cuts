# Exact verification scope

Manuscript: *Gaussian entanglement as a hypergraph cut — The unique role of Rényi order two*, Ali Reza Motavalli, unrefereed revision dated 24 December 2026.

Pinned Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52; Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. No software was installed. All source modules have been copied byte-for-byte from the tested clean baseline/additive workspaces. The original 24 modules were rebuilt with -DwarningAsError=true, with four native leaf replays (RenyiCuts, Sampling, Attenuation, ThirdMoment). All 20 additive modules were rebuilt against the exact clean baseline and individually native-replayed. Receipts in the two directories are actual compiler/leanchecker logs. The first additive six-module batch returned exit 0, and later independent additive batch exit receipts are included. Printed principal declarations use only propositional extensionality, classical choice and Quot.sound, not Lean.ofReduceBool or sorryAx. See actual theorem signatures for assumptions. The portable replay.py is an equivalent recipe, not a claim that the archived portable wrapper itself was the original replay driver.

## Additive principal results
- SignedWalkExpansion: actual signed logdet expansion dominated by the stable absolute-entry matrix.
- CutWalsh: actual even Walsh coefficient of every split support, necessary nonpositivity for nonnegative hypergraph cuts.
- WalshLeading, SmallSignedStable: actual geometric tail, leading-layer inequality, stability from small entries and entropy obstruction.
- ExactSignedWitness: exact negative triangle-plus-pendant and pentagon finite matrix witnesses; kernel integer coefficients.
- ClosedWalkParity, CycleParity, RootedGraphBridge, ActualWalkLeading, CycleNonEven, MatrixCycleLeading: actual repeated-walk parity, traversal length and product; conditional actual matrix-rooted leading sign; explicit odd-cycle ordering/connectivity and witness premises remain.
- RestoreEdges, RestorePattern: determinant Walsh continuity and actual stable prescribed disjoint-support positive perturbation preserving the obstruction.
- MarkedPhase, MarkedTransfer, MarkedWalk, MarkedLogLaw: finite fair mark characteristic, stable phase-twisted transfer, actual rooted path, exact all-length compensated marked series equals log determinant ratio.
- MarkedFourier: absolute-summable integer-vector intensity Fourier inversion on actual normalized Haar torus.
- MarkedChargeVector: actual integer divergence vector and phase pairing; zero total charge.
- MarkedIntensity: actual countable marked-atom total mass and charge-fiber regrouping.

The manuscript is a written theorem proof for pure real zero-qp Gaussian states with one mode per site, not a claim of complete Lean verification of the whole signed-graph classification or quantum probability interpretation. Graph selection, embedding, switching, explicit witness existence in general, small-component and four-site sufficiency, connected support strict positivity, physical normal-mode interpretation, cone closure, tensor rank, compound-Poisson probability construction, final grouped phase-coordinate assembly to the determinant on the torus, and integer-moment arguments remain written proofs. The exact finite signed tests and original numerical script do not establish the universal theorem independently. The supplementary mathematical notes are working derivations, not new publication claims; the final manuscript controls the exact theorem statements.

## Replay
With pre-existing Lean/Mathlib cache at the stated pins, set LEAN_BIN and MATHLIB_ROOT and run python3 replay.py. Or use the retained Lake manifest and toolchain pin with normal Lean setup. No installation is implied. Original deterministic numerical checks require NumPy, while signed_pattern_check.py uses only Python standard-library exact Fraction arithmetic.
