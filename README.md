# Gaussian entanglement as a hypergraph cut

**Revision of 26 December 2026.** The byline, dedication and contribution statement have been standardized. The statements, assumptions and proof arguments are unchanged.

**The unique role of Rényi order two**  
Ali Reza Motavalli · Independent researcher · 26 December 2026 · Unrefereed preprint.

[Preprint PDF](renyi_cuts.pdf) · [LaTeX source](renyi_cuts.tex) · [Complete reproducibility archive](renyi_cuts_reproducibility.zip) · [Verification scope](VERIFICATION.md) · [ORCID](https://orcid.org/0009-0002-7640-125X)

For pure real Gaussian states with zero position–momentum mixing and one mode per site, the preprint classifies when all subsystem Rényi entropies can be represented as cuts of one nonnegatively weighted hypergraph on the original sites.

- **Order classification.** For the attractive class, Rényi order two is the unique positive universal order. Four modes suffice to exclude every other order.
- **Signed-pattern classification.** A finite simple signed graph admits such an order-two representation for every admissible realization precisely when each connected component is balanced or has at most three sites. All other patterns have arbitrarily weak open counterexamples detected by an even Walsh coefficient.
- **Occupation coupling.** A marked-loop ensemble couples the marginal laws of total thermal occupation on every cut. Its full charge-vector determinant and Fourier inversion determine the joint absolute-before-sum generating function and show nonnegative mixed cumulants of the coupled occupation variables.

The archive contains 44 Lean modules, the exact TeX source, reproducibility instructions, compiler and native kernel receipts, exact rational signed-witness checks, and numerical checks. A fresh run checked all 24 original modules (including four native leaf replays) and 20 additive modules (each native-replayed), with explicit assumptions and remaining written proof bridges. It is not a claim of complete formal verification of quantum probability or the full signed-graph theorem. The original standalone files in the repository are retained from the prior revision; the archive is the complete source of the revised proof development.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.**  OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting; Google Gemini assisted with mathematical critique and refinement. The preprint has not been peer reviewed. Relevant comparisons are documented in the manuscript.

## Revision record

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.
