# Explicit spectral gap bounds from PEPS boundary response

**Daegeon Kang, project coordinator. Research manuscript for independent review, 2 December 2026.**

This manuscript addresses two targets in Open Quantum Problems M7. It gives quantitative boundary-response estimates for specified square-lattice PEPS and for the spin-3/2 honeycomb AKLT model on a family of open regions. [Manuscript (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [M7 catalogue entry](https://openquantumproblems.com/p/M7)

| Result | Domain and normalization | Bound in the manuscript |
| --- | --- | --- |
| Theorem 2, heat-bath comparison | Positive diagonal site filters on square-lattice edge registers. Open rectangles with an internal edge, or tori with both periods at least 3. | Gap ≥ 3/4 |
| Theorem 2, boundary response | The same two-site parent terms on open rectangles. | Gap ≥ 243/102400 |
| Theorem 3, honeycomb AKLT | The radius-200 open regions defined in §4, with both index spans at least 406. Every bond term is the unit-strength projector onto total spin 3. | Gap strictly greater than $2^{-(29+36\cdot4^N)}$, where $N=1{,}972{,}548{,}050$ is fixed |
| Appendix A, periodic AKLT | Both periods are multiples of 3 and at least 12. Four local inequalities are hypotheses of Lemma 5. | **Conditional** gap ≥ 717/200000 |

In the square family each site has four edge registers of dimension $q$, with $2\le q\le6$. The common symmetric interaction has oscillation at most one and each coupling has absolute value at most 1/12. The three-state Potts and six-state clock choices therefore have physical site dimensions 81 and 1,296. The infinite-volume conclusions concern a selected limit of open-volume ground states.

The direct square-lattice argument identifies each matched sector of the quantum parent with a classical heat bath and controls mismatched sectors separately. For the open honeycomb model the draft supplies an explicit initial gap and recursion loss for Kastoryano’s boundary-response argument. [Verstraete et al., p. 3](https://arxiv.org/pdf/quant-ph/0601075v2) · [Wu, Theorem 2.1](https://arxiv.org/pdf/math/0611635v1) · [Kastoryano, §5 and Appendices A–C](https://arxiv.org/pdf/2609.27993v1)

## Verification

The formal sources for stages M7-40 through M7-52 and the recorded incremental audits accompany the paper. The arithmetic checks reproduce the spin-projector rank and denominator, recursion constants and conditional periodic multiplier. For the appendix, two local verifiers were replayed. The isolated ring is auxiliary. The weighted two-ring bound is one of the four direct hypotheses. Full verification of the triangle and the two distance-angle inputs, an independent clean Lean replay of the full argument, and expert peer review remain open. [Reproduction commands and evidence](REPRODUCING.md)

Daegeon Kang directed the research and requested verification. Codex developed the arguments, code, formalization and manuscript. Web ChatGPT rederived the square estimate and cross-checked selected calculations. [Contributions](CONTRIBUTIONS.md) · [Citation metadata](CITATION.cff)
