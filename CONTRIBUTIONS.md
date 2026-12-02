# Contributions

**Daegeon Kang — project coordinator.** Kang directed the investigation of M7, set the verification priorities, requested an explicit specification of the tensor families and boundary conditions, and commissioned formalization and cross-checks. Kang exchanged the research materials between Web ChatGPT and Codex and directed preparation for public review. The title page and citation metadata credit this coordinating role.

**Codex.** Building on the project handoff, Codex developed model-specific proof arguments, constants and certificate implementations. It wrote the Lean modules and verification tooling, ran numerical and incremental formal checks, checked the cited literature and drafted the manuscript. It replayed the arithmetic and ring checks used in this edition.

**Web ChatGPT.** In a separate review, Web ChatGPT rederived the direct square-lattice estimate, examined the boundary metric comparison and reconstructed the spin-3 projector from the total-spin polynomial. It checked the finite recursion arithmetic and ran the isolated-ring and weighted two-ring verifiers. The reproducible parts of these calculations are documented in the repository. [Reproduction instructions](REPRODUCING.md)

This edition is a manuscript for independent review. Human expert peer review and a clean Lean audit of the full argument remain outstanding.
