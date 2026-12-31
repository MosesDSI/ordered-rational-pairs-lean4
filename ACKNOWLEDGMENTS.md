# Acknowledgments & Contributors

## Authorship

The mathematical ontology, discrete-first ordered-pair framework without $\mathbb{R}$
or `Quot`, countable-vs-order retraction obstruction framing, Wave-Trap `(30, 33)`
biquadratic `N4` target, and zero-axiom / zero-`NatOps` verification standard
formalized in this repository were authored and directed by **Jonathon Pearson**
(`MosesDSI`).

## Contributors

- **Jonathon Pearson (`MosesDSI`)** — Author & Principal Investigator: conceptual
  foundations, mathematical framework, discrete-first constraints, and verification
  requirements.
- **Google Gemini (via Antigravity)** — Formalization Contributor: Lean 4 (`v4.33.1`,
  zero-Mathlib, zero-axiom, zero-`NatOps`) proof engineering across `Core.lean`,
  `QRat.lean`, `QPair.lean`, `Obstruction.lean`, `QQuad.lean`, and
  `BiquadraticObstruction.lean`, plus the 6-gate clean-room audit harness and
  documentation (`TECHNICAL_NOTE.md`, `VERIFICATION_RECORD.txt`, CI).
- **Prior Baseline Note:** Builds on the earlier `OrderObstruction.lean` ($\mathbb{Q}(\sqrt{2})$)
  baseline in `MosesDSI/primitive-reflexivity-lean4` (which included contributions
  from Google Gemini and Claude).

## Verification Scope

No claim relies on trust in an AI or in prose. Every one of the `978` constants
across all 6 modules is checked directly by the Lean 4 `v4.33.1` kernel with empty
axiom footprint (`[]`) and zero `NatOps`, reproducible from scratch via
`./verify_all.sh` or `.\verify_all.ps1`.
