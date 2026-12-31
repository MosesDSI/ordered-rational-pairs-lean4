# Ordered Rational Pairs & Biquadratic Fields in Zero-Axiom Lean 4

[![6-Gate Zero-Axiom Audit](https://github.com/MosesDSI/ordered-rational-pairs-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/MosesDSI/ordered-rational-pairs-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25766605.svg)](https://doi.org/10.5281/zenodo.25766605)

**Self-contained, zero-Mathlib, zero-axiom Lean 4 (`v4.33.1`) formalization** of parametric ordered quadratic fields $\mathbb{Q}(\sqrt{d})$ (`QPair`) and 4-component biquadratic ordered fields $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ (`QQuad`), built strictly from finite additive `Nat` arithmetic—with **zero `propext`**, **zero `Classical.choice`**, **zero `Quot.sound`**, **zero `sorry`**, **zero `ℝ`**, and **zero truncating `Nat` subtraction, division, or modulo (`NatOps`)**.

- **Kernel footprint:** **`978` constants across `6` modules · `0` axioms (`[]`) · `0` `NatOps` · `0` lexical hits**
- **Verification time:** ~60 seconds from scratch on any machine with Lean 4 `v4.33.1` (no Mathlib cache required)
- **Full mathematical overview:** see [`TECHNICAL_NOTE.md`](TECHNICAL_NOTE.md) and [`VERIFICATION_RECORD.txt`](VERIFICATION_RECORD.txt)

---

## 1. What This Repository Proves

Starting purely from `Nat` addition and multiplication—without invoking $\mathbb{R}$, Cauchy/Dedekind completions, quotient types (`Quot`), or choice principles—this library establishes three kernel-verified results:

1. **Constructive Ordered Quadratic & Biquadratic Fields Without $\mathbb{R}$:**
   - For any `d : Nat` with `NoRatSqrt d` ($\forall p, q \in \mathbb{N},\; q > 0 \implies p^2 \neq d q^2$), `QPair` is a totally ordered, rationally dense field $\mathbb{Q}(\sqrt{d})$ using a 3-branch polynomial norm-dominance order and exact rational bisection (`bisect`).
   - For any independent pair `IndepPair d₁ d₂` (`NoRatSqrt d₁`, `NoRatSqrt d₂`, `NoRatSqrt (d₁ * d₂)`), `QQuad` is a totally ordered, dense, 4-component biquadratic field $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ equipped with exact $V_4$ Galois sign-flip automorphisms (`sigma`, `tau`, Phantom Middle `pi` fixing $\sqrt{d_1 d_2}$ while negating $\sqrt{d_1}$ and $\sqrt{d_2}$).
2. **Algorithmic Order Decidability (`N4`) Without Floating-Point Approximation:**
   - `QPair.ltBool` and `QQuad.ltBool` provide total, zero-axiom, zero-float Boolean decision procedures proved sound and complete against the true ordered-field relations (`QQuad.ltBool_true_iff`, `QQuad.ltBool_false_iff`), instantiated for $(d_1, d_2) = (30, 33)$ and $(2, 3)$.
3. **Sharp Separation Between Countability and Order-Preserving Dimensional Collapse:**
   - **Countable bare-set injections exist:** Explicit zero-`NatOps` Cantor pairings (`encodeQPair_injective`, `encodeQQuad_injective`) constructively inject $\mathbb{Q}(\sqrt{d})$ and $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ into $\mathbb{N}$, $\mathbb{Q}$, and $\mathbb{Q}(\sqrt{d_1})$. Cardinality never prevents flattening $4\text{D} \to 2\text{D} \to 1\text{D}$.
   - **Order + subfield anchoring strictly blocks collapse:** No order-preserving retraction exists from $\mathbb{Q}(\sqrt{d}) \to \mathbb{Q}$ (`incommensurability_blocks_retraction`), nor from $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ onto $\mathbb{Q}(\sqrt{d_1})$, onto $\mathbb{Q}(\sqrt{d_2})$, or onto $\mathbb{Q}$ (`no_order_retraction_4D_to_2D_left`, `_right`, `_to_1D`).
   - **Every hypothesis is load-bearing:** Concrete negative controls prove that dropping density (`density_needed`), subfield anchoring (`retract_needed`, `quad_retract_needed`), or monotonicity (`mono_needed`, `quad_mono_needed`) immediately permits collapse.

> **Honest Scope Boundary:** This package does not challenge classical `[propext, Classical.choice, Quot.sound]` proofs on their own terms. Rather, it isolates a finitary core where continuum completions, quotient types, and choice axioms are strictly unnecessary, replacing limit arguments with explicit polynomial certificates and total Boolean decision procedures.

---

## 2. Direct Map to Headline Theorems (Click Straight Into Lean)

| Result | Lean Identifier | Module & Line |
|---|---|---|
| Additive `Nat` order & difference pairs | `NatLe`, `NatLt`, `DZ`, `splitDiff` | [`Core.lean#L128`](OrderedRationalPairs/Core.lean#L128), [`#L400`](OrderedRationalPairs/Core.lean#L400), [`#L436`](OrderedRationalPairs/Core.lean#L436) |
| Setoid unreduced rationals (zero `Quot`) | `QRat`, `QRat.mul_inv_cancel`, `QRat.qrat_dense`, `QRat.archimedean` | [`QRat.lean#L34`](OrderedRationalPairs/QRat.lean#L34), [`#L325`](OrderedRationalPairs/QRat.lean#L325), [`#L756`](OrderedRationalPairs/QRat.lean#L756), [`#L765`](OrderedRationalPairs/QRat.lean#L765) |
| Parametric 2D field $\mathbb{Q}(\sqrt{d})$ | `NoRatSqrt`, `QPair`, `QPair.norm_eq_zero_iff`, `QPair.mul_inv_cancel` | [`QPair.lean#L11`](OrderedRationalPairs/QPair.lean#L11), [`#L159`](OrderedRationalPairs/QPair.lean#L159), [`#L344`](OrderedRationalPairs/QPair.lean#L344), [`#L399`](OrderedRationalPairs/QPair.lean#L399) |
| Generalized polynomial dominance certificate | `QPair.dominance_mul_lt`, `QPair.sq_add_bound_lt`, `QPair.pos_add`, `QPair.mul_pos` | [`QPair.lean#L546`](OrderedRationalPairs/QPair.lean#L546), [`#L583`](OrderedRationalPairs/QPair.lean#L583), [`#L894`](OrderedRationalPairs/QPair.lean#L894), [`#L1170`](OrderedRationalPairs/QPair.lean#L1170) |
| Constructive rational bisection density | `QPair.bisect`, `QPair.bisect_invariants`, `QPair.pos_margin`, `QPair.qp_dense` | [`QPair.lean#L1244`](OrderedRationalPairs/QPair.lean#L1244), [`#L1250`](OrderedRationalPairs/QPair.lean#L1250), [`#L1491`](OrderedRationalPairs/QPair.lean#L1491), [`#L1700`](OrderedRationalPairs/QPair.lean#L1700) |
| Abstract retraction obstruction | `retraction_is_identity`, `no_retraction_if_gap` | [`Obstruction.lean#L17`](OrderedRationalPairs/Obstruction.lean#L17), [`#L45`](OrderedRationalPairs/Obstruction.lean#L45) |
| 2D $\not\to$ 1D obstruction vs. countability | `incommensurability_blocks_retraction`, `encodeQPair_injective`, `countable_injection_into_QRat` | [`Obstruction.lean#L74`](OrderedRationalPairs/Obstruction.lean#L74), [`#L159`](OrderedRationalPairs/Obstruction.lean#L159), [`#L169`](OrderedRationalPairs/Obstruction.lean#L169) |
| Zero-`NatOps` 2-adic / 3-adic irrationality | `noRatSqrt_two_mul_odd`, `noRatSqrt_three_mul_non3`, `no_order_retraction_Qsqrt2`, `_Qsqrt30` | [`Obstruction.lean#L218`](OrderedRationalPairs/Obstruction.lean#L218), [`#L348`](OrderedRationalPairs/Obstruction.lean#L348), [`#L424`](OrderedRationalPairs/Obstruction.lean#L424), [`#L436`](OrderedRationalPairs/Obstruction.lean#L436) |
| 2D load-bearing negative controls | `density_needed`, `retract_needed`, `mono_needed` | [`Obstruction.lean#L484`](OrderedRationalPairs/Obstruction.lean#L484), [`#L492`](OrderedRationalPairs/Obstruction.lean#L492), [`#L498`](OrderedRationalPairs/Obstruction.lean#L498) |
| Parametric 4D field $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ | `IndepPair`, `noQPairSqrt_of_indep`, `QQuad`, `QQuad.mul_inv_cancel` | [`QQuad.lean#L492`](OrderedRationalPairs/QQuad.lean#L492), [`#L497`](OrderedRationalPairs/QQuad.lean#L497), [`#L542`](OrderedRationalPairs/QQuad.lean#L542), [`#L853`](OrderedRationalPairs/QQuad.lean#L853) |
| Exact `N4` Boolean order oracle | `QQuad.posBool`, `QQuad.posBool_true_iff`, `QQuad.ltBool_true_iff`, `QQuad.ltBool_false_iff` | [`QQuad.lean#L1602`](OrderedRationalPairs/QQuad.lean#L1602), [`#L1619`](OrderedRationalPairs/QQuad.lean#L1619), [`#L1687`](OrderedRationalPairs/QQuad.lean#L1687), [`#L1691`](OrderedRationalPairs/QQuad.lean#L1691) |
| 4D density & $V_4$ Galois automorphisms | `QQuad.qq_dense_qpair1`, `QQuad.qq_dense_qrat`, `QQuad.sigma`, `QQuad.pi_mul`, `QQuad.pi_fixes_s12` | [`QQuad.lean#L2080`](OrderedRationalPairs/QQuad.lean#L2080), [`#L2103`](OrderedRationalPairs/QQuad.lean#L2103), [`#L2119`](OrderedRationalPairs/QQuad.lean#L2119), [`#L2169`](OrderedRationalPairs/QQuad.lean#L2169), [`#L2180`](OrderedRationalPairs/QQuad.lean#L2180) |
| 4D $\not\to$ 2D & 4D $\not\to$ 1D obstructions | `no_order_retraction_4D_to_2D_left`, `_right`, `_to_1D` | [`BiquadraticObstruction.lean#L38`](OrderedRationalPairs/BiquadraticObstruction.lean#L38), [`#L53`](OrderedRationalPairs/BiquadraticObstruction.lean#L53), [`#L68`](OrderedRationalPairs/BiquadraticObstruction.lean#L68) |
| 4D countability witnesses | `encodeQQuad_injective`, `countable_injection_4D_into_QRat`, `countable_injection_4D_into_QPair` | [`BiquadraticObstruction.lean#L86`](OrderedRationalPairs/BiquadraticObstruction.lean#L86), [`#L94`](OrderedRationalPairs/BiquadraticObstruction.lean#L94), [`#L99`](OrderedRationalPairs/BiquadraticObstruction.lean#L99) |
| Concrete $(30, 33)$ biquadratic & `N4` instances | `noRatSqrt_990`, `indepPair_30_33`, `n4_decidable_lt_30_33`, `sqrt30_lt_sqrt33`, `s12_sq_990` | [`BiquadraticObstruction.lean#L108`](OrderedRationalPairs/BiquadraticObstruction.lean#L108), [`#L119`](OrderedRationalPairs/BiquadraticObstruction.lean#L119), [`#L122`](OrderedRationalPairs/BiquadraticObstruction.lean#L122), [`#L132`](OrderedRationalPairs/BiquadraticObstruction.lean#L132), [`#L136`](OrderedRationalPairs/BiquadraticObstruction.lean#L136) |
| 4D $\to$ 2D negative controls | `quad_retract_needed`, `quad_mono_needed` | [`BiquadraticObstruction.lean#L179`](OrderedRationalPairs/BiquadraticObstruction.lean#L179), [`#L185`](OrderedRationalPairs/BiquadraticObstruction.lean#L185) |

---

## 3. One-Command Clean-Room Verification (~60 Seconds)

Requires only [elan / Lean 4 `v4.33.1`](https://github.com/leanprover/elan) (auto-selected via [`lean-toolchain`](lean-toolchain)) and Python 3.

### Linux / macOS
```bash
git clone https://github.com/MosesDSI/ordered-rational-pairs-lean4.git
cd ordered-rational-pairs-lean4
./verify_all.sh
```

### Windows (PowerShell)
```powershell
git clone https://github.com/MosesDSI/ordered-rational-pairs-lean4.git
cd ordered-rational-pairs-lean4
.\verify_all.ps1
```

### What `verify_all` Checks (All 6 Gates + Positive Controls)
| Gate | Command / Script | Verified Result |
|---|---|---|
| **0. Integrity** | SHA-256 check vs. [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) | All `11` immutable `.lean` & config files match |
| **1. Clean Build** | Delete `.lake`, `lake build -v` | `exit 0`, `8/8` jobs, `0` errors, `0` warnings ([`out/01_build.txt`](out/01_build.txt)) |
| **2. Diagnostics** | `lake env lean` on each module | `exit 0`, `0` diagnostics on all `6` files ([`out/02_diagnostics.txt`](out/02_diagnostics.txt)) |
| **3. Kernel Axioms** | [`AuditOrderedPairs.lean`](AuditOrderedPairs.lean) (`collectAxioms` over every constant) | **`978` constants, `0` with axioms** ([`out/03_kernel_audit.txt`](out/03_kernel_audit.txt)) |
| **4. Axiom Control** | [`AuditControl.lean`](AuditControl.lean) | Flags `Classical.em`, `funext`, `Nat.add_right_cancel` ([`out/04_kernel_control.txt`](out/04_kernel_control.txt)) |
| **5. Lexical Hygiene** | [`tools/zero_axiom_hygiene.py`](tools/zero_axiom_hygiene.py) `--selftest` + scan | Selftest `14/14 PASS`; all 6 modules `FORBIDDEN=0 MACRO=0 REVIEW=0` ([`out/05_lexical.txt`](out/05_lexical.txt)) |
| **6. Kernel `NatOps`** | [`tools/zero_axiom_natops.py`](tools/zero_axiom_natops.py) on [`NatOpsControl.lean`](NatOpsControl.lean) + 6 modules (no `--allow`) | Positive control flags `HSub.hSub` (`exit 1`); all 6 modules **`978` scanned, `0` unallowed** ([`out/06_natops.txt`](out/06_natops.txt)) |

### Verification Scope, Trusted Computing Base (TCB) & Audit Hardening Notice

This Stage 1 release (`v2.0.1-biquadratic-zero-axiom`, Zenodo DOI [`10.5281/zenodo.25766605`](https://doi.org/10.5281/zenodo.25766605)) is intentionally **kept frozen** so all `11` immutable source/audit SHA-256 hashes in [`MANIFEST_SHA256.txt`](MANIFEST_SHA256.txt) remain permanently reproducible. For full transparency to formal-methods reviewers, we note two scope boundaries on this release and four verification upgrades built into our subsequent Stage 2 universal $k$-generator tower (`VerifyMultiquadraticTower`):

- **Trusted Computing Base (TCB):** Reporting `0` axioms (`[]`) means zero external axioms (`propext`, `Classical.choice`, `Quot.sound`, `sorryAx`) beyond Lean 4's core dependent type theory (Calculus of Inductive Constructions) and the Lean 4 `v4.33.1` kernel implementation.
- **Setoid representation note:** Because `Quot.sound` is excluded, `QRat`, `QPair`, and `QQuad` are unreduced setoid representations equipped with explicit congruence relations (`eq`). Our obstruction theorems (`incommensurability_blocks_retraction`, `no_order_retraction_4D_to_2D_*`, `_to_1D`) quantify over *all* raw Lean functions `r : X → Q` with weak monotonicity (`lt → le`), which is strictly stronger than blocking only well-defined quotient maps or strictly monotone maps. Conversely, our countability witnesses (`encodeQPair_injective`, `encodeQQuad_injective`) constructively inject the set of **raw representations** into `ℕ` (and `QRat`), which implies countability of equivalence classes without assuming `Quot.sound`.
- **Four audit upgrades implemented in Volume 2 ([`MosesDSI/multiquadratic-tower-lean4`](https://github.com/MosesDSI/multiquadratic-tower-lean4)) and all future builds:**
  1. **`STATEMENT_AUDIT.md`:** Verbatim Lean 4 signatures of every core definition, headline theorem, and negative control paired with exact mathematical translations and explicit TCB/setoid disclosures.
  2. **Stock-Lean `RefereeCheck.lean` (zero custom tools):** Standalone `import` + `#check` + `#print axioms` on every headline theorem so any mathematician can check types and axiom closure using nothing but stock Lean 4.
  3. **External kernel replay (`lean4checker`):** Independent `.olean` typechecker verification in CI (subject to matching `v4.33.1` release support, documented explicitly).
  4. **Transitive `Init` & `NatOps` closure + module-header audit (`AuditClosure.lean`):** Prints `env.header.moduleNames` and recursively audits the full transitive dependency graph (including `Init`) for any `Nat.sub`/`Nat.div`/`Nat.mod`/`Nat.pred` references.

---

## 4. Repository Layout

```text
.
├── README.md                                  # This landing page (direct theorem index)
├── TECHNICAL_NOTE.md                          # Formal mathematical note ("Rosetta Stone")
├── VERIFICATION_RECORD.txt                    # Full 6-gate audit report & hand review
├── MANIFEST_SHA256.txt                        # UTC timestamps & SHA-256 hashes
├── lean-toolchain                             # leanprover/lean4:v4.33.1
├── lakefile.toml                              # Standalone package (0 Mathlib, 0 deps)
├── verify_all.sh / verify_all.ps1             # Cross-platform 6-gate clean-room verifiers
├── AuditOrderedPairs.lean                     # Kernel collectAxioms scanner (all 978 consts)
├── AuditControl.lean                          # Positive control for collectAxioms
├── NatOpsControl.lean                         # Positive control for zero_axiom_natops.py
├── OrderedRationalPairs/
│   ├── Core.lean                              # 273 consts, 0 axioms — Nat & DZ algebra
│   ├── QRat.lean                              # 150 consts, 0 axioms — Setoid unreduced rationals
│   ├── QPair.lean                             # 160 consts, 0 axioms — Parametric Q(sqrt(d))
│   ├── Obstruction.lean                       #  91 consts, 0 axioms — 2D->1D obstruction & controls
│   ├── QQuad.lean                             # 277 consts, 0 axioms — Parametric Q(sqrt(d1), sqrt(d2)) & N4
│   └── BiquadraticObstruction.lean            #  27 consts, 0 axioms — 4D->2D/1D obstruction & (30,33)
├── tools/                                     # Self-contained read-only audit scanners
│   ├── zero_axiom_hygiene.py
│   ├── hygiene_selftest_fixture.lean.txt
│   └── zero_axiom_natops.py
├── out/                                       # Raw unfiltered logs from gates 01..06
└── .github/workflows/verify.yml               # Independent Ubuntu CI running ./verify_all.sh
```

## 5. Authorship, Contributors & Verification Statement

- **Author & Principal Investigator:** **Jonathon Pearson (`MosesDSI`)** — conceived and directed the discrete-first ordered-pair formulation without $\mathbb{R}$ or `Quot`, the countable-vs-order retraction obstruction framing, the `(30, 33)` biquadratic `N4` target, and the 6-gate zero-axiom / zero-`NatOps` clean-room audit standard.
- **Formalization Contributor:** **Google Gemini (via Antigravity)** — Lean 4 (`v4.33.1`) proof engineering across all 6 modules, negative controls, and clean-room audit automation (building on the earlier `OrderObstruction.lean` baseline in Volume 0, which included contributions from Google Gemini and Claude). See [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md).
- **Ground truth:** No claim relies on trust in an AI or in prose. Every one of the `978` constants is checked directly by the Lean 4 `v4.33.1` kernel with empty axiom footprint (`[]`), verified alongside three positive controls (`AuditControl.lean`, `zero_axiom_hygiene.py --selftest`, `NatOpsControl.lean`) and reproducible from scratch via `./verify_all.sh` or `.\verify_all.ps1`.

## Related Repositories (4-Volume Series) & License
- **Volume 0 (Umbrella Monograph, Lean 4 + Mathlib):** [`MosesDSI/primitive-reflexivity-lean4`](https://github.com/MosesDSI/primitive-reflexivity-lean4)
- **Volume 1 (Concrete 2D/4D Zero-Axiom Baseline — *this repo*):** `MosesDSI/ordered-rational-pairs-lean4` (DOI [`10.5281/zenodo.25766605`](https://doi.org/10.5281/zenodo.25766605))
- **Volume 2 (Universal $k$-Generator Tower & 8-Gate Hardened Audit):** [`MosesDSI/multiquadratic-tower-lean4`](https://github.com/MosesDSI/multiquadratic-tower-lean4) (DOI [`10.5281/zenodo.25770167`](https://doi.org/10.5281/zenodo.25770167))
- **Volume 3 (Continuum Obstructions vs. Discrete Resolution — `LPO`/`LLPO`/`WLPO` vs. Measurement Gap & Norm-1 Pell Contraction):** [`MosesDSI/continuum-obstruction-lean4`](https://github.com/MosesDSI/continuum-obstruction-lean4) (DOI [`10.5281/zenodo.25772118`](https://doi.org/10.5281/zenodo.25772118))
- License: [MIT](LICENSE)
