# Constructive Zero-Axiom Ordered Quadratic and Biquadratic Fields from Additive Arithmetic: Decidable Order, Density, and Retraction Obstructions

**Author:** Jonathon Pearson  
**Package:** `./VerifyOrderedRationalPairs` (standalone repo root: `MosesDSI/ordered-rational-pairs-lean4`)  
**Zenodo DOI:** [`10.5281/zenodo.25766605`](https://doi.org/10.5281/zenodo.25766605) (concept DOI: [`10.5281/zenodo.25766604`](https://doi.org/10.5281/zenodo.25766604), archived `2026-12-29T19:11:54Z`)  
**Toolchain:** Lean 4 `v4.33.1` (standalone, zero Mathlib, zero external dependencies)  
**Verification Timestamps:** Clean-room build `2026-12-29T17:32:52Z`, 6-gate audit completed `2026-12-29T17:41:57Z`  
**Kernel Footprint:** `978` constants across `6` modules · **`0` axioms (`[]`)** · **`0` `Nat` sub/div/mod (`NatOps`)** · **`0` lexical hits**

---

## 1. Foundational Question and Scope

Classical formalizations of algebraic number fields (such as Mathlib's `ℝ`, `AdjoinRoot`, or `QuadraticField`) routinely rely on three foundational axioms—`propext`, `Classical.choice`, and `Quot.sound`—alongside Cauchy completions, quotient types, and non-constructive order decisions. In modern formal mathematics, a recurring foundational question (closely related to finitary vs. infinitary analysis) is:

> *How much of ordered algebraic number theory—field closure, total order, algorithmic order decidability, topological density, Galois sign-flip symmetry, and dimensional-collapse obstructions—can be established purely from finite additive natural-number arithmetic (`Nat`, `+`, `*`), using **zero** axioms (`[]`), **zero** quotient types, **zero** real numbers `ℝ`, and **zero** truncating `Nat` subtraction, division, or modulo?*

**Scope and Honest Boundary (`VERIFIED` vs. `INTERPRETIVE`):**
- **What is kernel-verified (`VERIFIED`):** Every theorem cited in Sections 2–4 below compiles in bare Lean 4 `v4.33.1` with zero Mathlib, zero `sorry`, zero `axiom`, zero `Quot.sound`, zero `propext`, zero `Classical.choice`, and zero `Nat` `-`/`/`/`%` across all `978` constants (including compiler-synthesized constants, with `set_option genInjectivity false` on every structure). Because its axiom footprint is strictly empty (`[]`), every result holds simultaneously in classical mathematics and in every constructive, computable, finite-information model.
- **What this note does *not* claim (`INTERPRETIVE` boundary):** Establishing a zero-axiom finitary core for quadratic and biquadratic ordered fields does not invalidate classical `[propext, Classical.choice, Quot.sound]` proofs of analytic or Diophantine theorems (such as Mathlib-based or ultralimit arguments). Rather, it isolates an exact mathematical layer where continuum completions and choice principles are strictly unnecessary, replacing limit arguments with explicit finite polynomial certificates and exact Boolean decision procedures.

---

## 2. Architecture of the Six-Module Zero-Axiom Stack

All six modules reside under `OrderedRationalPairs/` and compile cleanly from scratch (`lake build -v`: `8/8` jobs, `0` errors, `0` warnings).

| Module | Consts | Axioms | `NatOps` | Core Mathematical Content |
|---|---:|---:|---:|---|
| `Core.lean` | 273 | 0 | 0 | Pure `Nat` ring algebra, existential additive order (`NatLe`, `NatLt`), `pow2`, strong induction, total `splitDiff`, and signed difference pairs `DZ` with setoid equality `DZ.eq`. |
| `QRat.lean` | 150 | 0 | 0 | Unreduced rationals `QRat := DZ × (denPred + 1)` with setoid equality `QRat.eq` (zero `Quot`, zero `gcd`, zero division), full ordered-field laws, total `splitDiff`-based inverse, exact halving/midpoint density, and Archimedean bound. |
| `QPair.lean` | 160 | 0 | 0 | Parametric 2D ordered field `QPair` representing `ℚ(√d)` for any `NoRatSqrt d`, field laws, norm/inverse, 3-branch polynomial norm-dominance order `Pos d`, generalized polynomial dominance certificate `dominance_mul_lt`, and exact rational bisection density `qp_dense`. |
| `Obstruction.lean` | 91 | 0 | 0 | Abstract setoid retraction-obstruction layer (`retraction_is_identity`, `no_retraction_if_gap`), parametric 2D→1D impossibility `incommensurability_blocks_retraction`, explicit Cantor-pairing countability witness `encodeQPair_injective` / `countable_injection_into_QRat`, pure additive 2-adic/3-adic `NoRatSqrt` proofs for `d ∈ {2, 3, 30, 33, 110}`, and negative controls (`density_needed`, `retract_needed`, `mono_needed`). |
| `QQuad.lean` | 277 | 0 | 0 | Parametric 4D biquadratic ordered field `QQuad` representing `ℚ(√d₁, √d₂)` over `QPair(d₁)` for any `IndepPair d₁ d₂`, lifted irrationality `noQPairSqrt_of_indep`, full field laws, norm/inverse, total order `Pos d₁ d₂`, exact Boolean decision oracle `posBool`/`ltBool` (`N4`), constructive density over `ℚ(√d₁)`, `ℚ(√d₂)`, and `ℚ`, and zero-axiom `V₄` Galois automorphisms (`sigma`, `tau`, `pi`). |
| `BiquadraticObstruction.lean` | 27 | 0 | 0 | Parametric 4D→2D (left/right) and 4D→1D retraction obstructions, explicit 4D countability witnesses (`encodeQQuad_injective`, `countable_injection_4D_into_QRat`, `countable_injection_4D_into_QPair`), zero-axiom `IndepPair` instances for `(30, 33)` and `(2, 3)`, exact `N4` decidability for `ℚ(√30, √33)`, and 4D→2D negative controls (`quad_retract_needed`, `quad_mono_needed`). |
| **TOTAL** | **978** | **0** | **0** | **All 6 clean-room gates clean, `0` exceptions, no `--allow` list.** |

### Key Constructive Techniques (Why Zero Axioms and Zero `NatOps` Succeed)
1. **Existential additive order over `Nat`:** Defining `NatLe a b := ∃ k, a + k = b` and `NatLt a b := ∃ k, a + (k + 1) = b` avoids both indexed `Nat.le` eliminators and truncating `Nat.sub`, keeping all order proofs constructive and axiom-free.
2. **Setoid rationals without `Quot.sound` or `gcd`:** Representing rationals as `QRat := (num : DZ, denPred : Nat)` for $\text{num}/(\text{denPred} + 1)$ enforces strictly positive denominators structurally. Multiplication of denominators uses `mulPred a b := a * b + a + b` (satisfying $\text{mulPred}(a,b)+1 = (a+1)(b+1)$), and exact reciprocals use structural recursion `splitDiff` on `(p, m)`—requiring zero division and zero `Nat.sub`.
3. **Generalized polynomial norm-dominance certificates:** Positivity on `QPair` (`a + b√d`) and `QQuad` (`u + v√d₂`) is defined purely by a 3-branch polynomial norm sign disjunction (`a² > d·b²` vs. `a² < d·b²`). Closure under addition (`pos_add`) is certified without square roots via the exact identity (`dominance_mul_lt`):
   $$(UV)^2 - (AB)^2 = (U^2 - dB^2)V^2 + (dV^2 - A^2)B^2 > 0$$
   combined with additive square-bound lemmas (`sq_add_bound_lt`, `sq_add_bound_gt`).
4. **Constructive density via exact rational bisection:** Starting from the interval $[1, d]$ (since `NoRatSqrt d` forces $d \ge 2$, hence $1^2 < d < d^2$), `bisect d n` maintains the exact width invariant
   $$2^n (\mathrm{hi}_n - \mathrm{lo}_n) = d - 1$$
   using only exact rational midpoints (`QRat.half`). Combined with an explicit rational margin witness (`pos_margin`) and `approx_sandwich`, this yields constructive density `qp_dense` for every `NoRatSqrt d`, and—chained with `QPair.archimedean`—constructive density `qq_dense_qpair1`, `qq_dense_qpair2`, and `qq_dense_qrat` for every `IndepPair d₁ d₂`.
5. **Algorithmic order decidability (`N4`):** Because `NatLt` admits a sound/complete structural Boolean comparator `natLtBool`, the 3-branch norm-dominance definition immediately lifts to total, zero-float Boolean decision procedures `QPair.ltBool` and `QQuad.ltBool`, proved equivalent to the true field order (`QQuad.ltBool_true_iff`, `QQuad.ltBool_false_iff`).

---

## 3. Main Verified Theorems

### Theorem A — Parametric 2D and 4D Ordered Fields Without `ℝ` (`VERIFIED`)
- For any `d : Nat` satisfying `NoRatSqrt d` ($\forall p, q \in \mathbb{N},\; q > 0 \implies p^2 \neq d q^2$), `QPair` forms a totally ordered, rationally dense field extension of `QRat` with generator `s` satisfying $s^2 = d$ (`QPair.s_mul_s`, `QPair.mul_inv_cancel`, `QPair.pos_trichotomy`, `QPair.pos_add`, `QPair.mul_pos`, `QPair.qp_dense`).
- For any independent pair `IndepPair d₁ d₂` (`NoRatSqrt d₁`, `NoRatSqrt d₂`, `NoRatSqrt (d₁ * d₂)`), $\sqrt{d_2} \notin \mathbb{Q}(\sqrt{d_1})$ (`noQPairSqrt_of_indep`), and `QQuad` forms a totally ordered, decidable, dense 4-component biquadratic field $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ with generators `s1`, `s2`, `s12 = s1 * s2` (`QQuad.s1_mul_s1`, `QQuad.s2_mul_s2`, `QQuad.s1_mul_s2`, `QQuad.s12_mul_s12`, `QQuad.mul_inv_cancel`, `QQuad.pos_trichotomy`, `QQuad.pos_add`, `QQuad.mul_pos`, `QQuad.ltBool_true_iff`, `QQuad.ltBool_false_iff`).
- Exact `V₄` Galois sign-flip automorphisms `sigma`, `tau`, and `pi := sigma ∘ tau` act on `QQuad` as involutive commuting field automorphisms, with `pi` flipping both `s1` and `s2` while fixing their product `s12` (`QQuad.sigma_mul`, `QQuad.tau_mul`, `QQuad.pi_mul`, `QQuad.pi_flips_s1`, `QQuad.pi_flips_s2`, `QQuad.pi_fixes_s12`).

### Theorem B — Sharp Separation Between Countability and Dimensional Collapse (`VERIFIED`)
A standard objection to informal dimensional-collapse arguments over `ℚ(√d)` is that algebraic extensions of `ℚ` are countable, so bijections with `ℚ` exist as bare sets. Our formalization proves both halves side-by-side inside the kernel:

1. **Countable bare-set injections exist:** Using zero-`NatOps` triangular Cantor pairing (`pairNat`), we construct total injections
   $$\text{encodeQPair}: \mathbb{Q}(\sqrt{d}) \hookrightarrow \mathbb{N}, \qquad \text{encodeQQuad}: \mathbb{Q}(\sqrt{d_1}, \sqrt{d_2}) \hookrightarrow \mathbb{N}$$
   yielding bare-set injections `countable_injection_into_QRat`, `countable_injection_4D_into_QRat`, and `countable_injection_4D_into_QPair`. Thus **cardinality never blocks flattening `4D → 2D → 1D`**.
2. **Order + subfield anchoring strictly blocks collapse:**
   - **2D ↛ 1D (`incommensurability_blocks_retraction`):** For any `NoRatSqrt d`, there is no map $f : \mathbb{Q}(\sqrt{d}) \to \mathbb{Q}$ that is order-preserving ($x < y \implies f(x) \le f(y)$) and rationally anchored ($f(\mathrm{emb}(q)) \sim q$).
   - **4D ↛ 2D and 4D ↛ 1D (`no_order_retraction_4D_to_2D_left`, `_right`, `_to_1D`):** For any `IndepPair d₁ d₂`, there is no order-preserving retraction from $\mathbb{Q}(\sqrt{d_1}, \sqrt{d_2})$ anchored on $\mathbb{Q}(\sqrt{d_1})$, on $\mathbb{Q}(\sqrt{d_2})$, or on $\mathbb{Q}$.
3. **Every hypothesis is load-bearing (negative controls):**
   - Dropping density allows a gap with a monotone retraction (`density_needed`, via `2 * n`, gap `1`, and `halfNat`).
   - Dropping subfield anchoring allows a constant monotone map (`retract_needed`, `quad_retract_needed`).
   - Dropping monotonicity allows coordinate projection (`mono_needed` via `x.a`, `quad_mono_needed` via `x.u`).

### Theorem C — Concrete Zero-Axiom Instantiations: `(2, 3)` and `(30, 33)` (`VERIFIED`)
Pure additive 2-adic and 3-adic descent (`noRatSqrt_two_mul_odd`, `noRatSqrt_three_mul_non3`) proves `NoRatSqrt` with zero `%` and zero `/` for `2, 3, 6, 30, 33, 110`, and `30 * 33 = 990 = 110 * 3²` (`noRatSqrt_990`), yielding:
- `indepPair_2_3 : IndepPair 2 3` and `indepPair_30_33 : IndepPair 30 33`;
- Exact decidable order on $\mathbb{Q}(\sqrt{30}, \sqrt{33})$: `n4_decidable_lt_30_33`, `n4_decidable_le_30_33`, `sqrt30_lt_sqrt33` (proved by `rfl` through the certified oracle), and `s12_sq_990`;
- Non-collapsibility theorems `no_order_retraction_Qsqrt30_33_to_Qsqrt30`, `_to_Qsqrt33`, `_to_Q` (and the corresponding `(2, 3)` corollaries).

---

## 4. Clean-Room Verification & Independent Reproduction (~60 Seconds)

All six verification gates are recorded unfiltered in `out/01_build.txt`–`out/06_natops.txt`, summarized in `VERIFICATION_RECORD.txt`, and sealed with UTC mtimes and SHA-256 hashes in `MANIFEST_SHA256.txt`.

To reproduce from scratch from the repository root (Lean `v4.33.1`), run `./verify_all.sh` (Linux/macOS) or `.\verify_all.ps1` (Windows), which executes:
1. Delete `.lake` and `lake-manifest.json`, then run `lake build -v` (`8/8` jobs, `0` errors, `0` warnings).
2. Run `lake env lean` on each of the 6 modules under `OrderedRationalPairs/` (`0` diagnostics).
3. Run `lake env lean AuditOrderedPairs.lean` (`978` constants, `0` with axioms) and positive control `lake env lean AuditControl.lean` (confirms `collectAxioms` detects `Classical.em`, `funext`, `Nat.add_right_cancel`).
4. Run `zero_axiom_hygiene.py --selftest` (`14/14 PASS`) and scan all 6 modules + `AuditOrderedPairs.lean` (`FORBIDDEN=0 MACRO=0 REVIEW=0`).
5. Build `NatOpsControl`, run `zero_axiom_natops.py` on `NatOpsControl` (positive control flags `sampleNatSub` / `HSub.hSub`, `exit 1`), then scan all 6 modules with no `--allow` (`978` declarations scanned, `0` unallowed, `exit 0`).

---

## 5. Open Extensions (`OPEN`)

The iterated `QRat → QPair → QQuad` pattern isolates two clean next mathematical targets:
1. **Arbitrary $k$-generator multiquadratic tower (`Frontier #4`):** Lifting `QQuad` by induction on $k$ to $\mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_k})$ with exact $(\mathbb{Z}/2)^k$ sign-flip automorphisms, algorithmic order decidability, and $2^k \not\to 2^{k-1}$ non-collapsibility at `0` axioms.
2. **Exact integer-square-root lockstep (`Frontier #7`):** Connecting `QQuad.ltBool 30 33` directly to the exact `isqrt(4 n^2 d)` Diophantine beat-lag derivation for the `(30, 33)` cavity lags `(43, 45, 88)`.
