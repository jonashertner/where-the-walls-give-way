# Where the Walls Give Way: Capacity Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and All-Rate Binary Decoding

**Author:** Jonas Hertner (Independent Researcher, ORCID `0009-0009-4575-8521`)  
**Portal:** [https://brave.new/proximity](https://brave.new/proximity)  
**Target Repository:** `jonashertner/where-the-walls-give-way`  
**Release Date:** December 2026

This self-contained, one-command reproducible open-source release accompanies the 36-page pure-mathematics monograph *Where the Walls Give Way: Capacity Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and All-Rate Binary Decoding*. It bundles the blank-metadata linearized PDF, complete LaTeX source, zero-dependency Python 3 verification suite (`18/18` check groups passing in `~4.2` seconds), and zero-axiom Lean `v4.36.0` formal certificate bundle.

---

## Abstract

Once the three-decade Johnson barrier fell in Autumn 2026 through hidden Hasse derivatives and subspace-design codes, and once the astronomical exponents of those first theorems were collapsed in companion monographs, four deeper structural questions came into sharp view. First, can derivative-jet interpolation over arbitrary evaluation domains reach full list-decoding capacity $\rho$, rather than stalling around $0.683$ at rate $1/2$, and can explicit subspace designs shed an entire exponential layer? Second, why do fixed production fields resist high-order differential elimination even when common differential equations exist all the way to capacity? Third, can any explicit linear-field prime-field domain break the classical $\sqrt{p}$ barrier against rational pullbacks? Fourth, can characteristic-$2$ decoding escape the single-stage $\rho < 1/4$ wall to reach all rates $\rho \in (0, 1)$?

This monograph resolves all four questions, pairing every breakthrough with the exact algebraic or geometric wall that limits it:

1. **Capacity $s$-jet interpolation, universal $M_{d,c}$ syzygies, and exponential-layer stripping (Sections 2 and 3):** A two-parameter generating-function master theorem $M_{d,c} \equiv 0 \pmod{t^{d+c+1}}$ unifies all universal Reverse-Taylor jet syzygies ($W_{c+2}$, $S_{1,c+2}$, and $T_d$) across every characteristic, with $S_{a,b} = +\widetilde{S}_{a,b}$ and Frobenius valuation boosts in characteristics 2 and 3. Hierarchical $K$-block nested trapezoids drive common-ODE interpolation to full capacity $\alpha^*(K, \rho) \to \rho$ with exact rate-$1/2$ constant $\lim_{K\to\infty}\sqrt{K}(\alpha^*(K, 1/2) - 1/2) = 0.47036933$, producing an exact 309-digit 76-bit common-ODE witness and an unconditional zero-casework capacity proximity theorem over large-characteristic polynomial fields $|\mathbb{F}| = N^{O_\varepsilon(1)}$. Separately, a factor-2 downward-closed hypercube bijection and an all-characteristic Frobenius-Shift Lemma strip one full exponential layer off explicit subspace-design towers, cutting $L = 2$ at $R = 9/16$ to $[F:K] = 117{,}288{,}381{,}359{,}406{,}970{,}983{,}270$ at radius $55/216$, paired with $O(\log n)$-seed Margulis-Gabber-Galil samplers, a six-line characteristic-free slice-rank parabola-cap bound, and exact $U^3 = 1$ certification of all 1,008 Zhu $\mathbb{F}_{64}$ codewords.
2. **Fixed-field Toric-BKK rigidity, the dimensional barrier, and characteristic-2 obstructions (Section 4):** Lattice doubling $2Q$ with a smooth $(0,0,0)$ toric chart and varying-pivot nef Cartier positivity yields characteristic-$p$ weighted-differential BKK bounds $\deg_{\mathbb{A}^3} Z \le 6\,\mathrm{Vol}_3(Q)$, closing `KoalaBear.Ext6` order-3 (`71.50` bits) and repaired order-4 (`72.00` bits, thresholds `5,399 / 4,360 / 4,125`) cases, matched by constructive $\Omega(k^3)$ non-degeneracy lower bounds and a sharp dimensional barrier $24\,\mathrm{Vol}_4(Q_4(k,k)) = \frac{13}{36} k^4$ (`69.995 > 57.932` bits at $d = 4$). In characteristic 2, a repaired `KerD45` secant identity isolates an explicit hit-site obstruction, while Lean-verified Ore coprimality and a sharp `63.99`-bit binary Johnson certificate mark the exact current floor.
3. **Breaking the $\sqrt{p}$ wall on linear-field Kloosterman domains (Section 5):** Kloosterman superlevel domains $A_{\mathrm{Kl}}(\tau) \subset \mathbb{F}_p^*$ obey the universal Neyman-Pearson energy law $R_4^+, R_4^\times \to 2 - \lambda(\tau)^2$ and $U(2)$ Catalan monodromy (with an exact $\mathbb{F}_{p^2}$ Hasse-Davenport subfield bias repaired by projection). A unified Lang-isogeny Deligne Weil II theorem establishes global $H \ge 1$ constants defeating multiplicative, Chebyshev, and degree-2 Velu Lattes maps with arbitrary Mobius twists past $\sqrt{p}$, extended to 2-fold composed maps and primitive $S_{D_{\mathrm{eff}}}$ maps under an explicit overlap bound $D_1 + D_2 \le 2\kappa D_{\mathrm{eff}}$. Conversely, a four-metric energy no-go barrier proves additive and multiplicative spectral tests cannot detect Velu subgroups, and rank-$k$ perturbations hit a sharp rigidity cliff $k(m-1)^2 + 2k + 3$.
4. **All-rate characteristic-2 shear decoding on low-$d_F$ additive domains (Section 6):** A two-stage $c_0^{q_0}$-shear coupling in $\Theta(N^4)$ variables, paired with full-block $M_{\mathrm{dec}}$-pivot column restriction, triangular $b$-direction breakout ($c_{\mathrm{break}}^{\mathrm{TRUE}}(\rho) < 1$ across all $\rho \in (0, 1)$, with worst-case values `0.7247` at $\rho = 0.50$, `0.9104` at $\rho = 0.90$, `0.9896` at $\rho = 0.99$, and `0.999894` at $\rho = 0.9999$), Galois-transitivity resultant non-vanishing, and a sharp $Z_2$-linear Hensel dichotomy ($\le 1$ child for $W > 2$; $K^{O(1)}$ leaves for arbitrary $\deg_{Z_1}$ with a live $16 > 2K$ witness at $K = 6$), lifts characteristic-2 decoding past $\rho = 1/4$ on low-$d_F$ additive domains $V_d$ while explaining precisely why literal `BF64` ($d_F(r) = 2^{20}$) remains structurally distinct.

---

## One-Command Reproducibility

Requires Python 3.9+, Lean `v4.36.0` (via `elan` or `PATH`), and Tectonic (or TeX Live with `lmodern`, `tikz`, `booktabs`, `tabularx`, `hyperref`):

```bash
make verify-all
```

Individual verification targets:

```bash
make verify-python   # Run all 18 standalone Python 3 check groups with -W error (~4.2s)
make verify-lean     # Type-check both Lean v4.36.0 certificate files (0 custom axioms)
make verify-tex      # Recompile monograph in a temp dir and assert 0 warnings/overfull/underfull
make verify-sums     # Verify SHA256SUMS.txt across all release files
```

---

## Repository Layout

```text
.
├── README.md
├── Makefile
├── SHA256SUMS.txt
├── LICENSE-MIT
├── LICENSE-APACHE
├── LICENSE-CC-BY-4.0
├── paper/
│   ├── Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.pdf
│   └── Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.tex
├── scripts/
│   └── verify_paper5_pure_math.py
└── lean4/
    ├── Paper5_ToricBKK_Cert.lean
    └── Paper5_Binary6399_Ore_Cert.lean
```

---

## Theorem Index and Verification Map

| Section | Theorems / Propositions | Standalone Checks & Lean Certificates |
|---|---|---|
| **Sec. 2** (Pillar I-A: Capacity $s$-Jets & Universal Syzygies) | Thms. 2.1, 2.2, 2.3, 2.4; Prop. 2.1 | `verify_paper5_pure_math.py` Checks 01 to 05 |
| **Sec. 3** (Pillar I-B: Single-Exp Subspace Designs & Walls) | Lem. 3.1; Thms. 3.1, 3.2, 3.3, 3.4, 3.5; Prop. 3.1 | `verify_paper5_pure_math.py` Checks 06 to 07 |
| **Sec. 4** (Pillar II: Toric-BKK Rigidity & Char-2 Obstructions) | Thms. 4.1, 4.2, 4.3, 4.4; Prop. 4.1 | Checks 08 to 11; `Paper5_ToricBKK_Cert.lean` (0 axioms); `Paper5_Binary6399_Ore_Cert.lean` |
| **Sec. 5** (Pillar III: Kloosterman Sheaves Past $\sqrt{p}$) | Prop. 5.1; Thms. 5.1 to 5.8 | `verify_paper5_pure_math.py` Checks 12 to 15 |
| **Sec. 6** (Pillar IV: All-Rate Char-2 Shear Decoding) | Thms. 6.1 to 6.5; Prop. 6.1 | `verify_paper5_pure_math.py` Checks 16 to 18 |

---

## Authoritative SHA-256 Manifest

The shipped PDF is linearized (`Optimized: yes`) with clickable bookmarks preserved and all document metadata stripped blank (`Custom Metadata: no`, `Metadata Stream: no`). Verify all tracked files with `shasum -a 256 -c SHA256SUMS.txt`.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.pdf` (36 pp.) | `457,642` | `fce6e004d0ad5fa4c3c6c20acd9f9e109ac528f3fed4c317a5421a0d25d74ba4` |
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.tex` | `174,611` | `65e64743a5f67bf9b18cf595cbc6f3df62533d8702f46c03691bfb887a6c33f9` |
| `scripts/verify_paper5_pure_math.py` (`18/18` PASS) | `141,839` | `515663bbe6f0932a330218580e63bf359d8be6f2ad298582b941589ceddf4a31` |
| `lean4/Paper5_ToricBKK_Cert.lean` (Lean `v4.36.0`, 0 axioms) | `5,904` | `ff77b2a1ac91670a0ef8c23d54b743245764fc981accd6e091188e69ae7d245c` |
| `lean4/Paper5_Binary6399_Ore_Cert.lean` (Lean `v4.36.0`, std axioms) | `20,369` | `11fb82d3be22dd1de57eef0bf9740a5e79bda977a2d72dcf7ca19ad4eb9a52ff` |

---

## Citation (BibTeX)

```bibtex
@misc{Hertner2026Walls,
  author       = {Jonas Hertner},
  title        = {Where the Walls Give Way: Capacity Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and All-Rate Binary Decoding},
  year         = {2026},
  month        = {December},
  note         = {Monograph, ORCID 0009-0009-4575-8521, https://brave.new/proximity}
}
```

## Licensing

- Source code (`scripts/`, `lean4/`, `Makefile`) is dual-licensed under the MIT License (`LICENSE-MIT`) and Apache License 2.0 (`LICENSE-APACHE`), at your option.
- The monograph manuscript, figures, and tables (`paper/`) are licensed under Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).
