# Where the Walls Give Way: Characteristic-Free Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and Characteristic-2 Shear Geometry

**Author:** Jonas Hertner (Independent Researcher, ORCID `0009-0009-4575-8521`)  
**Portal:** [https://brave.new/proximity](https://brave.new/proximity)  
**Repository:** `jonashertner/where-the-walls-give-way`  
**Release:** `v1.1.0` (December 2026; synchronized with HexagonMath `2612.08414v2`; see [HEXAGON_RESPONSE_AND_CHANGELOG.md](HEXAGON_RESPONSE_AND_CHANGELOG.md))

This self-contained, one-command reproducible open-source release accompanies the 47-page revised pure-mathematics monograph *Where the Walls Give Way: Characteristic-Free Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and Characteristic-2 Shear Geometry*. It bundles the blank-metadata linearized PDF, complete LaTeX source, zero-dependency Python 3 verification suite (`20/20` check groups passing under `python3 -W error` in `~10` seconds), and Lean 4 concrete arithmetic and bit-vector $\mathbb{F}_2[t]$ certificate bundle (zero custom axioms).

---

## Abstract and Scope

Building on the Autumn 2026 prime-field capacity list-decoding and proximity-gap breakthroughs of Brakensiek, Chen, Putterman, Zhang, and Zheng (`arXiv:2609.08005`), Jeronimo (`arXiv:2609.05870`), Harsha, Kumar, and Saptharishi (`arXiv:2610.08610`), Goyal and Guruswami (`TR25-166`), and Alrabiah, Goyal, and Guruswami (`arXiv:2610.36215`), this monograph investigates four structural frontiers and pairs every positive theorem with the exact algebraic or geometric wall (or open boundary) that limits it:

1. **Characteristic-free jet syzygies, hierarchical $K$-block trapezoids, and exponential-layer stripping (Sections 2 and 3):** A two-parameter generating-function master theorem $M_{d,c} \equiv 0 \pmod{t^{d+c+1}}$ over $\mathbb{Z}$ unifies all universal Reverse-Taylor jet syzygies ($W_{c+2}$, $S_{1,c+2}$, and $T_d$) across every characteristic $p \ge 0$, with $S_{a,b} = +\widetilde{S}_{a,b}$ and Frobenius valuation boosts in characteristics 2 ($W_2^2 - t^4 Y_2^2$, $v_t: 5 \to 6$) and 3 ($W_2^3 + t^6 Y_2^3$, $v_t: 7 \to 9$). Running-minimum $K$-block nested trapezoids ($d_r = \min(d_{r-1}, J_r - S_r)$, proved over $\mathbb{Z}$ even for $p < s$) converge by Lebesgue dominated convergence to full capacity $\alpha^*(K, \rho) \to \rho$ with exact rate-$1/2$ constant $\lim_{K\to\infty}\sqrt{K}(\alpha^*(K, 1/2) - 1/2) = 0.47036933$, producing an exact 309-digit $K = 2$ common-ODE witness and a self-contained large-characteristic proximity-gap proof ($|\mathrm{Bad}_\alpha(U, V)| = O_\varepsilon(N^{2 s(\varepsilon)})$) coupling the $K$-block ODE into Kopparty Taylor lifting and Fulton projective Bezout agreement-variety descent. Separately, a factor-2 downward-closed hypercube bijection and an all-characteristic Frobenius-Shift Lemma strip one exponential layer off explicit subspace-design towers, paired with $O(\log n)$-seed Margulis-Gabber-Galil samplers (`G_{MGG}(4)`), a six-line characteristic-free slice-rank parabola-cap bound, and exact $U^3 = 1$ certification of all 1,008 Zhu $\mathbb{F}_{64}$ codewords.
2. **Fixed-field Toric-BKK rigidity, the dimensional barrier, and characteristic-2 obstructions (Section 4):** Lattice doubling $2Q$ with a smooth $(0,0,0)$ toric chart and varying-pivot nef Cartier positivity yields characteristic-$p$ weighted-differential BKK bounds $\deg_{\mathbb{A}^3} Z \le 6\,\mathrm{Vol}_3(Q)$, closing `KoalaBear.Ext6` order-3 (`71.50` bits) and repaired order-4 (`72.00` bits, thresholds `5,399 / 4,360 / 4,125`) cases, matched by constructive $\Omega(k^3)$ non-degeneracy lower bounds and a sharp dimensional barrier $24\,\mathrm{Vol}_4(Q_4(k,k)) = \frac{13}{36} k^4$ (`69.995 > 57.932` bits at $d = 4$). In characteristic 2, a repaired `KerD45` secant identity isolates an explicit hit-site obstruction, while Lean-checked concrete arithmetic and bit-vector Ore coprimality certify the `63.99`-bit binary Johnson floor.
3. **Breaking the $\sqrt{p}$ wall on linear-field Kloosterman domains (Section 5):** Kloosterman superlevel domains $A_{\mathrm{Kl}}(\tau) \subset \mathbb{F}_p^*$ obey the universal Neyman-Pearson energy law $R_4^+, R_4^\times \to 2 - \lambda(\tau)^2$ and $U(2)$ Catalan monodromy (with an exact $\mathbb{F}_{p^2}$ Hasse-Davenport subfield bias repaired by projection). A unified Lang-isogeny Deligne Weil II theorem establishes global $H \ge 1$ constants defeating multiplicative, Chebyshev, and degree-2 Velu Lattes maps with arbitrary Mobius twists past $\sqrt{p}$, extended to 2-fold composed maps and primitive $S_{D_{\mathrm{eff}}}$ maps under an explicit overlap bound $D_1 + D_2 \le 2\kappa D_{\mathrm{eff}}$. Conversely, a four-metric energy no-go barrier proves additive and multiplicative spectral tests cannot detect Velu subgroups, and rank-$k$ perturbations hit a sharp rigidity cliff $k(m-1)^2 + 2k + 3$.
4. **Characteristic-2 shear geometry and Hensel non-drop tree structure on low-$d_F$ additive domains (Section 6):** Proves unconditionally the coupled two-stage $c_0^{q_0}$-shear vanishing identity $Q_{\mathrm{cup}}(f) \equiv 0$ with guaranteed nonempty top-order overlap above $2(r_s - 1) + q_0(K - 2) < 2 r_s A$ ($\Theta(J N^3)$ interpolation scaling), full-block $M_{\mathrm{dec}}$-pivot column restriction whenever $\Delta = \mathrm{rank}(M_{\mathrm{dec}}) - \mathrm{rank}(M_{\mathrm{cup}}) > 0$, triangular $b$-direction breakout ($c_{\mathrm{break}}^{\mathrm{TRUE}}(\rho) < 1$ across all $\rho \in (0, 1)$), Artin-Schreier Galois descent on $P_{\mathrm{gap}}$, and a four-part $Z_2$-linear Hensel non-drop tree structure theorem via a new 2-Adic Halving Rigidity Lemma (weight monotonicity, $W > 2 \implies \le 1$ non-drop child, sharp $(2K)^g$ global weight-2 bound attained at $K^2 = 16$ over $\mathbb{F}_{2^8}, d = 3$, and unconditional $16^g K^{3.42 g}$ polynomial non-drop leaf bound for arbitrary $\deg_{Z_1} Q$, matched by a 14-term $K = 6$ witness giving $16 > 2K$). Remark 6.1, Table 6, and Open Problem 5 explicitly state the two remaining open steps for unconditional worst-case decoding on $V_d$ (proving $\Delta > 0$ for every worst-case word above $c_{\mathrm{break}}^{\mathrm{TRUE}}$ and bounding weight-dropping transitions when $W_0 > 2$) as well as the structural exclusion of literal `BF64` ($d_F(r) = 2^{20}$).

### Honest Three-Tier Verification Ledger (Section 7.1)

1. **Analytical proofs (Sections 2 to 6):** All general algebraic and geometric theorems are proved analytically on paper (not formalized in Lean 4).
2. **Mechanized Lean 4 concrete certificates (`lean4/`):** Mechanically check concrete integer arithmetic inequalities and $\mathbb{F}_2[t]$ bit-vector Ore coprimality with zero custom axioms (`Paper5_ToricBKK_Cert.lean`: `4/4` zero-axiom `[]` theorems; `Paper5_Binary6399_Ore_Cert.lean`: `8/8` theorems with verbatim `#print axioms` footprints reported in Section 7.1, including `[propext, Classical.choice]` on `bf64_ore_poly_coprime` and `[propext, Classical.choice, Quot.sound]` on `johnson_list_size_bound`).
3. **Standalone Python 3 computational suite (`scripts/verify_paper5_pure_math.py`):** Zero-dependency standard-library verification of `20/20` concrete finite-field, symbolic, and big-integer check groups under `python3 -W error`.

---

## One-Command Reproducibility

Requires Python 3.9+, Lean `v4.36.0`+ (via `elan` or `PATH`), and Tectonic (or TeX Live with `lmodern`, `tikz`, `booktabs`, `tabularx`, `hyperref`):

```bash
make verify-all
```

Individual verification targets:

```bash
make verify-python   # Run all 20 standalone Python 3 check groups with -W error (~10s)
make verify-lean     # Type-check both Lean 4 certificate files (0 custom axioms)
make verify-tex      # Recompile monograph in a temp dir and assert 0 warnings/overfull/underfull
make verify-sums     # Verify SHA256SUMS.txt across all release files
```

---

## Repository Layout

```text
.
├── README.md
├── HEXAGON_RESPONSE_AND_CHANGELOG.md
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
| **Sec. 2** (Pillar I-A: Characteristic-Free Jet Syzygies & $K$-Block ODEs) | Thms. 2.1, 2.2, 2.3, 2.4; Prop. 2.1 | `verify_paper5_pure_math.py` Checks 01 to 05 and Check 19 |
| **Sec. 3** (Pillar I-B: Single-Exp Subspace Designs & Walls) | Lem. 3.1; Thms. 3.1, 3.2, 3.3, 3.4, 3.5; Prop. 3.1 | `verify_paper5_pure_math.py` Checks 06 to 07 |
| **Sec. 4** (Pillar II: Toric-BKK Rigidity & Char-2 Obstructions) | Thms. 4.1, 4.2, 4.3, 4.4; Prop. 4.1 | Checks 08 to 11; `Paper5_ToricBKK_Cert.lean` (0 axioms); `Paper5_Binary6399_Ore_Cert.lean` (std axioms) |
| **Sec. 5** (Pillar III: Kloosterman Sheaves Past $\sqrt{p}$) | Prop. 5.1; Thms. 5.1 to 5.8 | `verify_paper5_pure_math.py` Checks 12 to 15 |
| **Sec. 6** (Pillar IV: Char-2 Shear Geometry & Hensel Non-Drop Trees) | Thms. 6.1 to 6.5; Prop. 6.1; Rem. 6.1 | `verify_paper5_pure_math.py` Checks 16 to 18 and Check 20 |

---

## Authoritative SHA-256 Manifest (`v1.1.0`)

The shipped PDF is linearized (`Optimized: yes`) with clickable bookmarks preserved and all document metadata stripped blank (`Custom Metadata: no`, `Metadata Stream: no`). Verify all tracked files with `shasum -a 256 -c SHA256SUMS.txt`.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.pdf` (`v2`, 47 pp.) | `571,384` | `f1b235f6f6d0b23f70e060550cbde39578e5763a2f3eb3edecf92c2eb1e1f4b1` |
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.tex` | `231,310` | `25f45139dad8fbcb1c9bea2d5468515ac108663b852a91b6425ae670b082a4b4` |
| `scripts/verify_paper5_pure_math.py` (`20/20` PASS) | `154,410` | `ef6bb85ae8ad0ade161c467734fd25e4641d6df1e24d1eb3bb0ccae21b3fe55a` |
| `lean4/Paper5_ToricBKK_Cert.lean` (Lean 4, 0 axioms) | `5,904` | `ff77b2a1ac91670a0ef8c23d54b743245764fc981accd6e091188e69ae7d245c` |
| `lean4/Paper5_Binary6399_Ore_Cert.lean` (Lean 4, std axioms) | `20,369` | `11fb82d3be22dd1de57eef0bf9740a5e79bda977a2d72dcf7ca19ad4eb9a52ff` |
| `HEXAGON_RESPONSE_AND_CHANGELOG.md` | `20,317` | `ef0878688fb52e6b67731273cffb54f00972b19ace47af6092beafa6eade16aa` |

---

## Citation (BibTeX)

```bibtex
@misc{Hertner2026Walls,
  author       = {Jonas Hertner},
  title        = {Where the Walls Give Way: Characteristic-Free Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and Characteristic-2 Shear Geometry},
  year         = {2026},
  month        = {December},
  note         = {Monograph, HexagonMath 2612.08414v2, ORCID 0009-0009-4575-8521, https://brave.new/proximity}
}
```

## Licensing

- Source code (`scripts/`, `lean4/`, `Makefile`) is dual-licensed under the MIT License (`LICENSE-MIT`) and Apache License 2.0 (`LICENSE-APACHE`), at your option.
- The monograph manuscript, figures, and tables (`paper/`) are licensed under Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).
