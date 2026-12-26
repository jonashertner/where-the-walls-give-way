# HexagonMath Revision Response and Changelog (`hexagon:2612.08414v1` to `v2`)

**Paper:** *Where the Walls Give Way: Characteristic-Free Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and Characteristic-2 Shear Geometry*  
**Author:** Jonas Hertner (ORCID `0009-0009-4575-8521`)  
**Revision Date:** December 26, 2026  

---

## 1. Response to the HexagonMath Moderator

Dear Moderator,

Thank you for your careful review of `hexagon:2612.08414v1` and for inviting a revised submission under the same identifier. We have completed a full line-by-line audit of the manuscript and have addressed every point raised in your note:

1. **Title, abstract, and attribution of prior work (Brakensiek et al. and Jeronimo):**
   - We removed all claims that this paper "resolves four questions" or independently resolves capacity list decoding or proximity gaps. The revised title (*Where the Walls Give Way: Characteristic-Free Jet Syzygies, Kloosterman Sheaves, Toric Rigidity, and Characteristic-2 Shear Geometry*), abstract, and Section 1 explicitly credit **Brakensiek, Chen, Putterman, Zhang, and Zheng** (`arXiv:2609.08005`, September 2026) for deterministic polynomial-time list decoding of Reed-Solomon codes up to capacity over prime fields on arbitrary evaluation sets via hidden Hasse derivatives, **Jeronimo** (`arXiv:2609.05870`, September 2026) for extending hidden-derivative interpolation (with Kopparty's differential root enumeration and constant-dimensional variety covers) to algorithmic list decoding at capacity and optimal proximity gaps with exact-support mutual correlated agreement, and **Harsha, Kumar, and Saptharishi** (`arXiv:2610.08610`, October 2026) for their unified exposition.
   - Our contribution in Section 2 is now framed accurately: characteristic-free universal Reverse-Taylor syzygies over $\mathbb{Z}$ (valid in all characteristics $p \ge 0$), an exact running-minimum local-rank theorem for $K$-block hierarchical nested trapezoids valid even for $p < s$, a rigorous derivation of the rate-$1/2$ common-ODE convergence law $0.47036933\ldots/\sqrt{K}$ with an exact 309-digit $K = 2$ integer witness, and a self-contained large-characteristic proximity-gap proof coupling the $K$-block ODE into Kopparty Taylor lifting and recursive projective B\'ezout agreement-variety descent.

2. **Section 2 capacity argument (formerly Theorems 2.2 and 2.3; now Theorems 2.2, 2.3, and 2.4):**
   - **Running-minimum repair and complete proof (Theorem 2.2):** Our audit found an explicit counterexample to v1's un-chained local-rank formula (`B = [1, 1], J = [3, 2, 2], m = 4`, where the true rank is `109` in both $\mathbb{F}_{1000003}$ and $\mathbb{F}_{2^{16}}$, whereas the un-chained formula returned `105`). We corrected the indexing ($q_0 = 2$, cap $J_0$) and running-minimum recursion $d_r = \min(d_{r-1}, J_r - S_r)$, and wrote a complete ten-line proof over $\mathbb{Z}$ via summation by parts on $\prod_{r=0}^K W_{q_r}^{d_r - d_{r+1}}$.
   - **Rigorous capacity convergence proof (Theorem 2.3):** We replaced the sketched scaling argument of v1 with a complete four-step proof: (i) finite-$m$ Riemann-sum convergence on the compact polytope $\Omega_K(\tau_1)$; (ii) explicit $L^1$ dominating function $(1 + y_1)\exp(-\frac{1}{2\Delta}\sum y_r)$ under $B_r = M^r$ ($B_r \ge 4 B_{r-1}$) establishing Lebesgue dominated convergence to independent $\mathrm{Exp}(K/\tau_1)$ slacks and the exact incomplete-gamma expectation $\mathbb{E}[(1 - Z)_+^2]$; (iii) column-graded $\mathbb{F}[Z]$-interpolation preserving $\deg_Z \le D_Z$ across $\mathbb{Z}$-coefficient syzygy reductions; and (iv) uniform fourth-moment bound $\mathbb{E}[W_K^4] \le 9$ plus Jensen confinement proving the exact two-sided rate-$1/2$ limit $0.47036933\ldots$.
   - **Self-contained proximity-gap proof (Theorem 2.4):** We replaced v1's incomplete B\'ezout sketch with a complete, self-contained proof (for $p > \max(K_{\mathrm{dim}} - 1, B_{\mathrm{tot}})$ and $K_{\mathrm{dim}} \ge s + 1$) comprising downward-induction partial-derivative stratification, off-domain anchor averaging on $\Gamma \subset \overline{\mathbb{F}}$ ($|\Gamma| = 2 m A + 1$), Kopparty Taylor lifting with exact degree recursion $\deg_a(N_t) \le (2t - 1) B_{\mathrm{tot}}$, $\deg_z(N_t) \le (2t - 1) D_Z$, recursive projective B\'ezout intersection via Fulton (*Intersection Theory*, Example 8.4.6) against agreement hypersurfaces $H_x$, and explicit $2 \times 2$ linear descent for exact correlated agreement on $I(W)$ ($|I(W)| \ge A$), giving $|\mathrm{Bad}_\alpha(U, V)| = O_\varepsilon(N^{2 s(\varepsilon)})$.
   - **Additional Section 2 repairs:** Proved $t^{d-1}$ divisibility in $\mathbb{Z}$ for $M_{d,c}$ via $R_{<d}(u) = (1 - u)\sum_{k=0}^{d-2} Q_k u^k + Q_{d-1} u^{d-1}$, proved the $S_{1,2}$ rank bound via exact integer LP, and corrected Part 4's characteristic-2/3 Frobenius valuation identities to $W_2^2 - t^4 Y_2^2$ ($v_t: 5 \to 6$) and $W_2^3 + t^6 Y_2^3$ ($v_t: 7 \to 9$).

3. **Section 6 characteristic-2 theorems (Theorems 6.1 and 6.5, and full Section 6):**
   - **Theorem 6.1:** Removed all overclaimed "100% blind decoding across all $\rho$" language. Theorem 6.1 now states and proves unconditionally (i) the exact coupled vanishing identity $Q_{\mathrm{cup}}(f) = G_0(f) + W_0(f) G_{W,0}(f) + W_1(f) G_{W,1}(f) \equiv 0$ for every $(G_0, G_{W,0}, G_{W,1}) \in \ker(M_{\mathrm{cup}})$ and agreeing codeword $f$, and (ii) guaranteed nonempty top-order overlap whenever $r_s > q_0/2$ and $2(r_s - 1) + q_0(K - 2) < 2 r_s A$, with exact interpolation dimension scaling $\Theta(J N^3)$.
   - **Theorem 6.2 to 6.4:** Supplied complete self-contained proofs of full-block $M_{\mathrm{dec}}$-pivot column restriction (extracting strictly coupled vectors whenever $\Delta = \rank(M_{\mathrm{dec}}) - \rank(M_{\mathrm{cup}}) > 0$), the three-line triangular $(\tilde{\lambda}, \eta)$ breakout threshold $c_{\mathrm{break}}^{\mathrm{TRUE}}(\rho) < 1$ across all $\rho \in (0, 1)$ with explicit TI-kernel definition and unified $D_{\mathrm{eff}} = \max(D_u, K - 1)$ degree bound, the Case-2 denominator-vanishing maximum, and Artin-Schreier Galois descent on $P_{\mathrm{gap}}$.
   - **Theorem 6.5:** Proved a complete $Z_2$-linear Hensel non-drop tree structure theorem via a new **2-Adic Halving Rigidity Lemma** ($(1 + s)^n h(s)^2 \equiv h^{(q_0)}(s^2/(1 + s)) \pmod{s^L} \implies 2^{v_2(n)} > \lfloor L/2 \rfloor$): (1) unconditional weight monotonicity $W(Q_c) \le v_c \le W(Q)$, global multiplicity conservation $\sum_c v_c \le q_0 + W - 2$ for $W < q_0$, and $\le 1$ non-drop child for every $W > 2$; (2) the 2-Adic Halving Rigidity Lemma; (3) exact $(2K)^g$ leaf bound ($g = \gcd(d - 1, M)$) for $a_1 \equiv 0 \pmod{s^{2K}}$ global weight-2 polynomials, with sharpness attained by $r(s) = (1 + s)^{K - 2}$ ($16 = K^2 > 2K = 8$ at $K = 4$ over $\mathbb{F}_{2^8}, d = 3$); and (4) unconditional polynomial non-drop leaf bound $16^g K^{2g/\log_2(3/2)} < 16^g K^{3.42 g}$ for arbitrary $\deg_{Z_1} Q$, matched by the explicit 14-term $K = 6$ witness ($16 > 2K = 12$).
   - **Explicit open boundaries:** Remark 6.1, Table 6, and Section 7 Open Problem 5 state explicitly that two steps remain open for unconditional worst-case decoding on $V_d$: (a) proving $\Delta > 0$ for every worst-case received word $u$ above $c_{\mathrm{break}}^{\mathrm{TRUE}}(\rho)$, and (b) bounding arbitrary weight-dropping transitions ($W \to W' < W$) when $W_0 > 2$, alongside the structural exclusion of literal `BF64` ($d_F(r) = 2^{20}$).

4. **Honest verification scope (Abstract and Section 7.1):**
   - Replaced all claims of "comprehensive verification" with an explicit three-tier ledger separating: (1) general theorems proved analytically on paper (not formalized in Lean 4); (2) mechanized Lean 4 concrete arithmetic and bit-vector $\mathbb{F}_2[t]$ certificates (`Paper5_ToricBKK_Cert.lean` and `Paper5_Binary6399_Ore_Cert.lean`), reporting exact `#print axioms` footprints verbatim (including `[propext, Classical.choice]` on `bf64_ore_poly_coprime` and `[propext, Classical.choice, Quot.sound]` on `johnson_list_size_bound`); and (3) zero-dependency Python 3 computational checks (`verify_paper5_pure_math.py`, 20/20 check groups passing under `python3 -W error`).

5. **Bibliography audit and corrections:**
   - Every single bibliography entry (all 19 references) was verified live against primary arXiv, ECCC, IACR ePrint, and publisher records. All mismatched titles, author initials, and identifiers were corrected, the bibliography was placed in strict alphabetical order, and every entry is cited in the text.

---

## 2. Itemized Mathematical Audit and Changelog

| Section / Item | Issue Diagnosed in v1 | Action Taken in v2 |
|---|---|---|
| **Title & Abstract** | Overclaimed resolving four questions; overstated Section 2, Section 6, and Lean verification scope. | Retitled cleanly; explicitly credited `BCPZZ26`, `Jer26`, `HKS26`, `GG26`, `AGG26a`; aligned abstract 1-to-1 with proved theorems and three-tier verification scope. |
| **Sec. 2, Thm. 2.1** | $t^{d-1}$ divisibility in $\mathbb{Z}$ was unproved; Eq. (6) $S_{1,2}$ rank bound lacked proof; Part 4 char-2/3 Frobenius identities were garbled. | Added closed-form telescoping proof in $\mathbb{Z}$, exact integer-LP proof of Eq. (6), and verified char-2 ($W_2^2 - t^4 Y_2^2$, $v_t: 5 \to 6$) and char-3 ($W_2^3 + t^6 Y_2^3$, $v_t: 7 \to 9$) identities (Check 04 & Check 19). |
| **Sec. 2, Thm. 2.2** | Un-chained slack formula failed on `B=[1,1], J=[3,2,2], m=4` (true rank `109` vs. v1 formula `105`). | Fixed indexing ($q_0 = 2$, cap $J_0$) and running-minimum slack $d_r = \min(d_{r-1}, J_r - S_r)$; added complete 10-line $\mathbb{Z}$-summation-by-parts proof; verified live in Check 19 (`109 = 109`). |
| **Sec. 2, Thm. 2.3** | Integral equation and $B_r$ scaling were sketched without dominated convergence or $\mathbb{F}[Z]$ degree control. | Added complete 4-step proof (finite-$m$ Riemann convergence, explicit $L^1$ dominating envelope $(1+y_1)\exp(-\frac{1}{2\Delta}\sum y_r)$ for $B_r = M^r$, column-graded $\mathbb{F}[Z]$ interpolation, uniform 4th-moment + Jensen proof of $0.47036933\ldots$); fixed Table 2 column label. |
| **Sec. 2, Thm. 2.4** | v1's 6-line B\'ezout proof on $\{a_r = 0\}$ failed on positive-dimensional loci and did not prove correlated agreement. | Replaced with complete self-contained proof (downward-induction stratification, anchor averaging on $|\Gamma| = 2mA+1$, Kopparty Taylor lifting with exact degree bounds, Fulton projective B\'ezout agreement-variety descent, and $2 \times 2$ linear CA descent), giving explicit $|\mathrm{Bad}_\alpha| = O_\varepsilon(N^{2 s(\varepsilon)})$ (Check 19). |
| **Sec. 3** | Lemma 3.1, Thm. 3.3, and Prop. 3.1 lacked proofs; Thm. 3.4 cited `G_{MGG}(11)` instead of `G_{MGG}(4)`. | Added complete 4-line entropy proof of Lemma 3.1 and full proofs of Thm. 3.3 and Prop. 3.1; corrected `G_{MGG}(4)`; credited `AGG26b` and `Zhu26` accurately. |
| **Sec. 4** | Thm. 4.2 ($R_4$) formula was garbled; Thm. 4.3 missed $\rho_4^4$; Thm. 4.4 omitted $U_0(f) := f + X f'$; Prop. 4.1 misreported Lean axioms; Sec. 4 intro cited outdated $d = 2$ peak wording. | Aligned Thm. 4.1 & Table 4 with Check 09 and Lean cert; replaced Thm. 4.2 with exact $R_4 = Y^4 D^{(3)}(g/Y) - Y^4$ and 5-line coprimality Jacobian proof; fixed $\rho_4^4$ in Thm. 4.3; added complete Thm. 4.4 proof; stated exact Lean axioms in Prop. 4.1 and Remark 4.1. |
| **Sec. 5** | Prop. 5.1, Thm. 5.1, and Thm. 5.7 lacked proofs; Thm. 5.2 blurred fixed-$M$ vs. $M \to \infty$ convergence. | Added complete proofs for Prop. 5.1 (Frobenius invariance), Thm. 5.1, and Thm. 5.7; cleanly separated fixed-$M$ Weil II theorem from the $M \to \infty$ limit in Thm. 5.2. |
| **Sec. 6, Thm. 6.1** | Overclaimed unconditional "100% blind decoding across all rates $\rho \in (0, 1)$"; dimension mismatch $\Theta(N^4)$ vs. $\Theta(N^3)$. | Stated and proved unconditionally the coupled vanishing identity $Q_{\mathrm{cup}}(f) \equiv 0$, nonempty overlap above $2(r_s - 1) + q_0(K - 2) < 2 r_s A$, and exact $\Theta(J N^3)$ scaling. |
| **Sec. 6, Thms. 6.2 to 6.4** | Undefined TI-kernel $(\alpha^*, \theta^*)$; incomplete Case-2 and Galois descent proofs. | Added explicit TI-kernel equation, unified $D_{\mathrm{eff}} = \max(D_u, K - 1)$ triangular $(\tilde{\lambda}, \eta)$ proof, exact Case-2 derivative max proof, and full Artin-Schreier descent proof on $P_{\mathrm{gap}}$. |
| **Sec. 6, Thm. 6.5** | Unproved global weight-2 bound (failed at $g = 2$: $K^2 = 16 > 2K = 8$) and missing general non-drop proof. | Proved full 4-part theorem via new **2-Adic Halving Rigidity Lemma**: weight monotonicity, $W_0 < q_0$ global multiplicity conservation, $W > 2 \implies \le 1$ non-drop child, exact $(2K)^g$ global weight-2 bound (sharp at $K^2 = 16$ over $\mathbb{F}_{2^8}, d = 3$), and unconditional $16^g K^{3.42 g}$ non-drop bound for arbitrary $\deg_{Z_1} Q$ (Check 20). Explicitly separated open worst-case $\Delta > 0$ and weight-drop steps in Remark 6.1, Table 6, and Open Problem 5. |
| **Sec. 7** | Claimed "comprehensive verification" without distinguishing analytic proofs, Python checks, and Lean arithmetic certs. | Added Section 7.1 three-tier honest ledger with exact Lean 4 `#print axioms` footprints and 20/20 Python check summary; expanded open frontiers to 6 problems. |

---

## 3. Complete Bibliography Corrections (Old v1 to Live-Verified v2)

All 19 entries were live-verified on December 26, 2026 against primary arXiv, ECCC, IACR ePrint, and journal metadata and sorted strictly alphabetically (`[1]` to `[19]`):

| Key | v1 Entry (Errors Highlighted) | Live-Verified v2 Entry |
|---|---|---|
| `AGG26a` | O. Alrabiah, R. Goyal, and V. Guruswami, *Explicit Reed-Solomon Codes Achieving List-Decoding Capacity via Subspace Designs*, arXiv:2610.36215, Oct 2026. *(wrong title)* | O. Alrabiah, R. Goyal, and V. Guruswami, *Explicit Reed-Solomon Subspace Designs: Optimal List and Line Decoding*, `arXiv:2610.36215` (ECCC Report TR26-262), October 2026. |
| `AGG26b` | O. Alrabiah, R. Goyal, and V. Guruswami, *Limits of List Decoding and Proximity Gaps in Small and Large Characteristic*, arXiv:2611.07607, Nov 2026. *(wrong title)* | O. Alrabiah, R. Goyal, and V. Guruswami, *Combinatorial limitations of list-decoding Reed-Solomon codes*, `arXiv:2611.07607`, November 2026. |
| `BCIKS20` | E. Ben-Sasson et al., *Proximity Gaps for Reed-Solomon Codes*, FOCS 2020 / J. ACM 2023. *(incomplete metadata)* | E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, and S. Saraf, *Proximity Gaps for Reed-Solomon Codes*, Proc. 61st IEEE Symp. Foundations of Computer Science (FOCS 2020), 900 to 909; full version in J. ACM 70 (2023), no. 5, Art. 31, 1 to 57 (IACR ePrint 2020/654). |
| `BCPZZ26` | J. Brakensiek, Y. Chen, **J. Putterman**, Z. Zhang, and **Z. Zheng**, *Breaking the Johnson Bound for Reed-Solomon Codes over Prime Fields via Hidden Hasse Derivatives*, arXiv:2609.08005. *(wrong initials and wrong title)* | J. Brakensiek, Y. Chen, **A. Putterman**, Z. Zhang, and **K. Z. Zheng**, *Algorithmic List Decoding of Reed-Solomon Codes up to Capacity*, `arXiv:2609.08005`, September 2026. |
| `Del80` | P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHES 52 (1980), 137 to 252. *(verified)* | Unchanged (verified). |
| `Ful93` / `Ful98` | Merged two books under single key `Ful93`. | Split cleanly into `Ful93` (*Introduction to Toric Varieties*, Ann. Math. Stud. 131, Princeton, 1993) and `Ful98` (*Intersection Theory*, 2nd ed., Ergebnisse 3. Folge Vol. 2, Springer-Verlag, 1998). |
| `GG26` | **Z. Guo** and V. Guruswami, *Mutual Correlated Agreement and Capacity Proximity Gaps for Subspace-Design Codes*, **arXiv:2610.39256**. *(wrong first author, wrong title, wrong arXiv ID belonging to Li-Xing-Yuan-Zhu)* | **R. Goyal** and V. Guruswami, *Optimal Proximity Gaps for Subspace-Design Codes and (Random) Reed-Solomon Codes*, ECCC Report TR25-166 / IACR Cryptology ePrint 2025/2054 (2025); Proc. 58th Annual ACM Symp. Theory of Computing (STOC 2026). |
| `GS99` | V. Guruswami and M. Sudan, IEEE Trans. Inform. Theory 45 (1999), 1757 to 1767. *(missing issue no.)* | Added `no. 6` (verified). |
| `HKS26` | P. Harsha, M. Kumar, and R. Saptharishi, *Sharp Beyond-Johnson Proximity Gaps for Reed-Solomon Codes over Prime Fields*, arXiv:2610.08610. *(wrong title; out of alphabetical order in v1)* | P. Harsha, M. Kumar, and R. Saptharishi, *Reed-Solomon Codes at Capacity: Algorithmic List-Decoding and Proximity Gaps*, `arXiv:2610.08610`, October 2026 (placed alphabetically before `Her26a`). |
| `Her26a`, `Her26b` | J. Hertner companion monographs, ORCID `0009-0009-4575-8521`, December 2026. | Retained unchanged. |
| `Jer26` | F. G. Jeronimo, *Deterministic Beyond-Johnson List Decoding of Arbitrary Prime-Field Reed-Solomon Codes*, arXiv:2609.05870. *(wrong title)* | F. G. Jeronimo, *Algorithmic List Decoding at Capacity and Optimal Proximity Gaps for Reed-Solomon Codes*, `arXiv:2609.05870`, September 2026. |
| `Kat88`, `Kat90` | N. M. Katz, Ann. Math. Stud. 116 (1988) and 124 (1990). *(verified)* | Unchanged (verified). |
| `Kop15` | *(missing in v1)* | Added S. Kopparty, *List-Decoding Multiplicity Codes*, Theory of Computing 11 (2015), Art. 5, 149 to 182. |
| `KMS17` | E. Kowalski, P. Michel, and W. Sawin, Ann. of Math. 186 (2017), 413 to 500 (`arXiv:1511.01636`). *(missing issue no.)* | Added `no. 2` (verified). |
| `Vaa85` | J. D. Vaaler, Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183 to 216. *(missing issue no.)* | Added `no. 2` (verified). |
| `Zhu26` | **Z. Zhu**, *Exponential List-Size Counterexamples for Binary-Field Reed-Solomon Codes Beyond the Johnson Radius*, 2026. *(wrong initial, wrong title, missing arXiv ID)* | **M. Zhu**, *Superpolynomial Lists for Reed-Solomon Codes over Binary Extension Fields*, `arXiv:2610.15815`, October 2026. |

---

## 4. Verification Scorecard

- **LaTeX compilation (`tectonic --keep-logs`):** `0` errors, `0` warnings, `0` overfull hboxes, `0` underfull hboxes, `47` pages, `19/19` bibliography entries cited (`0` uncited, `0` missing).
- **Source archive build test (`paper5_v2_hexagon_source.zip`):** Extracted into an empty `/tmp` directory and compiled cleanly with `tectonic`: `0` errors, `0` warnings, `0` overfull/underfull hboxes.
- **PDF metadata and linearization (`qpdf` + `pdfinfo`):** Blank `/Info` and no XMP metadata stream (`Custom Metadata: no`, `Metadata Stream: no`, `Optimized: yes`, `571,384` bytes, `47` pages).
- **Hygiene:** `0` Unicode em/en dashes (`U+2014`, `U+2013`), `0` LaTeX em dashes (`---`), `0` local machine paths or internal tags.
- **150-DPI visual QA (`pdftoppm -png -r 150`):** All `47/47` pages inspected directly; Figure 1 bottom boxes matched to identical height (`5.30cm`) with razor-horizontal dashed arrow, Figure 2 callout cleanly spaced, Section 7.1 cleanly balanced on Page 46 with zero spillover page, References strictly alphabetical on Page 47.
- **Python 3 verification (`python3 -W error scripts/verify_paper5_pure_math.py`):** **20/20 check groups PASSED** in `9.82s` (`0` warnings, `0` failures; includes new Check 19 for Theorems 2.1, 2.2, and 2.4 and new Check 20 for Theorem 6.5).
- **Lean 4 certificates (`Lean 4.37.1`, backward-compatible with `v4.36.0`):**
  - `lean4/Paper5_ToricBKK_Cert.lean`: EXIT `0`, 4/4 theorems report `does not depend on any axioms`.
  - `lean4/Paper5_Binary6399_Ore_Cert.lean`: EXIT `0`, 8/8 theorems verified (`0` custom axioms; exact `#print axioms` output reported verbatim in Section 7.1).

---

## 5. Artifact Paths and SHA-256 Checksums

All v2 artifacts are synchronized in this repository:

| Artifact | SHA-256 |
|---|---|
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.tex` | `25f45139dad8fbcb1c9bea2d5468515ac108663b852a91b6425ae670b082a4b4` |
| `paper/Hertner_2026_Where_The_Walls_Give_Way_Post_Johnson_Geometry.pdf` | `f1b235f6f6d0b23f70e060550cbde39578e5763a2f3eb3edecf92c2eb1e1f4b1` |
| `scripts/verify_paper5_pure_math.py` | `ef6bb85ae8ad0ade161c467734fd25e4641d6df1e24d1eb3bb0ccae21b3fe55a` |
| `lean4/Paper5_ToricBKK_Cert.lean` | `ff77b2a1ac91670a0ef8c23d54b743245764fc981accd6e091188e69ae7d245c` |
| `lean4/Paper5_Binary6399_Ore_Cert.lean` | `11fb82d3be22dd1de57eef0bf9740a5e79bda977a2d72dcf7ca19ad4eb9a52ff` |
