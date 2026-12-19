# Single-crystal selection and the Wulff shape for the planar Lennard–Jones potential

**Jiangjie Qiu · Yijun Li · Wentao Li · Honghao Chen**<br>
Department of Chemical Engineering, Tsinghua University · 15 December 2026 · Candidate computer-assisted proof

[Paper · 87 pages](Planar-LJ-Crystallization.pdf) · [LaTeX](source/main.tex) · [Reproduce](docs/README.md) · [Lean proofs](lean/README.md) · [Cite](CITATION.cff) · [Verification guide](supplement/README.md) · [Zenodo series](https://doi.org/10.5281/zenodo.25234850)

[Research notes](research/README.md) · [Experiments](experiments/README.md) · [Verification scope](docs/README.md) · [中文审读](research/Review.zh-CN.md) · [Verification record](research/verification/README.md)

**19 December 2026 update** · [Independent revision · 141 pages](strict/output/pdf/Planar-LJ-Strict.pdf) · [Finite configurations · 18 pages](strict/output/pdf/Finite-Certificates.pdf) · [复算说明](strict/README.md) · [证明索引](strict/PROOFS.md)

The original paper above is unchanged. The independent revision gives the optimal geometric charge for two orientations and bounds the cost of a prescribed orientation distribution. The companion study certifies local stationary configurations. Independent review of the candidate proof remains open. Lean covers selected steps.

**Separate preprint by Jiangjie Qiu** · [Sharp orientation costs for planar crystals](research/sharp/output/pdf/Sharp-Orientations.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25407623) · [中文导读](research/sharp/README.md) · [Reproduction guide](research/sharp/REPRODUCE.md)

The preprint obtains the sharp uniform coefficient $1/12$ for sixfold symmetry and arbitrarily many orientations. It includes a conditional application to the [version 3 particle estimates](https://doi.org/10.5281/zenodo.25403983). Independent review is pending.

In the original manuscript, [Appendix H](source/main.tex#L3360-L3406) gives $M<1.4358$. Under the hypotheses of (35), the saving at the surface is at most $35T/288$, leaving an energy gap of at least $13T/288$ in units of $\sqrt N$. The diagram uses blocks of $T/24$ for scale.

**Rotate a whole crystal by 30°. Its energy stays exactly the same. What if only one grain has that orientation?**

![Two triangular grains with a 30° mismatch across a dashed interface, compared with two neighbourhoods sharing one orientation.](docs/figures/orientations.svg)

Each circled atom has six neighbours in a regular hexagon. On the left, the hexagons differ by 30°. On the right, one orientation fits both. Choosing a fresh orientation at every atom gives a perfect local fit in either picture. [Choosing once for the sample](source/main.tex#L193-L226) distinguishes them.

Why should a free ground state pass this second test? The proposed answer is that **the cost of changing orientation inside the crystal exceeds the largest saving on the outer surface**. The crystal remains free to rotate as a whole.

> **What has been checked?** The numerical certificates have been regenerated and their terminal sign tests recomputed. The [Lean project](lean/README.md) verifies selected lemmas and conditional steps. Theorem 1 remains a candidate proof. The gluing of translated lattices in §5 and the evolution of polygonal fronts in §§6–7 particularly merit independent review. All diagrams are schematic.

## Why the bulk energy cannot decide

Place $N$ atoms anywhere in the plane, with no container or prescribed lattice. Every pair interacts, however far apart. In the original length units, the potential and the minimum total energy are

```math
v(r)=r^{-12}-2r^{-6}, \qquad
F_N=\min_{y_1,\ldots,y_N\in\mathbb{R}^2}
\sum_{i<j}v(|y_i-y_j|).
```

The first term repels atoms at short distances. The second attracts them at longer distances. Every pair distance within a grain survives a rotation. The two grains therefore have the same bulk energy per atom $e_\ast$. What matters is how they meet and which facets they can expose on the outside.

For a compact planar sample at fixed density, a boundary crossing the sample and its exterior can both have length of order $\sqrt N$. Dividing the energy by $N$ loses this competition. We subtract the bulk term $Ne_\ast$ and study the remainder in units of $\sqrt N$.

## Can a better outer surface pay for a grain boundary?

A triangular lattice repeats after a 60° rotation. The label $z=e^{6\mathrm i\theta}$ records this symmetry. The two views on the left have labels $+1$ and $-1$. Let $T$ be the total variation of this label **inside** the limiting solid. In this example, a straight interface of rescaled length $\ell$ contributes $2\ell$.

The key is to use **the same $T$** for both effects. For $T \gt 0$, count in blocks of $T/24$.

![Interior cost of at least four blocks compared with an exterior saving of less than three blocks. Each block represents T divided by 24.](docs/figures/margin.svg)

- **At least four blocks inside.** The [atomic estimates](source/main.tex#L666-L712) give a cost of at least $T/6$.
- **Less than three blocks saved outside.** The [polycrystalline isoperimetric inequality](source/main.tex#L978-L1001) bounds the saving by $c_6 M T$. Matching sectors of equal area gives $c_6$, which [Appendix H](source/main.tex#L3404-L3406) bounds by $84641/10^6$. The relaxed Wulff body has circumradius $M \lt 7179/5000$. Hence $c_6 M \lt 35/288 \lt 1/8$.
- **At least one block left.** For bounded rescaled support and sixfold labels converging in $L^1$, [equation (35)](source/main.tex#L1520-L1583) gives the following lower bound on the energy gap above the free minimum.

```math
\liminf_{N\to\infty}\frac{E(X_N)-F_N}{\sqrt N}
\ge \left(\frac16-c_6M\right)T\ge\frac{13T}{288}.
```

Return to the 30° interface and give it rescaled length one. It contributes 2 to $T$. Even after allowing exterior relaxation, the normalized gap has lower limit at least **1/12**. This bound concerns the entire sample. The microscopic grain-boundary tension remains unknown.

## What if the grains separate?

With vacuum between them, there is no common interface and $T$ can be zero. Each grain now needs its own exterior. In the plane, the least surface energy at fixed orientation scales as the square root of area.

Let $\sigma$ be the surface cost of one optimal crystal of the full area. Two separated crystals of equal area cost at least $2\sigma/\sqrt{2}=\sqrt{2}\sigma$. More generally, $\sqrt{a}+\sqrt{c} \gt \sqrt{a+c}$ for any two positive areas. This is why the [equality argument](source/main.tex#L1456-L1476) needs a second step even after the interior variation has vanished.

## One orientation fixes the rotation of the shape

With a common orientation, the same directional surface energy applies everywhere on the boundary. The **Wulff shape** minimizes that energy at fixed area. Since surface atoms can rearrange, the relevant energy is the *relaxed* one.

[Theorem 1](source/main.tex#L171-L190) predicts that after dividing lengths by $\sqrt N$ in lattice units, the entire point set approaches a translated and rotated copy of the relaxed Wulff body $W$ scaled to area $b=\sqrt{3}/2$. The rotation agrees with the crystal orientation. The cost of that shape gives the next term in the minimum energy.

```math
F_N=Ne_\ast+\sigma\sqrt N+o(\sqrt N),
\qquad \sigma=2\sqrt{b\,|W|}.
```

This ties three questions together. The strict margin selects one orientation. Equality determines the shape. The surface cost of that shape gives the coefficient.

<details>
<summary>How the comparison works and what could carry over to other models</summary>

For the limiting solid $\Omega$, write $P$ for the exterior energy. On the convergent sequences of §8.2, [equation (34)](source/main.tex#L1433-L1454) combines the atomic and geometric estimates.

```math
\liminf_{N\to\infty}\frac{E(X_N)-Ne_\ast}{\sqrt N}
 \ge P+\frac{T}{6}
 \ge 2\sqrt{|W|\cdot|\Omega|}+\frac{13T}{288}.
```

The [matching upper bound](source/main.tex#L964-L976) forces $T=0$ for a minimizing limit of area $b$. A split by orientation rules out coexistence across vacuum. A [separate argument](source/main.tex#L1477-L1518) excludes even one atom a macroscopic distance away. When the interface stays deep inside the solid, the [depth-weighted estimate](source/main.tex#L1520-L1539) gives a further positive term.

[Appendix G.1](source/main.tex#L3015-L3079) defines $\kappa_c(W)$ as the greatest exterior saving per unit of interior variation. To use this criterion in another model one needs an interior cost coefficient above $\kappa_c(W)$, compactness and matching energy bounds. For planar convex bodies with sixfold symmetry, the manuscript places the optimal **universal** constant in a short interval.

```math
\frac1{12}\le \sup_W\frac{\kappa_c(W)}{M(W)}
\le c_6=\frac{\sqrt{1/4+(\pi/3-\sqrt3/2)^2}}{2\pi}<\frac{1.016}{12}.
```

The lower test changes the orientation of a small triangular cap at a corner of a regular hexagon. The [separate geometric preprint](research/sharp/README.md) proves the matching upper bound $1/12$ by varying the boundary parameter.

</details>

## How much freedom remains?

A common orientation allows local translations, defects and surface motion. For instance, moving the outermost layer can reduce the energy while preserving the interior orientation.

![A frozen triangular lattice and the same interior with the outer row moved outward. The arrows exaggerate the displacement.](docs/figures/surface.svg)

The open circles mark the original sites. The trial moves a layer by $3/800$ of a lattice spacing. Its depth depends on the direction of the face. If $F_N^{\mathrm{fr}}$ denotes the minimum on one ideal triangular lattice at optimal spacing, [equation (E8)](source/main.tex#L2496-L2516) gives

```math
\liminf_{N\to\infty}\frac{F_N^{\mathrm{fr}}-F_N}{\sqrt N}>\frac{3}{1000}.
```

A [finite comparison for each fixed convex polygon of area $b$](source/main.tex#L2496-L2508) uses exactly $N$ atoms at any lattice translation, with a bounded error depending on the polygon. This makes it possible to review the gap independently of the selection theorem. It uses [a trial displacement](source/main.tex#L2281-L2398) and [the frozen expansion](source/main.tex#L2400-L2480). For the frozen problem the claimed remainder after the surface term is $O(1)$ and the Hausdorff error after rescaling is $O(N^{-1/4})$. These two rates apply to the lattice-constrained problem.

<details>
<summary>What if only the proportions of the orientations are known?</summary>

Suppose half the atoms see each orientation from the first picture. The grains may touch, split or separate. [Proposition G.3](source/main.tex#L3146-L3185) bounds the infimum of the lower limit of the normalized gap between $5\sigma(\sqrt{2}-1)/161$ and $\sigma(\sqrt{2}-1)$. The upper bound is the cost of separating the two grains.

For positive limiting fractions $p_i$ in finitely many distinct orientations, let $r$ be the least chord distance between their sixfold labels. Write $\mathcal I$ for the infimum over sequences realizing these fractions. With $L=\sum_i\sqrt{p_i}-1$ the bounds are

```math
\frac{5r}{352-15r}\sigma L\le\mathcal I\le\sigma L.
```

For two fixed distinct orientations, take the particle limit first and then let the minority fraction $p$ tend to zero. Both bounds have order $\sqrt p$.

</details>

## How large a neighbourhood still looks crystalline?

For each atom, compare the configuration in a disc of radius $R$ with an ideal lattice through that atom. Use the best rotation for this disc. Let $d_R(x)$ be the largest distance to a match in either direction, allowing a partner just outside the disc. Write $g_N=E(X)-F_N$. [Corollary F.4a](source/main.tex#L2858-L2889) gives a finite bound for every configuration and every $R\ge 1$.

```math
\sum_{x\in X}\min\{1,d_R(x)^2\}
 \le C R^2\big[\sqrt N+\log(2R)g_N\big].
```

For a tolerance $0<\eta\le1$, dividing the right side by $\eta^2$ bounds the number of failed windows. The bound uses the defect estimate in §2 and the local force analysis in Appendices D and F. It can be checked without Theorem 1. The [perturbed patches](source/main.tex#L2891-L2929) explain the logarithm. At $R=L N^{1/4}$, the first term is already of order $N$. [Theorem F.4](source/main.tex#L2782-L2856) also uses decay of interior defects to reach this scale.

## Reading guide

| Question | Manuscript |
| --- | --- |
| Where does a local fit fall short? | [Two tests in §1.3](source/main.tex#L193-L226) and [rooted configurations in G.2](source/main.tex#L3081-L3125) |
| Can a long Delaunay edge spoil the window estimate? | [§3.2](source/main.tex#L508-L532) counts marked vertices. It includes a counterexample to excluding tubes around all segments. |
| How is exterior energy retained in the lower bound? | [Interior localization](source/main.tex#L540-L718), [joining translated lattices](source/main.tex#L756-L860) and [recovery](source/main.tex#L862-L976) |
| How does geometry limit the saving? | [Sector comparison](source/main.tex#L978-L1171), [propagation and changes of topology](source/main.tex#L1173-L1364) and [BV extension](source/main.tex#L1370-L1431) |
| How do small energy gaps affect a sample? | [§9](source/main.tex#L1586-L1662) and [Theorems F.3–F.4](source/main.tex#L2710-L2856) distinguish mass, outliers and growing windows. |
| Does one orientation give a common lattice translation? | [Proposition F.5 in §F.7](source/main.tex#L2931-L3010) constructs near-minimizers for which a single translated lattice fails. The corresponding question for exact minimizers remains open. |
| Which arguments are independent? | [Verification and proof dependencies](source/main.tex#L3408-L3435) |

[Colbrook](https://doi.org/10.5281/zenodo.23835694) gives the bulk energy. [He](https://doi.org/10.5281/zenodo.24958981) identifies complete triangular lattices in the microscopic limit, allowing mixtures. [Yue](https://github.com/steinlong/Mathematics/blob/edf4029102f28330210392f4474f38d8cedbcf5f/Planar-Lennard-Jones/Crystallization_for_the_Planar_Lennard_Jones_Potential.tex#L1898-L1931) obtains quantitative local order, the frozen coefficient and strict surface relaxation and asks about common orientation, the free surface coefficient and the limiting shape.

## A second bound for orientation selection

The [alternative triangle argument](research/Flux-Budget.pdf) checks a smaller positive orientation gap by two exact reconstructions of 14,610 Bernstein coefficients. It retains the geometric hypotheses of the main paper. Formula (34) still uses the stronger margin $13/288$. The [free-cluster experiments](experiments/README.md) describe local minimization and its limits.

The [18 December draft](research/Two-Orientations.pdf) proposes the sharp universal factor $1/12$ for at most three solid orientations, including junctions. For two labels it also gives the optimal charge at each angle. At a mismatch of 30° the resulting mixture factor is greater than $21/400$ under the manuscript’s particle estimates. For arbitrary BV fields, [Section 11 of the subsequent preprint](research/sharp/output/pdf/Sharp-Orientations.pdf#page=16) obtains a gap of at least $0.05354739\,T$ under the revised particle hypotheses.

The [experiment replay](research/verification/README.md#cluster-replay-discrepancy) found nine random starts with different final energies. The lowest candidate energies agreed at all 14 sizes. The finite proof certificates were reproduced separately.

The [research notes](research/README.md) are separate drafts for review. Run `python verify.py --full` for the finite checks and `python verify.py --lean` for the Lean checks, including the supplementary lemmas.

## Reproduce the finite calculations

Use Python 3.12 with assertions enabled, Node.js 24 and the versions in [requirements.txt](requirements.txt). On Windows use the Python launcher or a Python 3.12 environment. Check the release manifest before running the programs. Verify LF line endings when transferring the files.

```sh
python verify.py
python -m pip install -r requirements.txt
python verify.py --full
```

On macOS the equivalent checksum command is `shasum -a 256 -c SHA256SUMS.txt`. The Python runner works from any directory, creates the two fresh records in a temporary directory, compares their bytes with the supplied records, and aborts on a failed command. [Detailed instructions](calculations/README.txt) also list each command separately.

| Part | Main files | Verification |
| --- | --- | --- |
| A.1–A.6 | [Generator](calculations/shifted.py) and [audit](calculations/audit.py) | Regeneration at 224 and 320 bits, contact covers, tail records, error formulas and release identity |
| A.1–A.4 | [Finite block](calculations/finite_check.py) | Reconstructs Laurent coefficients and solves the coupled system at 384 bits |
| A.5–A.6 | [Terminal intervals](calculations/leaf_check.py) | Uses the second solution to check all 2,129 terminal intervals in each record, both tails and the origin |
| Regression tests | [Tests](calculations/test_audit.py) | 40 numerical or structural mutations per precision before digest checks, plus two identity tests |
| B and C | [Packing](calculations/packing_check.py) and [triangle inequality](calculations/flux.py) | Closest-pair bound and 11,723 terminal boxes for the triangle estimate |
| 5–6, E and G | [Geometric constants](calculations/bounds.py) and [trial displacement](calculations/verify_surface_bound.py) | Exact rational checks, including the coefficients for orientation mixtures |
| Cross-check | [JavaScript](calculations/lj_check.js) | Separate integer and fixed-point implementation of the principal numerical bounds |

The generator and both JSON records are unchanged from [e01602b45c56](https://github.com/Knitua/LJ-Crystallization/tree/e01602b45c5613d33670c6629b4d46332fa258d4). This project extends the audit and tests in [029d9045a127](https://github.com/Knitua/LJ-Crystallization/tree/029d9045a127b10d1a1a6df13efe64b328936603). Its exact script versions are identified by the [ancillary manifest](calculations/SHA256SUMS.txt), whose SHA-256 digest appears in the manuscript. The two Git links identify earlier snapshots.

Both sign computations use Arb. A tolerance of $10^{-30}$ checks consistency of reported numerical estimates. The sign tests use rigorous intervals. The finite checks leave the passage to an infinite system, localization, gluing, the geometric inequality and limiting arguments to mathematical review.

The [Lean guide](lean/README.md) covers two projects using Lean 4.24.0. The window project checks 215 named results. The [real-variable project](lean/RealProofs/README.md) checks 1,145, including conditional implications. Its reduction of the main theorem still requires a comparison kernel, recovery on polygons and limiting profiles.

## Typesetting and diagrams

Run `python source/build.py` with XeLaTeX and PyMuPDF installed. The script runs XeLaTeX three times and saves the result as `build/Planar-LJ-Crystallization.pdf`. The archived PDF stays at the repository root. The [Unicode mapping step](docs/math_text.py) checks that adding font maps preserves the content streams and page renderings. Use the TeX source for exact formulas. Embedded timestamps can change on rebuilding.

The README figures are explanatory schematics. Run `python docs/figures.py` to regenerate the SVGs from [their geometric construction](docs/figures.py) with the Python standard library.

## Use of large language models (LLMs)

OpenAI Codex also assisted with the 17 December research note, computational checks, Lean extensions and release documentation.

OpenAI Codex assisted with drafting, typesetting, mathematical derivations and verification code, including the sector and depth bounds, frozen-lattice argument, window estimates, stability examples and Lean checks. The full proof requires independent review.

## Citation and license

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25234850) · [BibTeX](docs/citation.bib). The concept DOI follows the preprint across versions. Use the version DOI for a particular deposit and the commit for the exact code and supplement.

Copyright 2026 Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen.

All original material in this repository, including the manuscript, LaTeX source, figures, verification programs, tests, certificates and documentation, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for the terms. Please credit the authors, link to the license and indicate changes. For attribution, cite the title and authors above and identify the archive used. Third-party dependencies retain their own licenses. Earlier releases retain the terms under which they were distributed.

## Other papers in this project

[AB-Annihilation](https://github.com/sunyrain/AB-Annihilation) · [Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange)
