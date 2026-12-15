# Single-crystal selection and the Wulff shape for the planar Lennard–Jones potential

Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen<br>
Department of Chemical Engineering, Tsinghua University, Beijing

**Research preprint · Candidate computer-assisted proof · Revision 2.3 · 15 December 2026**

[简体中文](README.zh-CN.md) · [Manuscript (73 pages)](Planar_LJ.pdf) · [LaTeX source](main.tex) · [Verification log](verification-log.txt) · [Reproduction instructions](anc/README.txt) · [CC BY 4.0](LICENSE)

**Rotate a whole crystal by 30°. Its energy stays exactly the same. What if only one grain has that orientation?**

![Two triangular grains with a 30° mismatch across a dashed interface, compared with two neighbourhoods sharing one orientation.](docs/figures/orientations.svg)

Each circled atom has six neighbours in a regular hexagon. On the left, the hexagons differ by 30°. On the right, one orientation fits both. Choosing a fresh orientation at every atom gives a perfect local fit in either picture. [Choosing once for the sample](main.tex#L186-L219) distinguishes them.

Why should a free ground state pass this second test? The proposed answer is that **the cost of changing orientation inside the crystal exceeds the largest saving on the outer surface**. The crystal remains free to rotate as a whole.

> **Proof status.** The programs check finite estimates. The surface construction in §5 and the geometric argument in §§6–7 still need independent mathematical review. The diagrams are schematic.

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

The key is to use **the same $T$** for both effects. For $T \gt 0$, count in blocks of $T/150$.

![Interior cost of at least 25 blocks and possible surface saving of less than 22 blocks. Each block represents T divided by 150.](docs/figures/margin.svg)

- **Interior cost.** The bond estimates give at least $T/6$, or 25 blocks.
- **Exterior saving.** The [polycrystalline isoperimetric inequality](main.tex#L922-L932) bounds the saving by $MT/10$. Here $M \lt 22/15$ is the circumradius of the relaxed Wulff body. The saving is less than 22 blocks.
- **Net cost.** At least three blocks remain. Under the hypotheses of [equation (35)](main.tex#L1353-L1380), the energy $E(X_N)$ of the entire sample satisfies

```math
\liminf_{N\to\infty}\frac{E(X_N)-F_N}{\sqrt N}\ge \frac{T}{50}.
```

Return to the 30° interface and give it rescaled length one. Its contribution to $T$ is 2. Even after accounting for the best possible surface saving, the normalized gap above the free minimum has a lower limit of at least **0.04**. This bound concerns the whole sample. The microscopic grain-boundary tension remains unknown.

## What if the grains separate?

With vacuum between them, there is no common interface and $T$ can be zero. Each grain now needs its own exterior. In the plane, the least surface energy at fixed orientation scales as the square root of area.

Let $\sigma$ be the surface cost of one optimal crystal of the full area. Two separated crystals of equal area cost at least $2\sigma/\sqrt{2}=\sqrt{2}\sigma$. More generally, $\sqrt{a}+\sqrt{c} \gt \sqrt{a+c}$ for any two positive areas. This is why the [equality argument](main.tex#L1324-L1344) needs a second step even after the interior variation has vanished.

## One orientation fixes the rotation of the shape

With a common orientation, the same directional surface energy applies everywhere on the boundary. The **Wulff shape** minimizes that energy at fixed area. Since surface atoms can rearrange, the relevant energy is the *relaxed* one.

[Theorem 1](main.tex#L164-L183) predicts that after dividing lengths by $\sqrt N$ in lattice units, the entire point set approaches a translated and rotated copy of the relaxed Wulff body $W$ scaled to area $b=\sqrt{3}/2$. The rotation agrees with the crystal orientation. The cost of that shape gives the next term in the minimum energy.

```math
F_N=Ne_\ast+\sigma\sqrt N+o(\sqrt N),
\qquad \sigma=2\sqrt{b\,|W|}.
```

This ties three questions together. The strict margin selects one orientation. Equality determines the shape. The surface cost of that shape gives the coefficient.

<details>
<summary>How the comparison works and what could carry over to other models</summary>

For the limiting solid $\Omega$, write $P$ for the exterior energy. On the convergent sequences of §8.2, [equation (34)](main.tex#L1301-L1323) combines the atomic and geometric estimates,

$\displaystyle \liminf_{N\to\infty}\frac{E(X_N)-Ne_\ast}{\sqrt N} \ge P+\frac{T}{6} \ge 2\sqrt{|W|\cdot|\Omega|}+\frac{T}{50}.$

The [matching upper bound](main.tex#L906-L910) forces $T=0$ for a minimizing limit of area $b$. A split by orientation rules out coexistence across vacuum. A separate argument in §8.4 excludes even a single atom a macroscopic distance away.

[Appendix G.1](main.tex#L2643-L2672) defines $\kappa_c(W)$ as the greatest possible exterior saving per unit of interior variation. Here the argument needs only $\kappa_c(W)\le M/10 \lt 1/6$. Applying the criterion to another particle model also requires compactness and matching energy bounds.

</details>

## How much freedom remains?

A common orientation allows local translations, defects and surface motion. For instance, moving the outermost layer can reduce the energy while preserving the interior orientation.

![A frozen triangular lattice and the same interior with the outer row moved outward. The arrows exaggerate the displacement.](docs/figures/surface.svg)

The open circles mark the original sites. The arrows exaggerate a trial displacement of 0.003 lattice spacings. If $F_N^{\mathrm{fr}}$ is the minimum when every atom must lie on one ideal lattice at optimal spacing, [the trial estimate (E8)](main.tex#L2222-L2232) gives

```math
\liminf_{N\to\infty}\frac{F_N^{\mathrm{fr}}-F_N}{\sqrt N}>\frac{1}{500}.
```

This estimate can be checked independently of the selection theorem. Retaining the nearest-neighbour projection weights in [Appendix E.2](main.tex#L2062-L2152) improved the guaranteed bound from 0.0016 to 0.002. The optimal gain and the exact relaxed contour remain unknown.

<details>
<summary>What if only the proportions of the two orientations are known?</summary>

Suppose half the atoms see each orientation from the first picture. There may be one long interface, several short ones or separated clusters. Even with the geometry left free, [Proposition G.3](main.tex#L2739-L2779) bounds the least possible lower limit of the normalized gap between $\sigma(\sqrt{2}-1)/66$ and $\sigma(\sqrt{2}-1)$. The upper bound is precisely the price of separating the two equal grains.

For positive limiting particle fractions $p_i$ in finitely many distinct orientations, let $r$ be the minimum chord distance between their sixfold labels. Write $\mathcal I$ for the infimum of the lower limit of $(E(X_N)-F_N)/\sqrt N$ over sequences realizing the fractions. With $L=\sum_i\sqrt{p_i}-1$, the bounds are

$\displaystyle \frac{3r}{440-22r}\sigma L\le\mathcal I\le\sigma L.$

For two fixed distinct orientations, take the particle limit first and then let the minority fraction $p$ tend to zero. Both bounds have order $\sqrt p$.

</details>

## Reading guide

| Question | Where to look in the manuscript |
| --- | --- |
| What changes when one orientation must fit the whole sample on average? | §1.3, p. 4, and (G4)–(G5), p. 64 |
| How do the two costs become comparable? | §1.4, p. 5, the interior estimate (14), p. 15, and the surface construction, pp. 16–21 |
| How does geometry limit the saving? | Theorem 7 and its proof, pp. 22–29, and the extension to general fields, pp. 29–31 |
| Where is the 30° example resolved? | Equations (34)–(35) and the two cases, pp. 31–32 |
| What survives for near-minimizers? | §9, pp. 33–34, and Appendices D and F, including the translation example on pp. 61–62 |
| What does this imply for interparticle distances and orientation distributions? | (G6a), p. 66, and Proposition G.3 and Corollary G.3a, pp. 66–69 |
| Which checks are numerical? | Acknowledgements and verification, p. 72 |

[Colbrook](https://doi.org/10.5281/zenodo.23835694) gives the bulk energy. [He](https://doi.org/10.5281/zenodo.24958981) identifies complete triangular lattices in the microscopic limit, allowing mixtures. [Yue](https://github.com/steinlong/Mathematics/blob/edf4029102f28330210392f4474f38d8cedbcf5f/Planar-Lennard-Jones/Crystallization_for_the_Planar_Lennard_Jones_Potential.tex#L1891-L1924) proves quantitative local order and strict surface relaxation and asks about common orientation, the free surface coefficient and the limiting shape.

## Reproduce the finite calculations

Manuscript revision 2.3 uses verification bundle 2.2. Use Python 3.12 with assertions enabled, Node.js 24 and the versions in [requirements.txt](requirements.txt). On Windows use the Python launcher or a Python 3.12 environment. Check the release manifest before running the programs. Verify LF line endings when transferring the files.

```sh
sha256sum -c SHA256SUMS.txt
python -m pip install -r requirements.txt
python anc/reproduce.py
```

On macOS the equivalent checksum command is `shasum -a 256 -c SHA256SUMS.txt`. The Python runner works from any directory, creates the two fresh records in a temporary directory, compares their bytes with the supplied records, and aborts on a failed command. [Detailed instructions](anc/README.txt) also list each command separately.

| Part | Main files | Verification |
| --- | --- | --- |
| A.1–A.6 | [Generator](anc/shifted.py) and [audit](anc/audit.py) | Regeneration at 224 and 320 bits, contact covers, tail records, error formulas and release identity |
| A.1–A.4 | [Finite block](anc/finite_check.py) | Reconstructs Laurent coefficients and solves the coupled system at 384 bits |
| Regression tests | [Tests](anc/test_audit.py) | 64 structural or numerical faults and two additional record identity tests |
| B and C | [Packing](anc/packing_check.py) and [triangle inequality](anc/flux.py) | Closest-pair bound and circulation estimates |
| 5–6, E and G | [Geometric constants](anc/bounds.py) and [trial displacement](anc/verify_surface_bound.py) | Exact rational checks, including the coefficients for orientation mixtures |
| Cross-check | [JavaScript](anc/lj_check.js) | Separate integer and fixed-point implementation of the principal numerical bounds |

The generator and both JSON records are unchanged from [e01602b45c56](https://github.com/Knitua/LJ-Crystallization/tree/e01602b45c5613d33670c6629b4d46332fa258d4). This revision extends the audit and tests in [029d9045a127](https://github.com/Knitua/LJ-Crystallization/tree/029d9045a127b10d1a1a6df13efe64b328936603). Its exact script versions are identified by the [ancillary manifest](anc/SHA256SUMS.txt), whose SHA-256 digest appears in the manuscript. The two Git links identify earlier snapshots.

The audit alone does not recompute each Taylor leaf. The full run includes regeneration. None of the programs verifies the mathematical passage from the finite estimates to the infinite interpolation system, the localization of energy, the surface gluing construction, the geometric inequality or the limiting selection results. Those arguments require separate mathematical review.

## Typesetting and diagrams

Run the following command three times in a separate copy to stabilize references and the contents. The file includes the TikZ figures and bibliography. No shell escape is required.

```sh
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=Planar_LJ main.tex
```

Building a PDF may change embedded timestamps and its checksum. The release checksums refer to the files as distributed.

The README figures are explanatory schematics. Run `python docs/draw_figures.py` to regenerate the English and Chinese SVGs from [their geometric construction](docs/draw_figures.py) with the Python standard library.

## License

Copyright 2026 Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen.

All original material in this revision, including the manuscript, LaTeX source, figures, verification programs, tests, certificates and documentation, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for the terms. Please credit the authors, link to the license and indicate changes. For attribution, cite the title and authors above and the [version used](https://github.com/sunyrain/Planar-LJ-Crystallization/commits/main/). Third-party dependencies retain their own licenses. Earlier releases retain the terms under which they were distributed.
