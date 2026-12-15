# Single-crystal selection and the Wulff shape for the planar Lennard–Jones potential

Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen<br>
Department of Chemical Engineering, Tsinghua University, Beijing

**Research preprint · Candidate computer-assisted proof · Revision 2.2 · 15 December 2026**

[简体中文](README.zh-CN.md) · [Manuscript (71 pages)](Planar_LJ.pdf) · [LaTeX source](main.tex) · [Verification log](verification-log.txt) · [Reproduction instructions](anc/README.txt) · [CC BY 4.0](LICENSE)

**If two grains are equally good crystals, why should they point the same way?** The proposed proof shows that a change of orientation costs more inside the cluster than it can save on the outer surface. This selects one macroscopic orientation and the corresponding equilibrium shape.

![Two triangular grains with a 30° mismatch across a dashed interface, compared with two neighbourhoods sharing one orientation.](docs/figures/orientations.svg)

Each circled atom has six neighbours in a regular hexagon. On the left, the hexagons differ by 30°. On the right, they agree. The lines show local directions. The outlines are schematic, and the exact relaxed contour remains unknown.

> **Proof status.** The programs check finite estimates. The surface construction in §5 and the geometric argument in §§6–7 still need independent mathematical review.

## What is being minimized?

Place $N$ atoms anywhere in the plane, with no container or prescribed lattice. Every pair interacts, however far apart. In the original length units, the potential and the minimum total energy are

```math
v(r)=r^{-12}-2r^{-6}, \qquad
F_N=\min_{y_1,\ldots,y_N\in\mathbb{R}^2}
\sum_{i<j}v(|y_i-y_j|).
```

The first term repels atoms at short distances. The second attracts them at longer distances. Rotating an entire triangular lattice leaves all pair distances unchanged, so the bulk energy per atom cannot distinguish the two orientations above.

For a compact planar cluster at fixed density, the number of atoms grows like its area. The outer boundary and a grain boundary spanning the sample can both have length of order $\sqrt N$. The question is which effect wins at that scale.

## Why a grain boundary costs energy

A triangular lattice repeats after a 60° rotation. The label $z=e^{6\mathrm i\theta}$ identifies equivalent angles. Let $T$ be its total variation **inside** the limiting solid. It counts changes of orientation and excludes the outer boundary.

For $T \gt 0$, measure energy in blocks of $T/150$ after dividing by $\sqrt N$.

![Interior cost of at least 25 blocks and possible surface saving of less than 22 blocks. Each block represents T divided by 150.](docs/figures/margin.svg)

- **Inside the crystal** the proposed lower bound is $T/6$, or 25 blocks.
- **At the free surface** the largest possible saving is bounded by $MT/10$, where $M \lt 22/15$ is the circumradius of the relaxed Wulff body. This is less than 22 blocks.
- **At least three blocks remain.** The net cost is at least $3T/150=T/50$.

Write $E(X_N)$ for the energy of an arrangement of $N$ atoms. Its gap above the free minimum is $E(X_N)-F_N$. For sequences with bounded rescaled support and converging orientation labels, [equation (35)](main.tex#L1295-L1310) gives

```math
\liminf_{N\to\infty}\frac{E(X_N)-F_N}{\sqrt N}\ge \frac{T}{50}.
```

For example, the two grains in the first figure differ by 30°. A straight interface of rescaled length one between them contributes 2 to $T$. The normalized gap then has a lower limit of at least **0.04**. This bound concerns the whole sample, including surface relaxation.

<details>
<summary>How the two estimates fit together · equations (21), (34) and (35)</summary>

Let $e_\ast$ be the optimal triangular-lattice energy per atom, $\Omega$ the limiting solid and $P$ its exterior energy. Write $W$ for the relaxed Wulff body. Along the convergent sequences of §8.2 the proposed comparison is

$\displaystyle \liminf_{N\to\infty}\frac{E(X_N)-Ne_\ast}{\sqrt N} \ge P+\frac{T}{6} \ge 2\sqrt{|W|\cdot|\Omega|}+\frac{T}{50}.$

The single-orientation construction attains the surface benchmark. Thus a minimizing limit has $T=0$. Two pieces separated by vacuum could still have different orientations. For positive areas $a$ and $c$, the inequality $\sqrt{a}+\sqrt{c} \gt \sqrt{a+c}$ rules out equality for such a split.

For a single jump of length $\ell$ and angle $\beta$ between 0° and 30°, the contribution to $T$ is $2\ell\sin(3\beta)$. Here $\ell$ is measured after rescaling lengths by $1/\sqrt N$.

</details>

## What shape does the cluster approach?

The **Wulff body** is the shape that minimizes surface energy at fixed area when that energy depends on the direction of the boundary. Here the surface atoms may rearrange, so the paper uses the *relaxed* surface energy.

[Theorem 1](main.tex#L156-L175) predicts that after distances are divided by $\sqrt N$, the whole set of atoms approaches a translated and rotated copy of this shape, scaled to area $b=\sqrt{3}/2$ in lattice units. The same rotation describes the crystal orientation. With $e_\ast$ denoting the optimal bulk energy per atom, the proposed energy expansion is

```math
F_N=Ne_\ast+\sigma\sqrt N+o(\sqrt N),
\qquad \sigma=2\sqrt{b\,|W|}.
```

## Can atoms move off the ideal lattice?

Yes. A common orientation still allows defects and different local translations. In particular, moving only the outer layer can lower the energy.

![A frozen triangular lattice and the same interior with the outer row moved outward. The arrows exaggerate the displacement.](docs/figures/surface.svg)

The open circles mark the original sites. The arrows exaggerate the trial displacement of 0.003 lattice spacings. Let $F_N^{\mathrm{fr}}$ be the minimum when all atoms must lie on one ideal triangular lattice at optimal spacing. The [trial displacement](main.tex#L1985-L2074) and the polygonal comparison in [equation (E8)](main.tex#L2145-L2155) give

```math
\liminf_{N\to\infty}\frac{F_N^{\mathrm{fr}}-F_N}{\sqrt N}>\frac{1}{500}.
```

Revision 2.2 retains the normal projection weights of the nearest neighbours. This raises the guaranteed lower bound from 0.0016 to 0.002. The trial estimate (E8) is independent of the selection theorem. The optimal gain remains unknown.

## What does it cost to mix orientations?

[Colbrook](https://doi.org/10.5281/zenodo.23835694) gives the bulk energy. [He](https://doi.org/10.5281/zenodo.24958981) identifies complete triangular lattices in the microscopic limit, allowing mixtures. [Yue](https://github.com/steinlong/Mathematics/blob/edf4029102f28330210392f4474f38d8cedbcf5f/Planar-Lennard-Jones/Crystallization_for_the_Planar_Lennard_Jones_Potential.tex#L1891-L1924) proves quantitative local order and strict surface relaxation and asks about common orientation, the free surface coefficient and the limiting shape.

[Proposition G.3](main.tex#L2662-L2694) considers prescribed limiting particle fractions $p_i$ in finitely many distinct orientations. Let $r$ be the minimum chord distance between their sixfold labels, $\sigma$ the proposed relaxed coefficient and $\mathcal I$ the least possible lower limit of $(E(X_N)-F_N)/\sqrt N$ over sequences realizing these fractions. The proposed bounds are

```math
\frac{3r}{440-22r}\,\sigma\left(\sum_i\sqrt{p_i}-1\right)
\le \mathcal I\le
\sigma\left(\sum_i\sqrt{p_i}-1\right).
```

The lower bound permits arbitrary grain geometry. Separated clusters give the upper bound. For two fixed orientations the cost scales as the square root of the minority fraction after the particle limit. This comparison does not determine an exact grain-boundary tension.

## Reading guide

| Question | Where to look in the manuscript |
| --- | --- |
| How is local order different from a common orientation? | Theorem 1 and §1.3, pp. 3–4, and (G4)–(G5), p. 62 |
| Which steps give the strict comparison? | Surface joining in Lemma 6a, pp. 15–18, the upper bound (21), p. 20, Theorem 7 and its proof, pp. 21–28, and (34), p. 30 |
| What do near-minimizers inherit? | §9, pp. 31–32, and Appendices D and F, including the translation example on pp. 59–60 |
| How much can relaxation save by moving a single layer? | (E4a)–(E4b), pp. 48–49, and the independent lower bound (E8), p. 51 |
| How does the argument apply to other surface energies? | The critical coefficient in (G1)–(G3), pp. 61–62 |
| What does the surface coefficient imply for interparticle distances? | Completing the square in (G6a), p. 63 |
| What can one infer from an orientation distribution? | Proposition G.3 and Corollary G.3a, pp. 64–67 |
| Which checks are numerical, and which conclusions rely on analysis? | Acknowledgements and verification, p. 70 |

## Reproduce the finite calculations

Use Python 3.12 with assertions enabled, Node.js 24 and the versions in [requirements.txt](requirements.txt). On Windows use the Python launcher or a Python 3.12 environment. Check the release manifest before running the programs. Verify LF line endings when transferring the files.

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
