# Single-crystal selection and the Wulff shape for the planar Lennard–Jones potential

Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen  
Department of Chemical Engineering, Tsinghua University, Beijing

**Research preprint · Candidate computer-assisted proof · Revision 2.1 · 15 December 2026**

[Read the manuscript](Planar_LJ.pdf) · [LaTeX source](main.tex) · [Verification log](verification-log.txt) · [Reproduction instructions](anc/README.txt) · [CC BY 4.0](LICENSE)

This preprint studies free ground states of the untruncated planar 12–6 Lennard–Jones interaction. It proposes a common orientation for the limiting crystal, a relaxed Wulff shape with that rotation, and a second-order expansion of the minimum energy. Local lattice fits can have different translations. The analytic and geometric arguments still require independent review.

## What does it cost to mix orientations?

[Colbrook](https://doi.org/10.5281/zenodo.23835694) gives the bulk energy. [He](https://doi.org/10.5281/zenodo.24958981) identifies complete triangular lattices in the microscopic limit, allowing mixtures. [Yue](https://github.com/steinlong/Mathematics/blob/edf4029102f28330210392f4474f38d8cedbcf5f/Planar-Lennard-Jones/Crystallization_for_the_Planar_Lennard_Jones_Potential.tex#L1891-L1924) proves quantitative local order and strict surface relaxation and asks about common orientation, the free surface coefficient and the limiting shape.

Proposition G.3 considers prescribed limiting particle fractions $p_i$ in finitely many distinct orientations. Let $r$ be the minimum chord distance between their sixfold labels, $\sigma$ the proposed relaxed coefficient and $\mathcal I$ the infimum of the limiting lower energy gap above the free minimum in units of $\sqrt N$. The proposed bounds are

$$
\frac{3r}{440-22r}\,\sigma\left(\sum_i\sqrt{p_i}-1\right)
\le \mathcal I\le
\sigma\left(\sum_i\sqrt{p_i}-1\right).
$$

The lower bound permits arbitrary grain geometry. Separated clusters give the upper bound. For two fixed orientations the cost scales as the square root of the minority fraction after the particle limit. This comparison does not determine an exact grain-boundary tension.

| Question | Where to look in the PDF |
| --- | --- |
| How can the same rotation describe local order and the limiting shape? | Theorem 1 and §1.3, pp. 3–4, with the comparison in (34) |
| How much can a free surface save? | Appendix E, especially (E8), which gives a lower bound of 0.0016 on the normalized gain by a separate trial construction |
| How does the surface coefficient enter the scale-invariant distance inequality? | Appendix G.2, (G6a), p. 60 |
| What if the orientations have a general distribution? | Proposition G.3 and Corollary G.3a, pp. 61–64, including a test using the first neighbour shell |
| Which conclusions depend on the unverified analytic steps? | Acknowledgements and verification, p. 66 |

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

## Typesetting

Run the following command three times in a separate copy to stabilize references and the contents. The file includes the TikZ figures and bibliography. No shell escape is required.

```sh
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=Planar_LJ main.tex
```

Building a PDF may change embedded timestamps and its checksum. The release checksums refer to the files as distributed.

## License

Copyright 2026 Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen.

All original material in this revision, including the manuscript, LaTeX source, figures, verification programs, tests, certificates and documentation, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for the terms. Please credit the authors, link to the license and indicate changes. For attribution, cite the title and authors above and the [version used](https://github.com/sunyrain/Planar-LJ-Crystallization/commits/main/). Third-party dependencies retain their own licenses. Earlier releases retain the terms under which they were distributed.
