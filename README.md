# Single-crystal selection and the Wulff shape for the planar Lennard–Jones potential

Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen  
Department of Chemical Engineering, Tsinghua University, Beijing

Revised research preprint · 15 December 2026 · Verification materials 2.0

[Manuscript](Planar_LJ.pdf) · [LaTeX](main.tex) · [Verification log](verification-log.txt) · [Instructions](anc/README.txt)

This manuscript proposes a computer-assisted proof for free ground states of the untruncated 12–6 interaction in the plane. Single-crystal selection means one limiting orientation and the corresponding Wulff shape. Recentered local fits may have different translations. The trial in Appendix E gives a lower bound of 0.0016 on the limiting lower normalized energy gain from surface relaxation. The exact optimal gain remains unknown.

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
| 5–6 and E | [Geometric constants](anc/bounds.py) and [trial displacement](anc/verify_surface_bound.py) | Exact rational implications of the stated analytic bounds |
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

The [license](LICENSE) covers the verification code and documentation as specified there. It excludes the manuscript. See the author and source attribution above.
