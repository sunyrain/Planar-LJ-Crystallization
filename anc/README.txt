Single-crystal selection and the Wulff shape for the planar Lennard-Jones potential
Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen
Finite verification materials, 15 December 2026

Reproduction
============

Use Python 3.12 with assertions enabled, python-flint 0.9.0, NumPy 1.26.4
and Node.js 24 on PATH. From this directory run

    python -m pip install -r ../requirements.txt
    python reproduce.py

The runner checks the ancillary manifest, uses a temporary directory for
fresh outputs, compares both records byte for byte and reruns the audit.
It stops at the first failed command. It leaves the supplied records intact.
For an independent run, unpack the release into a fresh directory. Check
SHA256SUMS.txt against the digest printed in the manuscript before use.
All shipped text files use LF endings. Do not use -O or -OO.

Checks in run order
===================

    python audit.py shifted224.json shifted320.json
    python test_audit.py -v
    python bounds.py
    python verify_surface_bound.py
    python shifted.py --bits 224 --out rerun224.json
    python shifted.py --bits 320 --out rerun320.json
    python audit.py rerun224.json rerun320.json
    python packing_check.py
    python flux.py
    node lj_check.js

For manual runs choose unused output names. Compare both rerun files with
their corresponding inputs byte for byte, e.g. with cmp on POSIX systems.
The runner does the comparisons automatically.

Scope
=====

A. The original generator and the records from e01602b45c56 are unchanged.
The audit in this release supersedes 029d9045a127. It accepts only the two
specified records, including file digests. finite_check.py uses python-flint
at 384 bits, a longer theta sum, Laurent products in place of sampling, and
a coupled 40 by 40 solve. It checks all recorded coefficient intervals for
overlap with the second solution, the 40 residuals for inclusion of zero,
and the stated caps on both computations of the operator bounds. The second solution is used by leaf_check.py to recompute
the sign tests on all 2,129 terminal intervals, the two tail bounds, the
derivative at the origin and the sine-quotient estimates. Both calculations
use Arb. Coverage, radius bounds, correction identities and central margins
above 0.15 are checked separately. Each sign test uses rigorous intervals.
The relative tolerance of 1e-30 is only a consistency check for the two
sets of estimates. Digests protect the identity of the files.

Each precision is tested with 40 numerical or structural mutations before
the digest check. An equivalent rational written with a different denominator
illustrates the role of the digest. No mutation changes a file. The JavaScript
check uses a separate fixed-point implementation of the principal bounds.

B. The packing upper bound is 2677927145145986528997/844072380199772500000.
C. The three-variable verification terminates in 11723 terminal boxes.
Sections 5 and 6. M < 22/15 and c6 < 17/200 imply c6 M < 1/8.
After the exterior saving the net orientation cost is at least 1/24.
E. The layer depth is the largest nearest-neighbour normal projection.
Direct lattice sums for r < 6 plus a disc bound give the enclosures of
alpha and Z6 for D.1 and E.2. Thirteen nonunit shells give B > 0.42525. Retaining the
directional weights bounds the Taylor coefficient by 57. Moving the layer
by 3/800 saves more than 91/100000 per unit length. The normalized energy
gap has liminf greater than 3/1000. The arithmetic check starts after
the projection identities. The frozen shape and remainder use an analytic
argument with lattice reflections and projected row counts.

G. With tau = 1/8 and M0 = 22/15 the coefficients are 5/352 in (G8) and
5r/(352-15r) in (G9), where r is the minimum chord distance between
distinct labels. The arithmetic check does not prove the partition argument.

All original material in this archive is available under CC BY 4.0.
Copyright 2026 Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen.
https://creativecommons.org/licenses/by/4.0/
https://github.com/sunyrain/Planar-LJ-Crystallization

The numerical checks do not establish the passage to the infinite system,
the geometric and variational arguments, or the conclusions of Appendix G.
