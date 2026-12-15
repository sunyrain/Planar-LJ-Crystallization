Single-crystal selection and the Wulff shape for the planar Lennard-Jones potential
Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen
Finite verification materials, revision 2.2, 15 December 2026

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
and the stated caps on both computations of the operator bounds. The audit
also checks the three correction identities in interval arithmetic, tail
records, coverage and central margins above 0.15. Digests protect record
identity. They do not certify interval inequalities. The fast audit does
not reevaluate every Taylor leaf. Rerun shifted.py for that calculation.

The tests exercise 32 numerical or structural mutations per precision before
the digest check. A further positive leaf edit per precision illustrates the
role of the digest. No mutation changes a file. The JavaScript check uses a
separate fixed-point implementation of the principal numerical bounds.

B. The packing upper bound is 2677927145145986528997/844072380199772500000.
C. The three-variable verification terminates in 11723 terminal boxes.
Sections 5 and 6. M < 22/15 leaves an orientation cost of at least 1/50.
E. The rational trial-layer check uses the stated A.1 enclosures. Nine
shells give B > 0.35144. The second and fourth moments of the projected
nearest neighbours give a Taylor cost below 58 when their weights are
retained. Moving the outer layer by 3/1000 saves more than 61/100000
per unit length. The polygonal comparison gives a normalized gap with
liminf > 1/500. These are guaranteed lower bounds.

G. The bound M < 22/15 gives the coefficient 3/440 in (G8) and
3r/(440-22r) in (G9), where r is the minimum chord distance between
distinct labels. The arithmetic check does not prove the partition argument.

All original material in this revision is available under CC BY 4.0.
Copyright 2026 Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen.
https://creativecommons.org/licenses/by/4.0/
https://github.com/sunyrain/Planar-LJ-Crystallization

The numerical checks do not establish the passage to the infinite system,
the geometric and variational arguments, or the conclusions of Appendix G.
