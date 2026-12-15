# Discrete estimates for planar Lennard–Jones crystallization

The main manuscript includes the arguments in Appendix H. This directory contains the machine-checked results and their dependencies. The public theorem counts include conditional implications. The main theorem remains conditional in Lean.

## Proof map

* In ArcPacking.lean, packing_eleven proves the original packing statement over the reals. The circle densities and all 560 radial bands are checked in ArcWitness.lean by kernel reduction. ContactStrength.lean includes the full bound 3.1456 and the separation theorem for finite minimizers. The threshold 0.857 requires the additional site energy test.
* In DirectionalCap.lean, circumradius_cap proves the strict upper bound 7179/5000 for a nonempty Wulff body under the cell law. SharpMargin.lean obtains the coefficient 13/288 given the atomic and geometric inequalities.
* In GlueBridge.lean, rectangle_direct follows from the bulk data, the comparison kernel and the cell law. The proof uses a finite strip of translated and half-turned cells. GlueLower.lean gives the finite cell bound and GlueScale.lean passes to the lower limit.
* PolyFrame.lean and PolyChoice.lean establish area scaling and individual cell selection. Full polygonal recovery still needs an assembly and counting argument.
* The entry point SelectionThree.lean reduces the real statement to a comparison kernel, polygonal recovery and suitable limiting profiles. RealOpen.lean.txt intentionally displays these three obligations. The abstract model has five input groups, displayed by [AbstractOpen.lean.txt](AbstractOpen.lean.txt).

## Checking

Run `python replay.py` inside the directory containing SelectionThree.lean with Python 3.12 and Lean 4.24.0. Set `LEAN` to the compiler path and `MATHLIB_PACKAGES` to the local Lake packages directory with the locked Mathlib revision and compiled dependencies. The run checks the witness, rebuilds 150 proof modules and checks 258 public extension theorems. It also runs [FullAudit.lean](FullAudit.lean) on all 1,145 public declarations, including the 887 from the abstract model, and compares the results with [the recorded dependencies](logs/all-axioms.txt). The [audit summary](logs/verified.txt) and the full dependency list report only the standard axioms propext, Classical.choice and Quot.sound. The optional search program requires NumPy and SciPy. Neither is needed for the proof replay.
