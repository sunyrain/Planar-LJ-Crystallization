# Sharp orientation costs for planar crystals

Jiangjie Qiu, Tsinghua University · Preprint 2 · 25 December 2026 · [DOI 10.5281/zenodo.25632891](https://doi.org/10.5281/zenodo.25632891) · [Version 1](https://doi.org/10.5281/zenodo.25407623) · CC BY 4.0

The [paper](output/pdf/Sharp-Orientations.pdf) contains the proofs. The [Chinese guide](README.md) summarizes the results and their scope. Run the commands below in the directory containing this file. The source archive includes a checksum list and the Git revision.

## Reproduce the checks and the PDF

Use Python 3.12 with SymPy 1.14.0 for the first command. The second uses ReportLab 4.5.1 and pdfLaTeX (tested with MiKTeX) with Latin Modern, AMS fonts and math packages, graphicx, xcolor, microtype, geometry and hyperref.

~~~sh
python -B check.py
python -B build.py
~~~

The first command checks 37 symbolic identities and 46 rational comparisons, including the sector estimates, the sixfold example with 62 labels and the particle coefficients. It uses exact arithmetic. The second draws all three figures, runs pdfLaTeX twice in temporary storage and writes the PDF under `output/pdf/`. Other TeX distributions may produce different PDF bytes. To check the original files in the extracted archive before rebuilding, run `shasum -a 256 -c SHA256SUMS.txt`.

## Lean verification of scalar steps

The [Lean file](ShortSelection.lean) uses Lean 4.24.0 and mathlib v4.24.0. With the repository's prepared toolchain, run the following from this directory. If using the standalone source archive, run the second command in an existing project with that mathlib revision and replace the final path with the extracted file path.

~~~sh
cd ../../lean
lake env lean --trust=0 -DwarningAsError=true ../research/sharp/ShortSelection.lean
~~~

The audit prints the dependencies of six declarations. The expected axioms are propext, Classical.choice and Quot.sound. The polar comparison assumes the integrated speed and angle bounds and the polar distance formula. The energy implication assumes the geometric and atomistic bounds and recovery. The Lean file also checks the absorption inequality and the curvature estimate. Construction of the matching, shape variations, topology and BV approximation remain paper arguments.

## How to review the argument

- Page 1 gives the sharpness tests. Sections 1–5 prove a sufficient matching condition for polygonal partitions, including the case of asymmetric supports. Section 9 completes the passage to finite-perimeter partitions.
- Sections 6–8 construct the matching for rotations and estimate the cost on one sector. The normalizations use a circumradius of one. Section 8.1 also gives a sufficient price for a specified body and interface normal. Its general optimality is open.
- Section 9 treats BV fields by rounding, preserving the improvement at jumps. Section 10 proves the remainder, equality cases and stability. These geometric arguments require mathematical review beyond the scalar checks.
- Sections 11–13 use particle inputs for their applications. For (25) and (29a) compare the first line of (34), strengthened by (C3) after separation, with the single-crystal competitor (21) in [version 3](https://doi.org/10.5281/zenodo.25403983). The numerical bounds use Corollary H.3. The estimate concerns the limiting energy gap for a whole sample. It does not identify a microscopic line tension.
- Section 12 gives the shorter sixfold comparison, with a weaker coefficient. Read it with Sections 1–5 and 9. For the application use (9), (17b), (19), (21) and the elementary radius estimate of the [joint paper, version 4](https://doi.org/10.5281/zenodo.25434874).
- Section 13 proves the area-weighted stability estimate at the critical price. Check the cut constants, the sign of each area derivative and the use of the interior cost at the auxiliary minimum.
- Section 14 computes the exact prices in (31). Section 15 controls shape by following a lifted boundary around a retained portion of the sample. Section 16 proves optimality and constructs a surface layer with a nonvanishing interior variation.

The preprint awaits independent review. The new scalar checks are separate from the formal verification of the joint paper. OpenAI Codex assisted with the derivation, verification and writing.
