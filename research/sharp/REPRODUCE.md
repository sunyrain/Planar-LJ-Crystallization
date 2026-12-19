# Sharp orientation costs for planar crystals

Jiangjie Qiu, Tsinghua University · Preprint 1 · 19 December 2026 · [DOI 10.5281/zenodo.25407623](https://doi.org/10.5281/zenodo.25407623) · CC BY 4.0

The [paper](output/pdf/Sharp-Orientations.pdf) contains the proofs. The [Chinese guide](README.md) summarizes the results and their scope. Run the commands below in the directory containing this file. The source archive includes a checksum list and the Git revision.

## Reproduce the checks and the PDF

Use Python 3.12 with SymPy 1.14.0 for the first command. The second uses ReportLab 4.4.10 and pdfLaTeX from TeX Live 2026 with Latin Modern, AMS fonts and math packages, graphicx, xcolor, microtype, geometry and hyperref.

~~~sh
python -B check.py
python -B build.py
~~~

The first command checks 24 symbolic identities and 34 rational comparisons, including the sector estimates, the sixfold example with 62 labels and the particle coefficients. It uses exact arithmetic. The second draws both figures, runs pdfLaTeX twice in temporary storage and writes the PDF under `output/pdf/`. Other TeX distributions may produce different PDF bytes. To check the original files in the extracted archive before rebuilding, run `shasum -a 256 -c SHA256SUMS.txt`.

## How to review the argument

- Page 1 gives the sharpness tests. Sections 1–5 prove a sufficient matching condition for polygonal partitions, including the case of asymmetric supports. Section 9 completes the passage to finite-perimeter partitions.
- Sections 6–8 construct the matching for rotations and estimate the cost on one sector. The normalizations use a circumradius of one. Section 8.1 also gives a sufficient price for a specified body and interface normal. Its general optimality is open.
- Section 9 treats BV fields by rounding, preserving the improvement at jumps. Section 10 proves the remainder, equality cases and stability. These geometric arguments require mathematical review beyond the scalar checks.
- Only Section 11 uses atomistic inputs. For the sixfold application compare the first line of (34), strengthened by (C3) after separation, with the single-crystal competitor (21) in [version 3](https://doi.org/10.5281/zenodo.25403983). The numerical bounds use Corollary H.3. The estimate concerns the limiting energy gap for a whole sample. It does not identify a microscopic line tension.

The preprint awaits independent review. The Lean files in the related project concern earlier results. They do not formalize this proof. OpenAI Codex assisted with the derivation, verification and writing.
