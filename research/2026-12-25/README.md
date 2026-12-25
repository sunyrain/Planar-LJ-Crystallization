# Refined triangular grids and surface relaxation for planar Lennard–Jones crystals

**Jiangjie Qiu · 25 December 2026 · Independent preprint for review · [doi:10.5281/zenodo.25628332](https://doi.org/10.5281/zenodo.25628332)**

[Paper, 12 pages](Triangular-Grids.pdf) · [LaTeX source](Triangular-Grids.tex) · [Arithmetic checker](verify.py) · [Additional tests](audit.py) · [Reference values](certificate.json)

A triangular grid with spacing $1/\sqrt3$ contains three translates of a unit triangular lattice. Can a cluster use different translates near the boundary to recover the energy saved by moving atoms off the grid? The note proves that the leading surface cost of the unit lattice persists throughout the range $\lambda\ge0.57$, with $\lambda$ measured in units of the optimal triangular spacing.

## Main statements

Let $F_N$ be the free energy infimum in the plane, and $G_N$ the infimum on one triangular grid of any spacing $\lambda\ge0.57$. Vacancies and disconnected sets are allowed. The grid and its spacing may depend on $N$. The bulk energy per site is $e_*$ and the frozen coefficient is $\sigma_{\rm fr}$, both defined in Section 1.

**Theorem A** gives

$$
Ne_*+\sigma_{\rm fr}\sqrt N-O(N^{1/4})
\le G_N\le Ne_*+\sigma_{\rm fr}\sqrt N+O(1).
$$

Sections 2–5 match the attraction between different classes of sites to outgoing and incoming missing bonds of the same direction. Each list retains at least one twentieth of its original weight. Smoothing after projection permits cancellation of the matched contributions. This is the step recovering the full surface coefficient.

**Theorem B** uses four projected depths and three choices of vector displacements. The arithmetic certificate keeps the same slope when adding frozen tension and relaxation, then sums the savings with the side lengths of the frozen body.

| Quantity | Certified bound |
| --- | ---: |
| Saving per unit length at every normal | $>0.00132511$ |
| Supremum of the relaxed cell cost | $<1.43380434$ |
| Upper limit of $(F_N-Ne_*)/\sqrt N$ | $<4.45162$ |
| Lower limit of $(G_N-F_N)/\sqrt N$ | $>0.0047679$ |

The proof of these statements uses the classical Wulff inequality and elementary lattice estimates. It does not require a single-crystal selection theorem for the free system. The cutoff $0.57$ is sufficient. Its optimal value is open here.

## Reproduction

Keep the six files together. From this directory, use Python 3.9 or later with assertions enabled. Both commands run in one process with the standard library and need no network access or parent repository.

~~~sh
python -B verify.py
python -B audit.py
~~~

The first command reconstructs the interval bounds and compares every returned field with [certificate.json](certificate.json). The coefficient bounds use integer arithmetic at scale $10^{24}$, rational inequalities and integer square roots. The frozen sum uses 118,860 opposite pairs of length below 256. The trials use 1,845 pairs of length below 32. Sections 8–10 bound both omitted tails.

The 32,768 closed slope intervals are refined at all changes of the affine width formulas, producing 32,957 closed subintervals. For each one, the script chooses the smallest successful upper bound from the three trials. The largest combined bound occurs in bin 3139, counting from zero. The digest in the reference file covers the ordered ASCII rows `index,frozen_upper,trial_change`, each terminated by one LF byte. The last two entries are integers in units of $10^{-24}$. The digest checks reproducibility, while the interval argument establishes coverage between endpoints.

The second command adds finite consistency tests.

- It checks 2,454 one-step and 7,020 two-step assignments on a bounded displacement set.
- It enumerates all 524 independent subsets of a $4\times4$ triangular grid rhombus and checks the matched lists and their signed projections at the test value $a=31$.
- It reconstructs depth intervals directly at both endpoints and the midpoint of 6,066 local pieces, testing both half-open conventions.
- It recomputes finite support sums and moved squared distances at five slopes using the midpoint of the enclosure of $\alpha$. This diagnostic supplements the enclosing arithmetic in the first command.

Neither script proves the analytic matching, smoothing or perimeter arguments. Those arguments require mathematical review. The results have no Lean certification.

To rebuild the PDF, run the two commands below with a TeX distribution including Latin Modern, AMS packages, TikZ, microtype, fancyhdr, geometry and hyperref.

~~~sh
pdflatex -halt-on-error Triangular-Grids.tex
pdflatex -halt-on-error Triangular-Grids.tex
~~~

## Relation to earlier work

The four-author paper by Jiangjie Qiu, Yijun Li, Wentao Li and Honghao Chen, [version 4](https://doi.org/10.5281/zenodo.25434874), defines the cell in equation (16). Appendix E.5 treats spacings above the threshold for nonpositive interactions and gives a sharper bounded remainder in that range. Appendix H gives a radius bound of $1.43435433$ and a coefficient difference above $0.00441930$. The present note builds on the strip count and polygonal trials in that paper. See also [version 2](https://doi.org/10.5281/zenodo.25315000) and the [independent revision, version 3](https://doi.org/10.5281/zenodo.25403983).

Section 11 gives a conditional application of version 4, equation (35), and [Sharp orientation costs for planar crystals](https://doi.org/10.5281/zenodo.25407623). Under their hypotheses the linear margin exceeds $0.0535932$ per unit of internal variation, and the net bound at a $30^\circ$ jump exceeds $0.1540604$ per unit length. These are macroscopic lower bounds. They leave the microscopic grain-boundary tension undetermined.

This independent note is pending review. OpenAI Codex assisted with mathematical derivations, verification code, writing and typesetting. The earlier papers retain their own attribution. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
