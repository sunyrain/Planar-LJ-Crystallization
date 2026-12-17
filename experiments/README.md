# Free planar Lennard–Jones clusters

The inputs and results below are exploratory. Use a fresh working copy for reproduction. Some programs regenerate the archived tables in place. The [experiment requirements](requirements.txt) are separate from the [main checks](../docs/README.md).

## Check the stored tables without overwriting them

From the project root with Python 3.12, install `python -m pip install -r experiments/requirements.txt` and run `python verify.py --experiments`. The [replay program](replay.py) starts with no output tables in a temporary directory. It compares the set of files, row and column counts and nonnumeric fields exactly. Floating values use `math.isclose` with relative tolerance `1e-9` and absolute tolerance `1e-11`. Platform differences in optimization or random simulation can still matter. This check is separate from the proofs.

## Reproduce

Run from this directory with Python, NumPy, SciPy, Numba and threadpoolctl.

```sh
python -B clusters.py
python -B summarize.py
```

## Design

The energy is the sum of r^(−12) − 2 r^(−6) over all unordered particle pairs in the plane. The minimization has free boundaries, no external field, no cutoff and no lattice constraint. For the triangular lattice sums we use a square of integer indices from −256 to 256 and compare with a half-size square. The resulting equilibrium spacing is about 0.990194 and the bulk energy per atom about −3.382123.

For each of 14 sizes, L-BFGS-B relaxes 15 starting configurations. These include regular layers, disk cuts, four perturbations, two random packings, tilted halves, a shifted interface and two aligned controls. Tilted starts can lose their initial orientation. The two controls use the same half-cluster construction as the 30-degree start, with both halves at zero or both at 30 degrees. All random seeds are in `clusters.csv`. Gradient checks include a directional difference, direct recomputation of the energy and the net gradient of each cluster.

## Read the tables

* `positions.csv` holds the final positions and complex local sixfold field. Each component ψᵢ averages exp(6iθ) over bonds shorter than 1.2 times the equilibrium spacing, with zero for an isolated atom. Local order is the mean of |ψᵢ|. Global order is the modulus of the mean of ψᵢ. The bond threshold is used for measurement only.
* `clusters.csv` records every minimum found, the residual force, normalized energy above the bulk reference, and global order with cutoffs of 1.14, 1.2 and 1.30 spacings.
* `summary.csv` compares the lowest-energy candidate for each size with a split start at 30 degrees. The gap is divided by √N. A second comparison uses the lower of the two aligned-control energies. All final coordinates are checked against the stored energies and order parameters.

The reference minimum is the best candidate among the specified starts. This search cannot establish the true minimum, the relaxed Wulff shape, or the limiting inequality involving the variation of a macroscopic orientation field.

## Use of large language models

OpenAI Codex prepared and ran these calculations, drafted the analysis and produced the figures. Independent review is pending.
