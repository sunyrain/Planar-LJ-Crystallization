# Reproducing the paper

[Paper](../Planar-LJ-Crystallization.pdf) · [Overview](../README.md) · [Citation](../CITATION.cff)

The numerical tests regenerate both interval certificates and audit their terminal intervals. Lean checks local geometry and conditional implications. Theorem 1 remains a candidate computer-assisted proof requiring independent mathematical review.

[Certificate instructions](../calculations/README.txt) · [Independent audit](../calculations/audit.py) · [Lean scope](../lean/REPORT.md)

## Run the checks

For the two Zenodo ZIP files, extract both into the same parent directory so that `lean/` sits beside `calculations/` before verifying the full inventory.

Run these commands at the repository root using Python 3.12 with assertions enabled. The first command checks the inventory and uses only the standard library. The calculations use the pinned packages in a separate Python environment. Install Node.js before the full run.

```sh
python verify.py
python -m pip install -r requirements.txt
python verify.py --full
```

With Lean 4.24.0 and the compiled dependencies in place, run `python verify.py --lean` from the project root. See the [setup instructions](../lean/README.md), [window audit](../lean/checks.txt) and [real-variable audit](../lean/RealProofs/logs/all-axioms.txt).

### Finite checks without Lean

```sh
python calculations/reproduce.py
```

Regenerate both certificates directly and compare their bytes. This requires Node.js in addition to Python. To reproduce the PDF text mappings, install PyMuPDF as described in the [typesetting notes](../README.md#typesetting-and-diagrams).

## Build and inspect

Run `python source/build.py` with XeLaTeX and PyMuPDF available. It builds [the manuscript](../source/main.tex) in a temporary directory and saves `build/Planar-LJ-Crystallization.pdf`. The archived paper stays at the repository root.

| Location | Contents |
| --- | --- |
| [source](../source/) | Main LaTeX source and typesetting tools |
| [calculations](../calculations/) | Calculation scripts and inputs |
| [checks](../checks/) | Reproduction records and packaging tools |
| [lean](../lean/) | Proofs, dependency pins and axiom audit |
| [docs](./) | Reading material and [illustrations](figures/) |
| [supplement](../supplement/) | Guide to the certificates and proof scope |

[SHA256SUMS.txt](../SHA256SUMS.txt) covers the public files except the manifest itself. Maintainers can refresh it with `python checks/package.py --manifest-only` after reviewing and staging the intended files. Run `python checks/package.py` to create a local repository ZIP from that inventory.

## Other papers in this project

[AB-Annihilation](https://github.com/sunyrain/AB-Annihilation) · [Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange)
