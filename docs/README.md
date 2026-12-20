# Reproducing the paper

[Paper](../Planar-LJ-Crystallization.pdf) · [Overview](../README.md) · [Citation](../CITATION.cff)

The numerical tests regenerate both interval certificates and audit their terminal intervals. The [Lean proof of the real model](../checks/SignTheorem.lean#L38) includes the energy expansion, whole-set convergence, joint occupation and orientation limits, local energy convergence and the two defect estimates. Independent review of the definitions and the rest of the manuscript remains important.

[Certificate instructions](../calculations/README.txt) · [Independent audit](../calculations/audit.py) · [Lean scope](../checks/Selection.zh-CN.md)

## Integrated proof and checks

[Version 4](https://doi.org/10.5281/zenodo.25434874) contains the main PDF and [source](../source/main.tex). Extract the single `Planar-LJ-Crystallization.zip` into a new directory. Run the checks from the extracted project root. Compare the archive hash and the theorem reports with the separate [verification record](https://zenodo.org/records/25434874/files/Selection-audit.txt?download=1). The [original PDF](../archive/2026-12-15/Planar-LJ-Crystallization.pdf) and [original source](../archive/2026-12-15/source/main.tex) remain available. The companion verifier now uses the preserved source for its original-file digest.

With Python 3.12, Node.js and Lean 4.24.0 available, run from the repository root.

```sh
python -m pip install -r strict/requirements.txt scipy==1.13.1
python -B verify.py --integrated
python -B strict/verify.py --theory --lean
```

The first audit checks the [integer input](../checks/num_data.py), the [shared moment recurrence and the divided difference at the edge](../checks/moment_audit.py), the [flux polynomials](../checks/flux_polynomial.py) and the original interval data at 384 bits. It also runs the [geometry checks](../research/sharp/check.py) and [defect tests](../checks/defect_audit.py). The latter use rational arithmetic for constants, finite transitions for star incidences, integer counts for the deletion examples and floating-point tests for sampled triangulations. The second audit includes the original certificate replay and the strengthened comparison estimates. Use `--full` in place of `--theory` to include the separate finite sample study.

After the [Mathlib setup](../lean/README.md), the following command checks only the 26 local scalar lemmas and reports their axioms.

```sh
cd lean
lake env lean --trust=0 -DwarningAsError=true ../checks/LocalEnergy.lean
```

The root command `python -B verify.py --lean` includes this file and the older projects. Their recorded conditional statements and logs describe those snapshots. The current proof of the real target has a separate command below.

### Lean extension for the comparison kernel, polygonal recovery and selection

With the full Mathlib cache installed as in the [Lean guide](../lean/README.md), run this separate audit from the repository root.

```sh
python -B verify.py --selection
```

The [runner](../checks/verify_selection.py) checks Lean 4.24.0 and the pinned Mathlib revision against the local Git checkout. Set `MATHLIB_PACKAGES` to the directory containing Mathlib and its companion packages if the cache is outside the usual Lake directories. The cache must include the compiled dependencies. The runner starts with an empty project output directory, puts only that directory and the locked package libraries on `LEAN_PATH` and compiles in dependency order with `--trust=0` and warnings as errors.

| Files reached | Modules | Public declarations audited by this command |
| --- | ---: | ---: |
| [Original real proofs](../lean/RealProofs/) | 148 | Imported into the checked proofs. The original project has its own audit |
| [Extension](../checks/) | 508 | 2,812 |
| [FrontExact](../strict/formal/FrontExact.lean) | 1 | 3 |
| Total | 657 | 2,815 |

The runner rejects unreachable extension files and checks each public theorem with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. It also rejects proof placeholders and unchecked execution shortcuts. The three integer-generation and arithmetic checks precede compilation. They do not supply any axioms.

Start with [real_target](../checks/SignSelection.lean#L41), then [theorem_one](../checks/SignTheorem.lean#L38). The original [selection_three](../lean/RealProofs/SelectionThree.lean#L11) describes the three inputs. The [proof guide](../checks/Selection.zh-CN.md) maps these inputs to the current files. The following are useful checkpoints.

- [The two matrices](../checks/NumInverse.lean#L59) and [exact summable solution](../checks/InterpExact.lean#L33) are computed with error bounds. The mathematical sequence is specified by a unique fixed point. [The node identities](../checks/InterpContacts.lean) and [sign proof](../checks/SignFinal.lean#L45) use that same sequence.
- [Fourier transformation and Poisson summation](../checks/GaussKernel.lean) apply to the two damped series. The sign proof uses Taylor bounds on its own closed covering. The [2,129 legacy cells](../checks/SpecRows.lean) and `python -B checks/spec_data.py --arb` provide an independent comparison.
- [Recovery](../checks/RecRecovery.lean#L87), [limit fields](../checks/CapField.lean#L17), [the six-sector construction](../checks/CapTravel.lean#L54) and [equality](../checks/CapOptimum.lean#L31) prove the selection threshold. The proof uses $25M/212$ for the label cost and $9/52$ for the interior. The sharper $M/12$ in Section 6 uses the independent geometric theorem.
- [The aligned boundary result](../checks/CapCountComplete.lean#L20) gives the [local energy limit](../checks/CapEnergyWall.lean) and controls all weak limits of the original incomplete-star count. The uniform [disc estimate](../checks/CapCountDisk.lean#L67) is a separate finite-size statement.

The claim of formal verification is limited to this real-variable statement. General recovery on simple polygons, all of the stability refinements and the sharp comparison for arbitrary fields are separate mathematical arguments. The command does not assert the archived `AbstractPaperTarget`.

## Original calculation suite

Version 4 includes the original calculations. The two companion PDFs are in `strict/output/pdf/`. To reproduce [version 3](https://doi.org/10.5281/zenodo.25403983), extract its separate source and Lean archives together in a different directory.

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

Run `python source/build.py` with XeLaTeX and PyMuPDF available. It builds [the manuscript](../source/main.tex) in a temporary directory and saves `build/Planar-LJ-Crystallization.pdf`. The root PDF and the archive are left untouched.

| Location | Contents |
| --- | --- |
| [source](../source/) | Main LaTeX source and typesetting tools |
| [calculations](../calculations/) | Calculation scripts and inputs |
| [checks](../checks/) | Lean proofs for the comparison kernel, recovery and selection, local scalar lemmas, defect tests and packaging tools |
| [lean](../lean/) | Proofs, dependency pins and axiom audit |
| [docs](./) | Reading material and [illustrations](figures/) |
| [supplement](../supplement/) | Guide to the certificates and proof scope |

[SHA256SUMS.txt](../SHA256SUMS.txt) covers the public files except the manifest itself. Maintainers can refresh it with `python checks/package.py --manifest-only` after reviewing and staging the intended files. Run `python checks/package.py` to create a local repository ZIP from that inventory.

## Additional checks in the 17 December snapshot

The two [flux checks](../research/README.md) compare complete coefficient digests using a monomial expansion and independent rational interpolation. The latter runs with only the standard library. Neither program certifies geometric compactness or the transfer to the continuum.

The [review draft](../research/Flux-Budget.pdf) and [standalone source](../research/Flux-Budget.tex) are separate from the main PDF. To typeset the note in a working copy, run `pdflatex -no-shell-escape -halt-on-error Flux-Budget.tex` twice from `research/`.

The [experiment directory](../experiments/README.md) has a separate [environment](../experiments/requirements.txt). The standard verification command checks the stored files by hash. Run `python verify.py --experiments` from the repository root to recompute the exploratory tables in temporary storage. Direct simulation commands can write new tables in place. Strict replay of the exploratory optimizations can [differ across runs](../research/verification/README.md#cluster-replay-discrepancy). The [finite certificates](../strict/README.md) verify stationary points near the saved configurations of both runs.

## Other papers in this project

[AB-Annihilation](https://github.com/sunyrain/AB-Annihilation) · [Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange)
