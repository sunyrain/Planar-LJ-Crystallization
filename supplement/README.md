# How to read the verification evidence

[Original paper](../archive/2026-12-15/Planar-LJ-Crystallization.pdf) · [Version 4](../Planar-LJ-Crystallization.pdf) · [Reproduction instructions](../docs/README.md) · [Current Lean proof](../checks/Selection.zh-CN.md)

Page 86 of the original paper separates the finite calculations from the geometric and analytic hypotheses. These materials answer four questions.

| Question | Evidence | Scope |
| --- | --- | --- |
| Can the certificates be regenerated? | [224 bits](../calculations/shifted224.json) · [320 bits](../calculations/shifted320.json) · [Transcript](../checks/verification.txt) | Both regenerated files match the stored bytes. |
| How are the intervals tested? | [Audit](../calculations/audit.py) · [Tests](../calculations/test_audit.py) | The independent calculation checks all 2,129 terminal intervals per certificate at 384 bits. |
| Which window estimates are formalized? | [Proof map](../lean/README.md) · [Axiom audit](../lean/checks.txt) | The 215 public theorems include auxiliary lemmas and conditional implications. The hypotheses must be supplied separately. |
| What is checked in Appendix H? | [Proof map](../lean/RealProofs/README.md) · [Axiom audit](../lean/RealProofs/logs/all-axioms.txt) | The real-variable project covers packing, separation, the cell lower bound and the conditional margin. The [reduction](../lean/RealProofs/SelectionThree.lean) requires three further inputs. |

The table describes the archived projects. The current [proof of the real target](../checks/SignSelection.lean#L41) supplies all three inputs. The [extended statement](../checks/SignTheorem.lean#L38) includes the surface energy tested against Lipschitz functions and the incomplete-star estimates. Use `python -B verify.py --selection` for this proof. The geometric sharpness result in Section 6 has a separate proof.

The two manuscript digests in the historical [transcript](../checks/verification.txt) refer to commit `362b08f`. The [archived PDF](../archive/2026-12-15/Planar-LJ-Crystallization.pdf) and [source](../archive/2026-12-15/source/main.tex) match the later text at `aa2f075`. The current [manifest](../SHA256SUMS.txt) records the archived files and version 4 separately.

Extract the single archive for [Version 4](https://doi.org/10.5281/zenodo.25434874). For [version 3](https://doi.org/10.5281/zenodo.25403983), extract its source and Lean archives together in a separate directory. Run `python verify.py` from the corresponding project root. The finite calculations can also be run on their own with `python calculations/reproduce.py`.
