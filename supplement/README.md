# How to read the verification evidence

[Paper](../Planar-LJ-Crystallization.pdf) · [Reproduction instructions](../docs/README.md) · [Lean scope](../lean/REPORT.md)

Page 86 of the paper separates the finite calculations from the geometric and analytic hypotheses. These materials answer four questions.

| Question | Evidence | Scope |
| --- | --- | --- |
| Can the certificates be regenerated? | [224 bits](../calculations/shifted224.json) · [320 bits](../calculations/shifted320.json) · [Transcript](../checks/verification.txt) | Both regenerated files match the stored bytes. |
| How are the intervals tested? | [Audit](../calculations/audit.py) · [Tests](../calculations/test_audit.py) | The independent calculation checks all 2,129 terminal intervals per certificate at 384 bits. |
| Which window estimates are formalized? | [Proof map](../lean/README.md) · [Axiom audit](../lean/checks.txt) | The 206 public theorems include auxiliary lemmas and conditional implications. The hypotheses must be supplied separately. |
| What is checked in Appendix H? | [Proof map](../lean/RealProofs/README.md) · [Axiom audit](../lean/RealProofs/logs/all-axioms.txt) | The real-variable project covers packing, separation, the cell lower bound and the conditional margin. The [reduction](../lean/RealProofs/SelectionThree.lean) requires three further inputs. |

Theorem 1 remains a candidate proof. In particular, the surface construction and geometric arguments require independent review.

The Zenodo source and Lean archives share a top-level folder. Extract them together before running `python verify.py` from that folder. The finite calculations can also be run on their own with `python calculations/reproduce.py`.
