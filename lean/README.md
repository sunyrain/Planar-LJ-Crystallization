# Lean checks for the planar Lennard–Jones preprint

**Lean 4.24.0 · Mathlib v4.24.0 · CC BY 4.0**

The window project in this directory checks 215 public theorems in 28 modules. They include the fixed-window counterexample, its repair under explicit energy hypotheses and selected estimates from §§2, 4, 6, 7 and Appendices D–G. The central geometric and variational theorems of the preprint remain candidate proofs. The theorem count measures library size and includes auxiliary statements. See the [scope report](REPORT.md) and the [full list of theorem names](Audit.lean).

The [real-variable project](RealProofs/README.md) contains the discrete estimates in Appendix H. Its [audit](RealProofs/logs/all-axioms.txt) covers 1,145 public declarations. The [conditional selection theorem](RealProofs/SelectionThree.lean) requires a comparison kernel, polygonal recovery and limiting profiles.

## Replaying both projects

Use Lean 4.24.0, Python 3.12 and Git. The projects share the same pinned Mathlib revision. Run `lake exe cache get` in this directory to obtain compiled dependencies. Run `python verify.py --lean` from the **repository root**. The second project reuses `lean/.lake/packages` unless `MATHLIB_PACKAGES` points to a separate copy. To check its integer witness alone, run `python arc_data.py` from `lean/RealProofs`.

## Replaying only the window project

Use [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0). The manifest fixes Mathlib to f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory, install the pinned dependencies and obtain their compiled cache with the following commands.

```sh
lake exe cache get Mathlib.Analysis.Real.Pi.Bounds Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls Mathlib.MeasureTheory.Measure.Lebesgue.Complex Mathlib.Analysis.PSeries Mathlib.Analysis.Normed.Ring.InfiniteSum Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.Push Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.MeasureTheory.Measure.Real
lake build
lake env lean -DwarningAsError=true Audit.lean
```

For an independent replay of all local modules in a fresh object directory, use Python 3.12 and the standard library.

```sh
lake env python verify.py
```

The replay uses Lean and the pinned external dependencies. It omits all previous project build directories from LEAN_PATH. It checks every public theorem for unexpected axioms and reports the digest of each compiled Lean source. Compare the output with [checks.txt](checks.txt). Existing external dependency caches are allowed. No manuscript PDF or interval certificate is loaded by the Lean proofs. If a compiled dependency is unavailable from the cache, build the imported Mathlib modules from the pinned source.

## Main declarations

All names below are in the WindowAudit namespace.

| Module | Declarations and scope |
| --- | --- |
| Grid, Lattice | Q_min, X_card, X_separated, X_box, sum_invQ, Z6_pos, Z12_pos, optimal_dilation, bulk_min, moment_sum |
| Boundary, Energy | patch_error and excess_bound include the full interaction tail and every cross pair |
| Bridges | bridge_strict, covered, macroscopic_lower, old_area_not_vanishing use a strict empty circle through each pair and product Lebesgue measure |
| Counterexample | grid_admissible, strict_bridges, refute_all_edges, no_vanishing_superset |
| Delaunay | strict_forced, strict_tubes_subset, delaunay_area_lower, delaunay_nonvanishing prove the result for any edge family satisfying midpoint coverage by empty-circle faces, with arbitrary choices of diagonals |
| Slide | counterexample_not_ground_states proves a strict improvement for all sufficiently large patches |
| Marked, Local | count_bound, disk_area, marked_area_tends_to_zero, local_control use the marked-vertex definition in §3.2 |
| Windows | hex_cover, lattice_budget, turn_cosine, turn_chord, successive_rays, follow_lattice and two_sided_window derive (8a) from the explicitly stated local triangle hypotheses and separation |
| Annuli | annulus_cancel, annulus_cutoff, annulus_budget, annulus_packing and annulus_cauchy cover cancellation and infinite sums in (F7a), conditional on the local estimates |
| Compression, Capped, Minima, Trial | LJ_minimum, finite_N_surface_upper |
| Basic, Interpretation | net_cost, selection_step and gap_for_vacuum are conditional or algebraic consequences |
| Charges, Defects | short_nonedges, nonedge_debit, charged_energy, charged_cover, defect_bound_500 and energy_to_marked assume the relevant geometric and kernel inputs |
| Polarization | square_polarization, row_polarization_error, curl_square, diffuse_tangent and two_incidences check local algebra |
| Sector, SectorDistance | sector_scalar and the radial and angular bounds compare sector-area points once the geometric hypotheses hold. exterior_eighth and selection_24 track the new margin |
| Front | support_choice, front_crossing, front_loop, front_jump, front_integrated and depth_gap require the stated alternatives, winding and speed or area bounds |
| Elastic | heron_weights, symbol_unit, symbol_margin, second_shell, half_layer_projection, trial_saving and trial_gap check scalar and matrix estimates |
| Frozen | reflection_alignment, reflection_step, cone_fill and frozen_support_gap isolate the finite algebra and an induction on a lattice cone |
| Consequences | mixture_finite, cap_saving, sector_relative_accuracy, split_gaps and strain_columns check steps in F and G |
| [AlternativeFlux](WindowAudit/AlternativeFlux.lean) | Nine supplementary scalar lemmas, including `flux_four_shells`, `flux_ten_shells` and `flux_qualitative`. The [Bernstein checks](../research/README.md) run separately. |

Atomic coordinates are pairs of reals. All distance computations use the Euclidean formula d2, including the ball area calculation. Product topology and volume use Mathlib. Configurations are finite point sets. In the algebraic reciprocal formulas the diagonal contributes zero. The compact minimization argument explicitly excludes collisions before passing to a finite set.

## What remains outside the library

Kernel positivity, the geometric assignment of charges, derivation of the two-sided star condition from a triangulation, the estimates on the actual force in each annulus, compactness of the orientation fields, the surface construction, the existence and topology of the moving front, BV approximation, the frozen projection argument and the full selection and convergence theorems all require mathematical review. The program that certifies finite intervals is separate from this project.

The example in §3.2 tests the area of neighbourhoods of **complete segments** in the earlier wording. The current exclusion uses only vertices. For the historical text see [the early manuscript](https://github.com/Knitua/LJ-Crystallization/blob/84a9c73713f6caa54d110c709691825557b56a61/main.tex#L324), [the correction](https://github.com/Knitua/LJ-Crystallization/commit/24ee7ebf8a3ee377bea6723207fb224717eed663) and the [archived wording](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/4167d3d49e8abb6e40d8a0278a619f15985ee608/main.tex#L494-L504). The implementation of a triangulation algorithm is outside the scope of the audit.

OpenAI Codex assisted in writing and testing the Lean development. Original material in this companion is provided under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licenses.
