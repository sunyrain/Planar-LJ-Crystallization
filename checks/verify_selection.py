"""Rebuild the spectral, recovery, selection and density proofs in temporary storage with Lean 4.24."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "lean" / "RealProofs"
FRONT = HERE.parent / "strict" / "formal"
ROOTS = ("SignTheorem", "CapDensity")
LEAN = os.environ.get("LEAN", "lean")
FLAGS = ["--trust=0", "-j2", "-s65536", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REV = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"


def environment(out):
    packages = BASE / ".lake/packages"
    if not (packages / "mathlib").is_dir():
        packages = BASE.parent / ".lake/packages"
    packages = Path(os.environ.get("MATHLIB_PACKAGES", packages)).resolve()
    version = subprocess.check_output([LEAN, "--version"], text=True, cwd=BASE)
    lock = json.loads((BASE / "lake-manifest.json").read_text())["packages"]
    rev = next(d["rev"] for d in lock if d["name"] == "mathlib")
    actual = subprocess.check_output(
        ["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
    if "version 4.24.0," not in version or rev != REV or rev != actual:
        raise SystemExit("Expected Lean 4.24.0 and the pinned Mathlib checkout.")
    print(version.strip(), "Mathlib", rev, flush=True)
    paths = [out] + [packages / d["name"] / ".lake/build/lib/lean" for d in lock]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    return env


def sources():
    graph, names = {}, set()

    def visit(module):
        if module in graph or module.split(".")[0] in {"Mathlib", "Std", "Init"}:
            return
        relative = Path(*module.split(".")).with_suffix(".lean")
        base = FRONT if module == "FrontExact" else HERE if (HERE / relative).is_file() else BASE
        src = (base / relative).read_text(encoding="utf8")
        if re.search(r"\b(sorry|sorryAx|admit|unsafe|axiom|opaque|implemented_by|extern|run_tac|native_decide)\b", src):
            raise SystemExit("Forbidden token in " + str(relative))
        deps = re.findall(r"^import ([.\w]+)$", src, re.M)
        graph[module] = (base, relative, set(deps))
        if base != BASE:
            namespaces = []
            for kind, name in re.findall(r"^(namespace|end|theorem) ([.\w']+)", src, re.M):
                if kind == "namespace":
                    namespaces.append(name)
                elif kind == "end":
                    if not namespaces or namespaces.pop() != name:
                        raise SystemExit("Check namespace in " + module)
                else:
                    names.add(".".join([*namespaces, name]))
            if namespaces:
                raise SystemExit("Unclosed namespace in " + module)
        for dep in deps:
            visit(dep)

    for name in ROOTS:
        visit(name)
    required = {"PlanarLJ.Spectral.selection_from_spectrum",
                "PlanarLJ.Spectral.theta_dual", "PlanarLJ.Spectral.Admissible.dilation",
                "PlanarLJ.Spectral.Admissible.real_transform", "PlanarLJ.Spectral.Kernel.pair",
                "PlanarLJ.Spectral.Kernel.poisson", "PlanarLJ.Spectral.Kernel.decay",
                "PlanarLJ.Spectral.principal_at_node", "PlanarLJ.Spectral.Kernel.reverse",
                "PlanarLJ.Spectral.TransformPair.scalar_cont",
                "PlanarLJ.Spectral.principal_quotients", "PlanarLJ.Spectral.Basis.wave_sum",
                "PlanarLJ.Spectral.Coefficients.transformed", "PlanarLJ.Spectral.baseV_eq",
                "PlanarLJ.Spectral.Witness.all_weights", "PlanarLJ.Spectral.origin_values",
                "PlanarLJ.Spectral.periodic_barrier", "PlanarLJ.Spectral.Blocks.solve_all",
                "PlanarLJ.RealCheck.selection_two", "PlanarLJ.Cap.selection_from_cells",
                "PlanarLJ.Recovery.polygon_recovery", "PlanarLJ.Recovery.recovery_upper"}
    required.update("PlanarLJ.Spectral.Interpolation." + name for name in (
        "Approx.unit", "Approx.bound", "System.Bounds.unique", "System.Bounds.allocation",
        "read31_poly", "family_modes", "moments_smooth", "remainder_bound", "read_direct",
        "read_dual", "fits_iff", "interpolant_unique", "interpolant_contacts",
        "comparison_of_interpolation", "selection_from_interpolation",
        "finite_inverse", "trial_error", "Laplace.fraction_ok", "Laplace.target_eq",
        "truncated_size", "finite_bound", "tail_bound", "repeats_bound",
        "exchange_bound", "source_bound", "variation_le", "interpolation",
        "exact_system", "exact_rows", "exact_contacts", "exact_errors", "selection_from_tests",
        "spectrum_error", "tone_error", "lapJet_ok", "lapBound_ok", "taylorB_ok",
        "start_check", "chart_jet", "Span.direct", "Span.fourier", "short_check",
        "far_check", "Short.overlap_from_support", "actual_tracks", "actual_law",
        "compact_check", "signs", "comparison", "positive", "overlap_margin", "sharp_bulk",
        "energy_per_particle", "selection_one", "selection_via_fields",
        "strict_anchor", "strict_curve", "compact_strict", "initial_linear", "off_nodes",
        "spectral_zeros", "outer_contacts", "additional_contact", "strict_short", "gram_strict",
        "strict_positive", "real_witness", "finite_gap", "graph_energy", "local_graph",
        "remaining_iff", "selection_via_layers", "ground_field", "full_layers",
        "single_crystal", "profiles_available", "real_target", "incomplete_stars", "theorem_one"))
    required.update({"PlanarLJ.Strict.front_exact", "PlanarLJ.Spectral.quantitative_tail"})
    required.update("PlanarLJ.Cap." + name for name in (
        "two_contacts", "close_pair", "double_binding", "strict_binding", "split_sharp", "split_strict",
        "ground_separation", "debit_limit", "blocked_margin", "bond_balance", "graph_bound", "graph_floor",
        "openFace_area_eq", "triple_degree", "triple_edge", "strain_bound", "ground_strain",
        "loss_square_small", "faces_vanish", "joint_of_alignment", "prepare_sequence", "edits_error",
        "transfer_alignment", "joint_of_edits", "profiles_iff_alignment", "confined_exists",
        "Confined.assigned", "Confined.family", "Confined.field_limit", "Confined.localized",
        "Push.Mesh.Valid.stokes", "Push.Chain.Interface.perimeter_eq", "Push.Chain.Interface.real_inside",
        "Trace.regular", "Trace.Regular.exterior", "Boundary.balance", "Continuum.extract",
        "Continuum.original", "Continuum.Field.lower", "Travel.supplies", "Travel.comparison",
        "Speed.Height.speed", "Optimum.equality", "Count.finite_upper", "Count.polar",
        "Count.Limit.perimeter", "Count.Limit.residual", "Count.Limit.two_sided", "Count.wall_normal",
        "Count.energy_upper", "Count.energy_total", "Count.Ramp.split", "Count.energy_limit",
        "Count.raw_sub_energy_continuous", "Count.energy_wall", "Travel.turn", "Travel.margin",
        "Count.raw_iff", "Count.full_convergence", "Count.density", "Count.disk_count_sep", "Count.raw_disk"))
    missing = {f.stem for f in HERE.glob("*.lean")} - graph.keys()
    if missing:
        raise SystemExit(f"Unreached Lean files: {sorted(missing)}")
    if len(graph) != 657 or len(names) != 2815 or not required.issubset(names):
        raise SystemExit(f"Check public theorem coverage ({len(graph)} modules, {len(names)} theorems). "
                         f"Missing: {sorted(required - names)}")
    return graph, names


def build(out, env, graph):
    def compile_one(module):
        base, path, _ = graph[module]
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        res = subprocess.run([LEAN, *FLAGS, f"--root={base}", "-o", obj, base / path],
                             cwd=BASE, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if res.returncode or not obj.is_file():
            raise RuntimeError(module + "\n" + res.stdout)
        print("PASS", module, flush=True)
        return module

    # A long exact calculation should block only its own dependents.
    order = TopologicalSorter({m: deps.intersection(graph) for m, (_, _, deps) in graph.items()})
    order.prepare()
    queue, running = [], set()
    workers = 4
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while order.is_active():
            queue.extend(order.get_ready())
            while queue and len(running) < workers:
                running.add(pool.submit(compile_one, queue.pop(0)))
            done, running = wait(running, return_when=FIRST_COMPLETED)
            order.done(*(future.result() for future in done))


def audit(env, names):
    source = "".join("import " + s + "\n" for s in ROOTS)
    source += "".join("#print axioms " + s + "\n" for s in sorted(names))
    log = subprocess.check_output([LEAN, *FLAGS, "--stdin"], input=source, cwd=BASE,
                                  env=env, text=True)
    print(log, end="")
    found = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
    if len(found) != len(names) or {name for name, _ in found} != names:
        raise SystemExit("Incomplete axiom audit")
    for name, dependencies in found:
        extra = {s.strip() for s in dependencies.split(",") if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected dependencies for {name}: {extra}")
    print(f"PASS {len(names)} public theorems. RealTarget, single-crystal selection "
          "with local energy convergence and the two defect estimates verified.")


def main():
    subprocess.run([sys.executable, "-B", HERE / "spec_data.py"], check=True)
    subprocess.run([sys.executable, "-B", HERE / "num_data.py"], check=True)
    subprocess.run([sys.executable, "-B", HERE / "flux_polynomial.py"], check=True)
    graph, names = sources()
    print(f"Checking {len(graph)} modules and {len(names)} public theorems.", flush=True)
    with tempfile.TemporaryDirectory(prefix="lj-selection-") as tmp:
        out = Path(tmp)
        env = environment(out)
        build(out, env, graph)
        audit(env, names)


if __name__ == "__main__":
    main()
