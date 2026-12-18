"""Check the archived files and optionally run the calculations and Lean proofs."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in seen or not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit(f"Invalid or missing path: {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        seen.add(path)
    for name in ("Planar-LJ-Crystallization.pdf", "source/main.tex", "README.md", "CITATION.cff",
                 "lean/RealProofs/SelectionThree.lean", "lean/RealProofs/replay.py",
                 "lean/lean-toolchain", "lean/checks.txt", "verify.py",
                 "research/check_flux.py",
                 "research/Flux-Budget.pdf",
                 "research/Flux-Budget.tex",
                 "research/flux_minima.json",
                 "research/Two-Orientations.pdf",
                 "research/Two-Orientations.tex",
                 "research/check_arcs.py",
                 "research/TwoOrientations.lean",
                 "research/README.md",
                 "research/replay_flux.py",
                 "experiments/requirements.txt",
                 "experiments/README.md",
                 "experiments/replay.py",
                 "lean/WindowAudit/AlternativeFlux.lean",
                 "lean/SHA256SUMS.txt",
                 ):
        if ROOT / name not in seen:
            raise SystemExit(f"Missing manifest entry: {name}")
    print(f"Verified {len(seen)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun the numerical or symbolic checks")
    parser.add_argument("--lean", action="store_true", help="check formal proofs using the pinned toolchain")
    parser.add_argument("--experiments", action="store_true", help="regenerate the exploratory tables in temporary storage")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Please enable Python assertions.")
    check_files()
    python = [sys.executable, "-B"]
    if args.full:
        subprocess.run([*python, "calculations/reproduce.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_flux.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/replay_flux.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_arcs.py"], cwd=ROOT, check=True)
    if args.experiments:
        subprocess.run([*python, "experiments/replay.py"], cwd=ROOT, check=True)
    if args.lean:
        subprocess.run(["lake", "env", *python, "verify.py"], cwd=ROOT / "lean", check=True)
        subprocess.run([*python, "replay.py"], cwd=ROOT / "lean/RealProofs", check=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "../research/TwoOrientations.lean"], cwd=ROOT / "lean", check=True)


if __name__ == "__main__":
    main()
