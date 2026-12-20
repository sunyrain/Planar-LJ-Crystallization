"""Generate integer hints for the Lean checker. No bound relies on these floats."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parent / "calculations" / "shifted.py"


def columns():
    with tempfile.TemporaryDirectory(prefix="lj-columns-") as tmp:
        args = sys.argv
        try:
            sys.argv = [str(SCRIPT), "--out", str(Path(tmp) / "trial.json")]
            with redirect_stdout(StringIO()):
                return runpy.run_path(str(SCRIPT), run_name="__main__")
        finally:
            sys.argv = args


def integer(x):
    ans = (10**16*x + 0.5).floor().unique_fmpz()
    if ans is None:
        raise ArithmeticError(x)
    return str(ans)


def lean(data):
    code = ["""import NumMatrix

/- Integer hints in units of 10⁻¹⁶ from checks/num_data.py.
   In each row the value column precedes the slope column. The final
   column of the 23-column table is P. All hints are checked in Lean. -/
namespace PlanarLJ.Spectral.Interpolation
namespace Hints
"""]
    def table(name, rows, complex_entries=False):
        kind = "(ℤ × ℤ)" if complex_entries else "ℤ"
        def fmt(x):
            if complex_entries:
                return f"({integer(x.real)},{integer(x.imag)})"
            return integer(x)
        width = 3 if complex_entries else 6
        chunks = []
        for row in rows:
            values = list(map(fmt, row))
            lines = [",".join(values[i:i+width]) for i in range(0, len(values), width)]
            chunks.append("  [" + ",\n   ".join(lines) + "]")
        code.append(f"def {name} : List (List {kind}) := [\n" + ",\n".join(chunks) + "]\n")

    table("waves", data["cols"], True)
    table("entries", [[c[i] for c in data["allcols"]] for i in range(20)])
    for op in ("plus", "minus"):
        table(op, [[data[op][i, j] for j in range(20)] for i in range(20)])
    table("trial", [side[2:22] for side in data["coeff"]])
    code.append("end Hints\n\nend PlanarLJ.Spectral.Interpolation\n")
    return "\n".join(code)


def main():
    text = lean(columns())
    file = HERE / "NumData.lean"
    if sys.argv[1:] == ["--write"]:
        file.write_text(text, encoding="utf-8")
    elif sys.argv[1:]:
        raise SystemExit("Use no arguments to check or --write to regenerate.")
    elif file.read_text(encoding="utf-8") != text:
        raise SystemExit("The integer hints differ from the generated file.")
    print("PASS integer hints for modes, contacts, preconditioners and trial vector")


if __name__ == "__main__":
    main()
