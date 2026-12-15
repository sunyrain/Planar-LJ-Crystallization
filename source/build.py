"""Build the paper from source/main.tex without overwriting the archived PDF."""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parent
ENGINE = "xelatex"
STEM = "Planar-LJ-Crystallization"


def main():
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target) as work:
        cmd = [ENGINE, "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", "-output-directory=" + work, "-jobname=" + STEM, "main.tex"]
        for _ in range(3):
            subprocess.run(cmd, cwd=SOURCE, check=True)
        log = (Path(work) / (STEM + ".log")).read_text(encoding="utf-8", errors="replace")
        if re.search(r"Overfull|Missing character|There were undefined references|multiply defined|Label\(s\) may have changed", log):
            raise SystemExit("Check the final TeX pass for overflow, missing glyphs or references.")
        result = Path(work) / (STEM + ".pdf")
        mapped = Path(work) / "unicode.pdf"
        subprocess.run([sys.executable, "-B", str(ROOT / "docs/math_text.py"), str(result), str(mapped)],
                       cwd=ROOT, check=True)
        shutil.copy2(mapped, result)
        shutil.copy2(result, target / result.name)
    print("Built", target / result.name)


if __name__ == "__main__":
    main()
