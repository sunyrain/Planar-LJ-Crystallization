"""Repeat the full finite checks with separate paths for regenerated records."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import platform
import subprocess
import sys
import time

import flint
import numpy

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
base = Path(__file__).resolve().parent


def run(*cmd):
    print("\n>", " ".join(str(s) for s in cmd).replace(sys.executable, "python")
          .replace(str(temp),"<temp>"), flush=True)
    start=time.perf_counter()
    proc=subprocess.run(cmd,cwd=base,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                        encoding="utf-8",errors="replace")
    print(proc.stdout.replace(str(temp),"<temp>"), end="",flush=True)
    proc.check_returncode()
    print("Elapsed %.3f s" % (time.perf_counter()-start), flush=True)


if __name__=="__main__":
    print("Planar Lennard-Jones verification | review revision 2.1")
    print(platform.system(),platform.release(),platform.machine(),"Python",platform.python_version(),
          "python-flint",flint.__version__,"FLINT",flint.__FLINT_VERSION__,
          "NumPy",numpy.__version__,"Node.js",
          subprocess.check_output(["node","--version"],text=True).strip(),flush=True)
    manifest=base/"SHA256SUMS.txt"
    files={}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest,name=line.split("  ",1)
        assert name not in files and Path(name).name==name
        actual=sha256((base/name).read_bytes()).hexdigest()
        assert digest==actual,name
        files[name]=actual
    assert set(files)>={"audit.py","bounds.py","finite_check.py","flux.py","lj_check.js",
                        "packing_check.py","shifted.py","test_audit.py","verify_surface_bound.py",
                        "shifted224.json","shifted320.json","README.txt","reproduce.py"}
    print(len(files),"ancillary files verified. Manifest SHA-256",sha256(manifest.read_bytes()).hexdigest())
    t0=time.perf_counter()
    with TemporaryDirectory(prefix="lj-check-") as temp:
        py=sys.executable
        run(py,"audit.py","shifted224.json","shifted320.json")
        run(py,"test_audit.py","-v")
        run(py,"bounds.py")
        run(py,"verify_surface_bound.py")
        out=[]
        for bits in ("224","320"):
            dst=Path(temp)/("rerun"+bits+".json")
            run(py,"shifted.py","--bits",bits,"--out",dst)
            assert dst.read_bytes()==(base/("shifted"+bits+".json")).read_bytes()
            print("Byte-identical",bits,"bits. SHA-256",sha256(dst.read_bytes()).hexdigest(),flush=True)
            out.append(dst)
        run(py,"audit.py",*out)
        run(py,"packing_check.py")
        run(py,"flux.py")
        run("node","lj_check.js")
    print("\nPASS | All finite checks and both byte comparisons | %.3f s" % (time.perf_counter()-t0))
    print("Analytic and geometric arguments require separate review.")
