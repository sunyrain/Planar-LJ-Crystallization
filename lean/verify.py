"""Run with lake env python verify.py. Only third-party .olean files are reused."""
from pathlib import Path
import hashlib, json, os, re, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
root = Path(__file__).resolve().parent
os.chdir(root)
tool = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.24.0," not in tool:
    raise SystemExit("Expected Lean 4.24.0")
rev = next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))["packages"] if p["name"]=="mathlib")
if rev != "f897ebcf72cd16f89ab4577d0c826cd14afaafc7":
    raise SystemExit("Unexpected Mathlib revision")
print(tool + "\nMathlib", rev)
source = sorted(Path("WindowAudit").glob("*.lean")) + [Path("WindowAudit.lean")]
allowed = {"propext","Classical.choice","Quot.sound"}
decls, deps = set(), {}
for f in source:
    s = f.read_text(encoding="utf8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", s):
        raise SystemExit(f"Unexpected proof bypass or extra assumption in {f}")
    decls.update("WindowAudit."+n for n in re.findall(r"^(?:@\[simp\] )?theorem (\w+)",s,re.M))
    deps[f] = {Path(*imp.split(".")).with_suffix(".lean")
               for imp in re.findall(r"^import (WindowAudit(?:\.\w+)*)$",s,re.M)}
print(len(source)-1, "proof modules and one import file")
path = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH","").split(os.pathsep)
        if x and (".lake/packages/" in Path(x).as_posix() or "/lib/lean" in Path(x).as_posix() and ".lake" not in Path(x).parts)]
if not any("mathlib" in x for x in path):
    raise SystemExit("Use lake env python verify.py after installing the dependencies.")
def invoke(args):
    res = subprocess.run(["lean","-DwarningAsError=true","-j2",*args],env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
    if res.returncode != 0:
        raise SystemExit(res.stdout)
    return res.stdout
def compile_one(f):
    obj=out/f.with_suffix(".olean")
    obj.parent.mkdir(parents=True,exist_ok=True)
    txt=invoke(["-o",str(obj),str(f)])
    if txt.strip() or not obj.is_file():
        raise SystemExit(str(f)+" unexpected compiler output "+txt)
    return f
with tempfile.TemporaryDirectory(dir=root, prefix="tmp-audit-") as tmp:
    out=Path(tmp)
    env={**os.environ,"LEAN_PATH": os.pathsep.join([str(out),*path])}
    done=set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while len(done) < len(source):
            ready=[f for f in source if f not in done and deps[f] <= done]
            if not ready:
                raise SystemExit("Import cycle or missing source")
            for f in pool.map(compile_one,ready):
                print("PASS",hashlib.sha256(f.read_bytes()).hexdigest(),f.as_posix(),flush=True)
                done.add(f)
    result = invoke(["Audit.lean"])
    for row in result.splitlines():
        print(row)
    matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result)
    if len(matches)!=len(decls) or {n for n,_ in matches} != decls:
        raise SystemExit("Mismatch between the public theorem list and the audit output.")
    for name, names in matches:
        if not {a.strip() for a in names.split(",")} <= allowed:
            raise SystemExit(f"Unexpected dependencies for {name}")
    print(f"PASS: {len(decls)} public theorems. Only propext, Classical.choice and Quot.sound.")
    print("SCOPE: Local results. No Lean proof of the full selection theorem is claimed.")
