"""Read-only audits of the strict edition. Run with Python 3.12 and assertions enabled."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent
PY=(sys.executable, '-B', '-u')

def files():
    manifest=HERE/'SHA256SUMS.txt'
    seen=set()
    for line in manifest.read_text(encoding='utf-8').splitlines():
        digest,rel=line.split('  ',1)
        path=(HERE/rel).resolve()
        if not re.fullmatch('[0-9a-f]{64}',digest) or not path.is_relative_to(PROJECT):
            raise SystemExit('Invalid digest or path '+rel)
        if path in seen or not path.is_file():
            raise SystemExit('Duplicate or missing file '+rel)
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise SystemExit('Digest mismatch '+rel)
        seen.add(path)
    required=[HERE/s for s in ('README.md','PROOFS.md','verify.py','build.py','requirements.txt',
              'output/pdf/Planar-LJ-Strict.pdf','output/pdf/Finite-Certificates.pdf',
              'data/centres.json','data/second.csv','data/additional.json','data/riesz224.json',
              'data/riesz320.json','source/main.tex','source/finite.tex','formal/FrontExact.lean')]
    required.extend(PROJECT/p for p in ('calculations/SHA256SUMS.txt','lean/RealProofs/rings.json',
                    'experiments/positions.csv','experiments/clusters.csv',
                    'archive/2026-12-15/source/main.tex',
                    'docs/math_text.py','research/flux_minima.json'))
    for directory in ('source','checks','formal','data'):
        required.extend(p for p in (HERE/directory).rglob('*')
                        if p.is_file() and '__pycache__' not in p.parts and not p.name.startswith('.'))
    for path in required:
        if path not in seen:
            raise SystemExit('No manifest entry for '+str(path))
    print('Verified',len(seen),'file digests, including',sum(p.is_relative_to(HERE) for p in seen),
          'in this edition.',flush=True)

def run(*cmd,cwd=HERE):
    env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1',
         'OMP_NUM_THREADS':'1','MKL_NUM_THREADS':'1','VECLIB_MAXIMUM_THREADS':'1'}
    print('>',*(str(s).replace(sys.executable,'python') for s in cmd),flush=True)
    subprocess.run(cmd,cwd=cwd,env=env,check=True)

def tool(name,*args):
    run(*PY,'checks/'+name+'.py',*args)

def finite():
    import numpy,threadpoolctl
    print(platform.python_version(),'numpy',numpy.__version__,'threadpoolctl',threadpoolctl.__version__,flush=True)
    for name in ['exact','stationary','observables','orbits','robust','noise','measure_tests','hexagon','descent']:
        tool(name)
    tool('rejection','--finite')
    print('PASS finite proof computations.',flush=True)

def theory():
    import flint,sympy
    print('python-flint',flint.__version__,'FLINT',flint.__FLINT_VERSION__,'sympy',sympy.__version__,flush=True)
    run(*PY,'calculations/reproduce.py',cwd=PROJECT)
    for name in ['check_flux','replay_flux','check_arcs']:
        run(*PY,'research/'+name+'.py',cwd=PROJECT)
    for name in ['geometric','layer','frozen','sector','strongflux']:
        tool(name)
    tool('strongflux','--boxes-only')
    paths=[]
    with tempfile.TemporaryDirectory(prefix='lj-riesz-') as tmp:
        for bits in (224,320):
            file=Path(tmp)/f'riesz{bits}.json'
            tool('riesz','--out',file,'--bits',str(bits))
            if file.read_bytes()!=(HERE/'data'/file.name).read_bytes():
                raise SystemExit('Nonidentical regeneration for '+file.name)
            print('Byte-identical regeneration',bits,flush=True)
            paths.append(file)
        tool('riesz_audit',*paths)
    tool('rejection','--theory')
    print('PASS theory computations. Analytical steps are proved in the manuscripts.',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--finite',action='store_true',help='stationarity, attraction, observables, hexagons')
    parser.add_argument('--theory',action='store_true',help='main text, repulsion, angular and surface bounds')
    parser.add_argument('--full',action='store_true',help='all of --theory and --finite')
    parser.add_argument('--lean',action='store_true',help='standalone Lean additions and local import closure')
    parser.add_argument('--archived-lean',action='store_true',help='also replay the original partial Lean project (Mathlib needed)')
    args=parser.parse_args()
    if not __debug__:
        parser.error('Do not disable assertions.')
    files()
    if args.full or args.finite:
        finite()
    if args.full or args.theory:
        theory()
    if args.lean:
        tool('formal')
    if args.archived_lean:
        run(*PY,'verify.py','--lean',cwd=PROJECT)
    if any(vars(args).values()):
        files()
    print('PASS requested checks. No claim of end-to-end formalization.')

if __name__=='__main__':
    main()
