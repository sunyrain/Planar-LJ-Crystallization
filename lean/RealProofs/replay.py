"""Replay project code in a fresh directory, using Lean and cached Mathlib 4.24.
No network, no changes to the existing library. Run with Python 3.12.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
lean = os.environ.get('LEAN') or shutil.which('lean')
if not lean:
    raise SystemExit('Install Lean 4.24.0 or set LEAN to its executable.')
packages = Path(os.environ.get('MATHLIB_PACKAGES', str(root/'.lake/packages'))).resolve()
if not (packages/'mathlib').is_dir() and 'MATHLIB_PACKAGES' not in os.environ:
    packages = root.parent/'.lake/packages'
tool = subprocess.check_output([lean,'--version'],encoding='utf8').strip()
if 'version 4.24.0,' not in tool:
    raise SystemExit('Expected Lean 4.24.0')
lock = json.loads(Path('lake-manifest.json').read_text('utf8'))
rev = next(p['rev'] for p in lock['packages'] if p['name']=='mathlib')
ml = packages / 'mathlib'
if not ml.is_dir():
    raise SystemExit('Set MATHLIB_PACKAGES to the directory containing mathlib, batteries and other dependencies.')
if rev != 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7' or subprocess.check_output(
        ['git','-C',str(ml),'rev-parse','HEAD'],encoding='utf8').strip()!=rev:
    raise SystemExit('Wrong Mathlib revision')
subprocess.run([sys.executable,'arc_data.py'],check=True)
print(tool,'\nMathlib',rev,flush=True)
bridges = ['GridBridge', 'GridConvergence', 'BodyMeasure', 'LabelMeasure', 'JointLebesgue', 'RealSelection', 'Recovery', 'Spectrum', 'PackingTable', 'Application', 'SlopeTable', 'SlopeMoment', 'SlopeSector', 'SlopeTail', 'DirectionalCap', 'SharpMargin', 'RayBarrier', 'VacantCount', 'RectFrame', 'LabelCover', 'RectMeasure', 'RectangleLower', 'RectangleBridge', 'ArcKernel', 'ArcWitness', 'ArcPolynomial', 'ArcMass', 'ArcRounding', 'ArcWidth', 'ArcRadial', 'ArcDisjoint', 'ArcBudget', 'ArcPacking', 'ContactStrength', 'GlueLattice', 'GlueCopies', 'GlueRim', 'GlueCover', 'GlueRows', 'GlueLocal', 'GlueUnion', 'GlueCounts', 'GlueUpper', 'GlueSweep', 'GluePath', 'GlueLower', 'GlueScale', 'GlueBridge', 'SelectionThree', 'PolyFrame', 'PolyChoice']
base = sorted(Path('LJ').glob('*.lean'))+[Path('LJ.lean')]
extra = [Path(m+'.lean') for m in bridges]
sources = {p:p.read_text('utf8') for p in base+extra}
for p,t in sources.items():
    if re.search(r'\b(sorry|sorryAx|admit|unsafe|axiom|opaque|implemented_by|extern|run_tac|native_decide)\b',t):
        raise SystemExit('Forbidden token: '+str(p))
for s in Path('LJ.sha256').read_text('utf8').splitlines():
    digest,name = s.split('  ',1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit('Changed archive source: '+name)
deps = {p:{Path(*s.split('.')).with_suffix('.lean') for s in
           re.findall(r'^import (LJ(?:\.\w+)*)$',sources[p],re.M)} for p in base}
names = {'PlanarLJ.RealCheck.'+n for p in extra for n in re.findall(r'^theorem ([\w.]+)',sources[p],re.M)}
with tempfile.TemporaryDirectory(prefix='lj-check-',dir=root) as tmp:
    out = Path(tmp)
    paths = [packages/p['name']/'.lake/build/lib/lean' for p in lock['packages']]
    env = {**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[out,*paths]))}
    env.pop('LEAN_SRC_PATH',None)
    def invoke(args,cwd=root,stdin=None,ok=True):
        res = subprocess.run([lean,'--trust=0','-j2','-s65536',*args],cwd=cwd,env=env,
               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,input=stdin,encoding='utf8')
        if ok and res.returncode!=0:
            raise RuntimeError(res.stdout)
        return res
    def build(p):
        obj = out/p.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        res = invoke(['-DwarningAsError=true','-o',str(obj),str(p)])
        if res.stdout.strip() or not obj.is_file():
            raise RuntimeError(str(p)+' '+res.stdout)
        print(f'PASS {p.as_posix()} {hashlib.sha256(p.read_bytes()).hexdigest()}',flush=True)
        return p
    # If the shared cache is partial, build only missing Mathlib modules in scratch.
    # A local mirror is necessary because Lean resolves each root from a single prefix.
    cached = ml/'.lake/build/lib/lean'
    mods = {s for p in extra for s in re.findall(r'^import (Mathlib[.\w]+)',sources[p],re.M)}
    def objname(s):
        return Path(*s.split('.')).with_suffix('.olean')
    if any(not (cached/objname(m)).is_file() for m in mods):
        for src in (cached/'Mathlib').rglob('*.olean'):
            dest = out/src.relative_to(cached)
            dest.parent.mkdir(exist_ok=True,parents=True)
            try:
                dest.hardlink_to(src)
            except OSError:
                shutil.copyfile(src,dest)
        def supply(m):
            dest = out/objname(m)
            if dest.exists(): return
            src = objname(m).with_suffix('.lean')
            for dep in re.findall(r'^import (Mathlib[.\w]+)',(ml/src).read_text('utf8'),re.M):
                supply(dep)
            dest.parent.mkdir(parents=True,exist_ok=True)
            print('CACHE',m,flush=True)
            invoke(['-o',str(dest),str(src)],cwd=ml)
        for m in sorted(mods):
            supply(m)
    done = set()
    with ThreadPoolExecutor(max_workers=4) as pool:
        while len(done)<len(base):
            ready = [p for p in base if p not in done and deps[p] <= done]
            if not ready: raise SystemExit('Import cycle or missing source')
            done.update(pool.map(build,ready))
    # Compile each additional module only after its local imports.
    for p in extra:
        deps[p] = {Path(n+'.lean') for n in re.findall(r'^import (\w+)$', sources[p], re.M) if n in bridges}
    with ThreadPoolExecutor(max_workers=4) as pool:
        while len(done)<len(base)+len(extra):
            ready = [p for p in extra if p not in done and deps[p] <= done]
            if not ready: raise SystemExit('New module import cycle')
            done.update(pool.map(build, ready))
    log = invoke(['-DwarningAsError=true','Audit.lean']).stdout
    print(log,flush=True)
    matches = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
    if {n for n,_ in matches} != names or len(matches) != len(names):
        raise SystemExit('Axiom audit coverage mismatch')
    if any(set(filter(None,map(str.strip,t.split(','))))-{'propext','Quot.sound','Classical.choice'} for _,t in matches):
        raise SystemExit('Unexpected axiom')
    print('BRIDGE PASS:',len(extra),'modules,',len(names),'public theorems. Includes conditional results.',flush=True)
    full = invoke(['-DwarningAsError=true','FullAudit.lean']).stdout
    expected_names = re.findall(r'^#print axioms (\S+)', Path('FullAudit.lean').read_text('utf8'), re.M)
    audited = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", full)
    if (len(audited) != 1145 or len(set(expected_names)) != 1145 or len(expected_names) != 1145
            or {n for n, _ in audited} != set(expected_names) or not names <= set(expected_names)):
        raise SystemExit('Full audit coverage mismatch')
    if any(set(filter(None, map(str.strip, t.split(',')))) - {'propext', 'Quot.sound', 'Classical.choice'}
           for _, t in audited):
        raise SystemExit('Unexpected axiom in full audit')
    if full.splitlines() != Path('logs/all-axioms.txt').read_text('utf8').splitlines():
        raise SystemExit('Full audit differs from the recorded axiom dependencies')
    print('FULL AUDIT PASS:', len(audited), 'public theorems, including conditional implications.', flush=True)
    trial = invoke(['-DwarningAsError=true','--stdin'],stdin=Path('AbstractOpen.lean.txt').read_text('utf8'),ok=False)
    goals = re.findall(r'^⊢ (.*)$',trial.stdout,re.M)
    expected = ('Packing11 ','Nonempty (Comparison ','RectangleComparison ','PolygonTests18 ','ProfilesAvailable ')
    if trial.returncode!=1 or trial.stdout.count('error:')!=1 or 'unsolved goals' not in trial.stdout or len(goals)!=5 or not all(
            any(g.startswith(t) for g in goals) for t in expected):
        raise SystemExit('Unexpected status of the archived entry point. Inspect it again.\n'+trial.stdout)
    print('ARCHIVED AbstractPaperTarget: NOT PROVED. Original goals reproduced.')
    print('\n'.join('  '+g for g in goals))
    trial = invoke(['-DwarningAsError=true','--stdin'],stdin=Path('RealOpen.lean.txt').read_text('utf8'),ok=False)
    goals = re.findall(r'^⊢ (.*)$',trial.stdout,re.M)
    expected = {'Nonempty (Comparison B Real.sqrt)','PolygonTests18 B S.c','ProfilesAvailable B Real.sqrt S F'}
    if trial.returncode!=1 or trial.stdout.count('error:')!=1 or 'unsolved goals' not in trial.stdout or set(goals)!=expected or len(goals)!=3:
        raise SystemExit('Unexpected result for RealTarget. Inspect it again.\n'+trial.stdout)
    print('REAL RealTarget: CONDITIONAL. Three input groups on this reduction.')
    print('\n'.join('  '+g for g in goals))
    print('AUDIT PASS. A successful audit does not establish RealTarget or AbstractPaperTarget.')
