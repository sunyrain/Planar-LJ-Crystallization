"""Rebuild the standalone Lean lemmas and all their (Std-only) local imports."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
OLD=ROOT.parent/'lean/RealProofs'
NEW=ROOT/'formal'

def sources():
    modules={}
    def visit(folder,mod):
        if mod in modules:
            return
        file=Path(*mod.split('.')).with_suffix('.lean')
        src=(folder/file).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|sorryAx|admit|unsafe|axiom|opaque|implemented_by|extern|run_tac|native_decide)\b',src):
            raise RuntimeError('Unapproved token in '+str(file))
        deps=set()
        modules[mod]=(folder,file,deps)
        for name in re.findall(r'^import ([.\w]+)$',src,re.M):
            if name in {'Std','Init'}:
                continue
            deps.add(name)
            visit(OLD if name.startswith('LJ.') else NEW,name)
    for p in sorted(NEW.glob('*.lean')):
        visit(NEW,p.stem)
    if not {'FrontExact','Allocation','Splitting'} <= set(modules):
        raise RuntimeError('Missing standalone module')
    return modules

def audit():
    version=subprocess.check_output(['lean','--version'],cwd=OLD,text=True)
    if not re.search(r'version 4\.24\.0[, (]',version):
        raise RuntimeError('Use the archived Lean toolchain. Found '+version)
    print(version.strip(),flush=True)
    modules=sources()
    checked={}
    with TemporaryDirectory(prefix='lj-strict-lean-') as cache:
        env={**os.environ,'LEAN_PATH':cache,'LEAN_NUM_THREADS':'2'}
        env.pop('LEAN_SRC_PATH',None)
        def build(mod):
            folder,file,_=modules[mod]
            obj=Path(cache)/file.with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            p=subprocess.run(['lean','--trust=0','-j2','-s65536','-DwarningAsError=true',
                              '-o',str(obj),str(file)],cwd=folder,env=env,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,text=True)
            if p.returncode or not obj.is_file():
                raise RuntimeError(mod+'\n'+p.stdout)
            if folder==NEW:
                print(p.stdout.rstrip(),flush=True)
                names=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout,re.M)
                expected=re.findall(r'^#print axioms (\S+)',(folder/file).read_text(),re.M)
                public=re.findall(r'^theorem (\w+)',(folder/file).read_text(),re.M)
                if not names or [s for s,_ in names]!=expected or [s.split('.')[-1] for s in expected]!=public:
                    raise RuntimeError('Incomplete axiom audit in '+mod)
                for name,listing in names:
                    if set(filter(None,map(str.strip,listing.split(','))))-{'propext','Classical.choice','Quot.sound'}:
                        raise RuntimeError('Unexpected axioms in '+name)
                checked[mod]=len(names)
            elif p.stdout.strip():
                raise RuntimeError(mod+'\n'+p.stdout)
            return mod
        with ThreadPoolExecutor(max_workers=3) as pool:
            done=set()
            while done!=set(modules):
                ready=sorted(k for k,(_,_,deps) in modules.items() if k not in done and deps<=done)
                if not ready:
                    raise RuntimeError('Import cycle')
                done.update(pool.map(build,ready))
    print('PASS',len(modules),'modules rebuilt,',sum(checked.values()),'additional public theorems audited.')
    print('Scope: the standalone additions. This does not verify the full paper.')

if __name__=='__main__':
    audit()
