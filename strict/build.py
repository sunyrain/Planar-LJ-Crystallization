"""Rebuild both papers in a separate directory. Requires XeLaTeX and PyMuPDF."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPERS = {'main': 'Planar-LJ-Strict.pdf', 'finite': 'Finite-Certificates.pdf'}

def build(stem, target):
    with TemporaryDirectory(prefix='lj-typeset-') as name:
        out = Path(name)
        tex = ['xelatex', '-no-shell-escape', '-interaction=nonstopmode', '-halt-on-error',
               '-file-line-error', '-output-directory=' + name, stem + '.tex']
        for _ in range(3):
            proc = subprocess.run(tex, cwd=ROOT/'source', stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, errors='replace')
            if proc.returncode:
                raise SystemExit(proc.stdout[-2500:])
        log = (out/(stem+'.log')).read_text(errors='replace')
        bad = [line for line in log.splitlines() if re.search(
            r'Overfull|Missing character|undefined references|multiply defined|Label\(s\) may have changed|Warning:', line)]
        if bad:
            raise SystemExit('\n'.join(bad))
        print('Final TeX pass has no warnings:', stem, flush=True)
        src = out/(stem+'.pdf')
        mapped = out/'mapped.pdf'
        subprocess.run([sys.executable, '-B', ROOT.parent/'docs/math_text.py', src, mapped],
                       cwd=out, check=True)
        shutil.copyfile(mapped, target/PAPERS[stem])
        print('Built', target/PAPERS[stem], flush=True)

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=ROOT/'build')
    parser.add_argument('--paper', choices=list(PAPERS))
    args = parser.parse_args()
    target = args.out.resolve()
    if target == (ROOT/'output/pdf').resolve():
        parser.error('Use a separate folder to compare the regenerated files.')
    target.mkdir(parents=True, exist_ok=True)
    for stem in ([args.paper] if args.paper else PAPERS):
        build(stem, target)
