"""Build the included Lean sources in an empty temporary directory, then run checks.
Usage: python verify.py [path-to-lean-4.19.0]
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = 'Cracks Endpoints Review Growth Bounds Limits Scope Alert CutCount Frame Tails FixedSize Seven Known Three Audit ClaudeControls Units Weight Edges NoBig Slice SixBound SharpSix TenShape Hundred Methods ClaudeControls02 ClaudeControls11'.split()
LEAN = shutil.which(sys.argv[1] if len(sys.argv) > 1 else 'lean')
if not LEAN:
    raise SystemExit("Pass a Lean 4.19.0 executable or put it on PATH.")
LEAN = str(Path(LEAN).absolute())


def execute(args, where, env):
    done = subprocess.run(args, cwd=where, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding='utf-8')
    out = done.stdout.replace(str(where), '<build>')
    print(out, end='', flush=True)
    if done.returncode or 'sorryAx' in out or 'warning:' in out:
        raise SystemExit("Check failed. Inspect the build output.")
    return out


with tempfile.TemporaryDirectory(prefix='fixed-size-') as tmp:
    env = dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN='leanprover/lean4:v4.19.0')
    ver = execute([LEAN,'--version'],tmp,env)
    if 'version 4.19.0,' not in ver and 'version 4.19.0 ' not in ver:
        raise SystemExit('Reproduce with Lean 4.19.0.')
    audit = ''
    for mod in MODULES:
        path = ROOT / (mod+'.lean')
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',path.read_text('utf-8')):
            raise SystemExit("Source check failed for "+mod)
        shutil.copyfile(path, Path(tmp)/path.name)
        print('Building', path.name, flush=True)
        report = execute([LEAN,'-o',mod+'.olean',path.name],tmp,env)
        if mod in ['Audit','ClaudeControls','SixBound','SharpSix','TenShape','Hundred','ClaudeControls02','ClaudeControls11']:
            audit += report
    found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",audit)
    if len(found) != 25 or audit.count('does not depend on any axioms') != 2 or any(set(map(str.strip,line.split(','))) -
                              {'propext','Classical.choice','Quot.sound'} for line in found):
        raise SystemExit('Unexpected audit output. Inspect the audit reports.')
    print('Lean clean build passed. Twenty-seven selected axiom reports checked.',flush=True)
    execute([sys.executable,str(ROOT/'check.py')],tmp,env)
    for name in ['check_fsv_claude.py','test_sharp.py','check02_claude.py','check11_claude.py']:
        execute([sys.executable,'-I',str(ROOT/name)],tmp,env)
    for neg,expected in [('Neg01','decide'),('Neg02','omega'),('Neg03','decide'),('Neg04','type mismatch'),('Neg05','decide'),('Neg06','omega'),('Neg07','omega')]:
        shutil.copyfile(ROOT/(neg+'.lean'),Path(tmp)/(neg+'.lean'))
        result = subprocess.run([LEAN,neg+'.lean'],cwd=tmp,env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,encoding='utf-8')
        if result.returncode == 0 or 'error:' not in result.stdout or expected not in result.stdout:
            raise SystemExit('Unexpected negative control outcome for '+neg)
        print(neg+' rejected as expected.')
