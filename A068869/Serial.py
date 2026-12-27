"""Independent Lean 4.34.1 build from a fresh extracted source package.
Use 'lake env python3 -B Serial.py'. See README.md for the cache setup.
"""
import hashlib,json,os,sys,subprocess,tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
os.chdir(p)
for line in (p/'SHA256SUMS').read_text().splitlines():
    digest,name=line.split(maxsplit=1)
    if hashlib.sha256((p/name).read_bytes()).hexdigest()!=digest:
        raise RuntimeError('Source file mismatch '+name)
info=subprocess.check_output(['lean','--version'],text=True)
if '4.34.1' not in info or '5045d0056413266e57c625dcd7c365b10e377c52' not in info:
    raise RuntimeError('Unexpected toolchain '+info)
print(info,flush=True)
for dep in json.loads((p/'lake-manifest.json').read_bytes())['packages']:
    target=p/'.lake/packages'/dep['name']
    rev=subprocess.check_output(['git','-C',str(target),'rev-parse','HEAD'],text=True).strip()
    if rev!=dep['rev']:raise RuntimeError('Unexpected dependency revision '+dep['name'])
names=(p/'reports/build-order.txt').read_text().splitlines()
if len(set(names))!=815 or len(names)!=815 or names[-1]!='A068869':raise RuntimeError('Unexpected module list')
with tempfile.TemporaryDirectory(prefix='independent-',dir=p) as scratch:
    env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':scratch+os.pathsep+os.environ['LEAN_PATH']}
    def lean(*args):subprocess.run(['lean','-M6300','-j1',*args],env=env,check=True)
    for i,module in enumerate(names):
        obj=Path(scratch,*module.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        opts=['-DautoImplicit=false'] if module.startswith('OAI.') else []
        print(i+1,'/',len(names),module,flush=True)
        lean('--root=.',*opts,'-o',str(obj),module.replace('.','/')+'.lean')
    lean('audit/Exact.lean')
    lean('--run','audit/Inspect.lean','full',str(Path(scratch)/'dependencies.tsv'),'replay')
