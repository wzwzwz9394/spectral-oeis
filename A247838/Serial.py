"""Recheck all project sources from this directory on another machine.
First install the pinned Lean toolchain and obtain the pinned Mathlib cache.
Invoke as lake env python3 Serial.py. This standalone script is strictly serial.
"""
from pathlib import Path
import os,sys,hashlib,tempfile,subprocess,json
P=Path(__file__).resolve().parent
os.chdir(P)
for line in (P/'SHA256SUMS').read_text().splitlines():
    h,f=line.split(maxsplit=1)
    if hashlib.sha256((P/f).read_bytes()).hexdigest()!=h:raise SystemExit('file mismatch '+f)
info=subprocess.check_output(['lean','--version'],text=True)
print(info.strip(),flush=True)
if '4.34.1' not in info or '5045d0056413266e57c625dcd7c365b10e377c52' not in info:raise SystemExit('wrong Lean version')
for m in json.loads((P/'lake-manifest.json').read_text())['packages']:
    p=P/'.lake/packages'/m['name']
    if subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()!=m['rev']:
        raise SystemExit('wrong package revision '+m['name'])
with tempfile.TemporaryDirectory(prefix='check-',dir=P) as d:
    env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':d+os.pathsep+os.environ['LEAN_PATH']}
    def lean(*args,limit=6400):subprocess.run(['lean','-j1',f'-M{limit}',*args],env=env,check=True)
    names=(P/'reports/project.list').read_text().splitlines()
    for i,n in enumerate(names,1):
        rel=n.replace('.','/')
        obj=Path(d)/(rel+'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        opts=['-DautoImplicit=false'] if n.startswith('OAI.') else []
        print(i,len(names),n,flush=True)
        lean('--root=.',*opts,'-o',str(obj),rel+'.lean')
    lean('audit/Exact.lean')
    lean('--run','audit/Inspect.lean',str(Path(d)/'dependencies.tsv'),'inspect')
    if '--replay' in sys.argv:
        lean('--run','audit/Inspect.lean',str(Path(d)/'replay.tsv'),'replay',limit=9600)
        if (Path(d)/'dependencies.tsv').read_bytes()!=(Path(d)/'replay.tsv').read_bytes():raise SystemExit('dependency lists differ')
