"""Check the archive offline or compile the pinned Lean 4.33.1 project serially."""
from pathlib import Path
import json, hashlib, re, os, sys, subprocess, argparse, tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
CASES = ('A068869', 'A247838', 'A373867')
BASE = 'OAI.NumberTheory.Beal.SpectralBound.Inequality'
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def verify():
    for row in Path('SHA256SUMS').read_text().splitlines():
        h, fn = row.split('  ', 1)
        require(hashlib.sha256(Path(fn).read_bytes()).hexdigest() == h, 'Changed file ' + fn)
    modules = Path('verification/modules.txt').read_text().splitlines()
    require(len(modules) == len(set(modules)) == 857, 'Incorrect project module count')
    seen = set()
    for name in modules:
        path = Path(name.replace('.', '/') + '.lean')
        text = path.read_text()
        for dep in re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)', text):
            dep = dep.replace('«','').replace('»','')
            if dep.split('.')[0] in ('Init','Mathlib','Lean','Std','Batteries','Qq','Aesop'):continue
            require(dep in seen, f'{name} needs {dep}')
        seen.add(name)
    require(BASE in seen, 'Missing spectral theorem')
    for code, predicate in zip(CASES, ('A068869.lean','A247838/Premise.lean','A373867/Classification.lean')):
        origin = Path('targets',code+'.txt').read_text()
        d = re.search(r'(?m)^(?:noncomputable )?def .+', origin).group()
        require(d in Path(predicate).read_text(), 'Definition mismatch ' + code)
        target = origin[origin.index('theorem main :'):].split(' := by')[0]
        require(target+' :=' in Path(code+'.lean').read_text(), 'Type mismatch ' + code)
    print('File, import order and target checks passed.',flush=True)
    return modules

def run(mode):
    modules = verify()
    if mode == 'check':
        return
    version = subprocess.check_output(['lean','--version'],text=True)
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version, version)
    packages = []
    for item in json.loads(Path('lake-manifest.json').read_text())['packages']:
        folder = ROOT/'.lake/packages'/item['name']
        require(subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip() == item['rev'], 'Wrong revision for '+item['name'])
        packages.append(folder/'.lake/build/lib/lean')
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        out = Path(tmp)
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([tmp]+[str(f) for f in packages]))
        def lean(args,limit=6200):
            subprocess.run(['lean','-j1',f'-M{limit}',*args],env=env,check=True)
        for n,name in enumerate(modules,1):
            s = name.replace('.','/')
            target = out/(s+'.olean')
            target.parent.mkdir(exist_ok=True,parents=True)
            opts = ['-DautoImplicit=false'] if name.startswith('OAI.') else []
            print(n, len(modules), name, flush=True)
            lean(['--root=.',*opts,'-o',str(target),s+'.lean'])
        lean(['verification/Verify.lean'])
        for code in CASES:
            lean(['verification/'+code+'Exact.lean'])
        if mode == 'interface':
            fixtures=out/'OMAStatements'
            fixtures.mkdir(exist_ok=True)
            for code in CASES:
                stem=fixtures/('S_oeis_'+code.lower())
                statement=stem.with_suffix('.lean')
                statement.write_bytes(Path('targets',code+'.txt').read_bytes())
                lean(['--root='+tmp,'-o',str(stem.with_suffix('.olean')),str(statement)],12000)
                check=out/(code+'Check.lean')
                check.write_bytes(Path('diagnostics',code+'.lean.txt').read_bytes())
                result=subprocess.run(['lean','-j1','-M12000','--root='+tmp,str(check)],env=env,
                    check=True,stdout=subprocess.PIPE,text=True)
                print(result.stdout,flush=True)
                require("'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in result.stdout
                    and "sorryAx" not in result.stdout, 'Axiom check failed for '+code)
            return
        for code in CASES:
            lean(['--run','verification/ReplayAll.lean',tmp,mode,code],10500)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['check','inspect','replay','interface'],default='check',nargs='?')
    run(parser.parse_args().mode)
