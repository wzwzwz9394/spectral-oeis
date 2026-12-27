"""Offline cross-check of the records and input files for the Lean 4.33.1 port."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / 'Spectral433'
VERIFY = ROOT / 'verification'
DIAG = ROOT / 'diagnostics'


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    subprocess.run([sys.executable, '-B', str(ROOT / 'Rebuild.py'), 'check'], check=True)
    replay = (VERIFY / 'Replay.log').read_text()
    manifest = []
    for name in (VERIFY / 'modules.txt').read_text().splitlines():
        if name.startswith('OAI.'):
            path = name.replace('.', '/') + '.lean'
            h = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            manifest.append(h + '  ' + path + '\n')
    require(len(manifest) == 806, 'Unexpected shared module count')
    require(''.join(manifest) == (ROOT.parent / 'OAI-SHA256SUMS').read_text(), 'OAI manifest mismatch')
    print('Shared source digest', hashlib.sha256(''.join(manifest).encode()).hexdigest())
    for code, total in [('A068869',119098), ('A247838',120973), ('A373867',119009)]:
        theorem = 'OMA.S_oeis_' + code.lower() + '.main'
        log = (VERIFY / (code + '-audit.Exact.log')).read_text()
        axioms = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require("'" + theorem + axioms in log, code + ' exact report')
        require('Kernel replay passed ' + theorem in replay, code + ' replay report')
        with gzip.open(VERIFY / (code + '.tsv.gz'), 'rt') as src:
            names = {line.rsplit('\t', 1)[0] for line in src}
        require(len(names) == total, code + ' dependency count')
        require({theorem, 'OAI.NumberTheory.Beal.Spectral.inequality',
                 'propext', 'Quot.sound', 'Classical.choice'} <= names and 'sorryAx' not in names,
                code + ' dependency record')
        interface = (DIAG / (code + '.lean.txt')).read_text()
        codepart, sep, tail = interface.rpartition('#print axioms OMA.solution')
        require(sep and not tail.strip(), code + ' audit line')
        require("'OMA.solution" + axioms in (DIAG / (code + '.log')).read_text(), code + ' interface')
        failures = json.loads((DIAG / (code[1:] + '.json')).read_text())['errors']
        imp = [line for line in codepart.splitlines() if line.startswith('import OAI.')]
        require(len(imp) > 0 and sorted(failures) == sorted(
            'only Mathlib imports may follow the first import: ' + repr(line) for line in imp),
            code + ' check import list against saved lint report')
        print(code, total, 'declarations,', len(codepart.encode()), 'bytes,', len(imp), 'OAI imports')
    print('Saved records agree. Run Rebuild.py replay to check the proofs with Lean.')


if __name__ == '__main__':
    main()
