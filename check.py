"""Offline integrity and statement checks for the three independent projects."""
from pathlib import Path
import hashlib
import re

root = Path(__file__).resolve().parent
cases = (
    ("A068869", "A068869.lean", "exact.log", "replay.log", 119058),
    ("A247838", "A247838/Premise.lean", "exact.log", "replay.log", 120830),
    ("A373867", "A373867/Classification.lean", "Exact.log", "Replay.log", 118867),
)


def check(ok, detail):
    if not ok:
        raise SystemExit(detail)


def verify(folder):
    rows = (folder / "SHA256SUMS").read_text().splitlines()
    for row in rows:
        digest, name = row.split("  ", 1)
        path = folder / name
        check(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Mismatch in {path}")
    return len(rows)


verify(root)
for code, definitions, exact, replay, count in cases:
    project = root / code
    files = verify(project)
    target = (root / "targets" / (code + ".txt")).read_text()
    source = (project / (code + ".lean")).read_text()
    definition = re.search(r"^(?:noncomputable )?def .*", target, re.M).group()
    check(definition in (project / definitions).read_text(), code + " definition differs")
    statement = target[target.index("theorem main :"):].split(" := by")[0]
    check(statement + " :=" in source, code + " type differs")
    name = "OMA.S_oeis_" + code.lower() + ".main"
    report = (project / "reports" / exact).read_text()
    check(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in report,
          code + " axiom report differs")
    log = (project / "reports" / replay).read_text()
    check(f"Replaying {count} declarations into an empty kernel environment" in log
          and "Kernel replay passed " + name in log, code + " replay report differs")
    print(f"{code} verified {files} file hashes, the target text and saved reports")
