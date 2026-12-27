# A247838 on Lean 4.33.1

The [proof](UnifiedA247838.lean) imports only Mathlib and [the original statement](OMAStatements/S_oeis_a247838.lean). It has 4,193,311 bytes. SHA-256 is `244a0a324ac282b08324a0ebfb187666a62753465efa84aeb5a055fb8730c828`.

[Compiler output](evidence/proof.log) and [timing](evidence/proof.json) record a successful standalone local build in 910.220 seconds with 6 warnings. A separate Lean process [reports](evidence/audit.log) only `propext`, `Classical.choice` and `Quot.sound` for `OMA.solution`. The reference statement has the platform's placeholder. The proof takes its type and supplies an independent proof term. The platform's [ordinary lint](evidence/lint.json) rejects the file for exceeding 512 KiB. Platform verification remains pending.

## Reproduce

Run these commands in this directory with Elan, Git, Python 3 and internet access for the pinned Mathlib cache. Use a fresh directory for each build. Allow space for the Mathlib cache and the locally compiled proof. The records exclude package installation time. No compiled files are supplied.

```sh
python3 -c "import hashlib,pathlib; rows=[line.split('  ',1) for line in open('SHA256SUMS').read().splitlines()]; assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for h,f in rows)"
lake exe cache get
lake env bash -eu -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  export LEAN_NUM_THREADS=1
  lean -j1 -M12000 -DautoImplicit=false -DrelaxedAutoImplicit=false -o OMAStatements/S_oeis_a247838.olean OMAStatements/S_oeis_a247838.lean
  lean -j1 -M12000 -o UnifiedA247838.olean UnifiedA247838.lean
  lean -j1 -M12000 Audit.lean
'
```

## Size and provenance

This is the smallest standalone version we have verified. The measured minimum allowance is 4096 KiB, rounding this file up to a whole KiB. The shared spectral development alone occupies 3,909,023 bytes before the final applications. We traced the dependencies, removed unused declarations, expanded custom tactics into Lean proofs, merged the required modules, shortened names and compacted whitespace. The source contains the proof terms directly. For the readable modular sources, replay records and attribution, see [the Lean 4.33.1 port](https://github.com/wzwzwz9394/spectral-oeis/tree/ec89e1267e8e3f1bd0e6db341db05e2ace62b687), [NOTICE](NOTICE) and [licenses](licenses).
