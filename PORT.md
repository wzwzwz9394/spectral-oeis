# Three OEIS proofs on Lean 4.33.1

The [source tree](Spectral433/) contains a single copy of the common proof library, three independent theorem entry points and the [original target texts](Spectral433/targets/). The [Lean version](Spectral433/verification/LeanVersion.txt) and [nine package revisions](Spectral433/verification/packages.tsv) match the environment used for this port. The Mathlib revision is [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).

| Target and proof | Type check | Declarations replayed | Interface test | Client bytes |
|---|---|---:|---|---:|
| [A068869](Spectral433/A068869.lean) | [Exact](Spectral433/verification/A068869Exact.lean) | 119,098 | [Source](Spectral433/diagnostics/A068869.lean.txt) · [Log](Spectral433/diagnostics/A068869.log) | 50,198 |
| [A247838](Spectral433/A247838.lean) | [Exact](Spectral433/verification/A247838Exact.lean) | 120,973 | [Source](Spectral433/diagnostics/A247838.lean.txt) · [Log](Spectral433/diagnostics/A247838.log) | 175,912 |
| [A373867](Spectral433/A373867.lean) | [Exact](Spectral433/verification/A373867Exact.lean) | 119,009 | [Source](Spectral433/diagnostics/A373867.lean.txt) · [Log](Spectral433/diagnostics/A373867.log) | 52,663 |

## Reproduce the checks

From the repository root, run `python3 -B review433.py` to compare file digests, target text, dependency lists and saved reports offline. This uses Python 3.9 or newer. The following commands perform the full Lean check with Git and Elan. The first cache download requires network access.

```sh
cd Spectral433
lean --version
lake exe cache get Mathlib
python3 -B Rebuild.py replay
```

The [replay program](Spectral433/verification/ReplayAll.lean) loads each project separately, traverses the proof and type, and replays dependencies into an empty Lean environment. It compares both the final type and proof term with the original. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The [logs](Spectral433/verification/Replay.log) come from the local incremental build and three separate replays. The portable script performs a fresh serial build, which can take considerable time. Allow memory for one Lean process with a 10,500 MB limit during replay.

For the separate interface test, run `python3 -B Rebuild.py interface` from the same directory. This rebuilds the sources and tests each `OMA.solution` against the corresponding fixture via `type_of%`. Only this test compiles the official statements with placeholder proofs. The independent entry points above use no such imports. The two large-exponent warnings appear in the linked logs. The interface test allows 12,000 MB per process.

## A bounded shared library proposal

The [spectral inequality](Spectral433/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) and the [cyclic estimates](Spectral433/verification/Verify.lean) are proved from source. The common library consists of 806 OAI modules in [build order with SHA-256 digests](OAI-SHA256SUMS). The SHA-256 of that manifest is `05e9314880afe46ea919edb35041c6e7eacd5e11d29391559a5ceb54efbe7580`. See the [source changes](Spectral433/verification/SharedChanges.diff), [axiom report](Spectral433/verification/SpectralAxioms.log), [license](Spectral433/OAI/LICENSE) and [attribution](Spectral433/NOTICE).

A possible pilot would let maintainers review and rebuild the pinned OAI sources in isolation. Only the exact module imports recorded for [A068869](Spectral433/diagnostics/068869.json), [A247838](Spectral433/diagnostics/247838.json) and [A373867](Spectral433/diagnostics/373867.json) would be available to each respective client. No uploaded binaries are needed. Keep each proof in its own environment. A247838 defines a modified version of the cyclic fiber construction under the same name as the original used by the other entries. Importing the entire library at once would cause a name collision.

The byte counts above omit the final diagnostic `#print axioms` line and exclude the imported library. Current [platform rules](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md) reject these extra imports. The [mechanical merge experiment](Spectral433/diagnostics/FullSpectral.json) for the spectral inequality alone yielded 5,449,238 bytes and 151 static diagnostics. It provides a measurement of this implementation only. None of these tests constitutes platform acceptance.
