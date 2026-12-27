# A247838 independent Lean proof

Theorem `OMA.S_oeis_a247838.main` establishes both conclusions in the official statement. It takes no additional assumption. The predicate and theorem type agree verbatim with the official source. The original conjecture file is never imported. This independent build uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. A separate 4.33.1 single-file checker cannot consume this project directly.

All 832 project modules were compiled locally on macOS arm64. The two deprecation warnings concern if_pos and if_false and are recorded in reports/warnings.log. The final theorem depends on propext, Classical.choice and Quot.sound. The dependency traversal found no unsafe or partial declarations. The reachable declarations were also replayed in an empty Lean kernel environment.

Run from the unpacked project root with the pinned Lean toolchain, Git, Python 3 and Mathlib cache access.

```sh
lake exe cache get
lake env python3 Serial.py
```

The project was compiled with a 6400 MB Lean limit per file. The optional kernel replay raised that limit to 9600 MB after the first attempt hit the memory limit on a finite certificate. The serial script verifies the file digests and package revisions, compiles the imported project files in order, checks the exact type, prints axioms and audits the reachable declarations. Add `--replay` to the second command to replay the dependency closure in an empty kernel environment. Alternatively, build the Lean library with `lake build A247838` and check `lake env lean audit/Exact.lean`. The report file reports/replay-memory.log preserves the initial memory failure. The successful check appears in reports/replay.log. The independent audit code adapts Alex Berish’s Replay.lean, with source and license identified in audit/Inspect.lean.

The 802 files in OAI are unmodified [OpenAI mathematical formalizations](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI), Apache-2.0, sourced via [Alex Berish](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan). See OAI/LICENSE and Brocard NOTICE.txt. The local Port file adapts only the two fiber files to accommodate the zero test. The signed specialization also draws on Berish’s work.

The [official statement and earlier reductions](https://github.com/lefttosolve2/open-math-agents/tree/e968926c1fa1ed38b3777caa08125004b086b9e6) and [OEIS A247838](https://oeis.org/A247838) are attributed in A247838/Premise.lean and A247838/Cases.lean. OEIS data are CC BY-SA 4.0. The upstream Lean code is Apache-2.0. See Proof.md for the two mathematical arguments. Mentions there of the 4.33.1 bridge, auxiliary reductions and audit logs refer to the companion workspace. The independent package imports the original 4.34.1 bridge directly.
