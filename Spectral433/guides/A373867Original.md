# A373867 independent Lean replay

The target is the classification of off-diagonal perfect powers among Leyland numbers for natural inputs greater than 1. The two solutions with the smaller base first are (2, 4) and (2, 6). The entry point is `A373867.lean`. It imports the original spectral inequality and applies the reduction in `A373867/Classification.lean`. No open problem module or conjectural placeholder is imported.

The proof was verified with Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The manifest pins all dependencies. The project is a separate replay package. A checker restricted to Lean 4.33.1 and one 512 KiB file cannot accept this package.

## Verified result

The theorem `OMA.S_oeis_a373867.main` compiled with the exact official type. It has no extra hypothesis. The independent check replayed 118,867 reachable declarations with 3,786,292 references into an empty Lean kernel environment. The theorem type and proof term agreed with the originals after replay. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. No unsafe or partial declaration was reachable. The dependency traversal included `OAI.NumberTheory.Beal.Spectral.inequality`, the local estimate, the height bound and the finite verification.

See the [exact goal and axioms](reports/Exact.log), [replay transcript](reports/Replay.log), [verification summary](reports/Verification.json) and [source and object hashes](reports/Build.tsv). The import graph contains 799 unmodified OAI files and 12 project files. The proof refers to declarations from 779 of the OAI files and all 12 project files. The local build used verified shared OAI artifacts and private outputs for the project files. All 12 compiled without warnings. The command below rebuilds every project module from source.

## Verification

Starting from a clean copy with the indicated toolchain available, use

```sh
lake exe cache get
lake env python3 -B Serial.py --replay
```

The serial verifier checks the source manifest, compiler revision and Git dependency pins, then compiles all reachable project modules. It compares the theorem with the official target and unfolds the definition of perfect power. Finally it traces the declarations reachable from the conclusion and replays the dependency closure in a fresh kernel environment. Require success of every stage. The only foundational axioms expected are `propext`, `Classical.choice` and `Quot.sound`.

For compilation alone, use `lake build A373867` after obtaining the cache. The serial command above performs the additional independent kernel check.

## Mathematical argument

The estimates are in `Ratios`, `Places`, `Height`, `Normalize` and `Tail`. The finite search in `PowerTest`, `Rows`, `Bands`, `Combine` and `All` uses Lean kernel reduction. Its code does not need the accompanying Python scripts or trust any imported numerical results. `Proof.md` gives a Chinese mathematical account, including an independent integer calculation. To rerun the latter use `python3 -B Check.py`. A separate check on the tighter range uses `python3 -B CheckSmall.py`.

## Sources

* [OEIS A373867](https://oeis.org/A373867) by Gonzalo Martínez, OEIS Foundation, CC BY-SA 4.0. The official statement credited to @azmiozgen is from [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/9af837fe45428584006e51719a24d6ce5fa8f8e9/statements/oeis-a373867.lean). Its predicate and theorem type appear in `audit/Target.txt`.
* The OAI modules are unmodified sources from [OpenAI's mathematical formalizations](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI), obtained via [Alex Berish's Brocard–Ramanujan repository](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan). See `OAI/LICENSE` and `Brocard NOTICE.txt`. The dependency inspector adapts Berish's replay program. The unit, local and envelope arguments in our client draw on [OpenAI's DegreeSixBound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean), Apache-2.0. The client files identify the adaptations. The license texts accompany the upstream code. The cyclic cover infrastructure comes from the Beal proof. In particular `Cyclic.Global Shape.Local` is instantiated with a quadratic ratio and frequency parameter 2.
* Minh Khoa Pham's [Corollary 7.1](https://hexagonmath.org/pdf/2612.02660v1#page=14) addresses the same question under the spectral input identified in Remark 1.1. We use the elementary gcd normalization. Our proof supplies a different local comparison and a new finite checker. No code, assertion or result from that preprint is imported.
