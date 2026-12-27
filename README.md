# Spectral bounds for three OEIS problems

[Lean 4.33.1 port and reproduction guide](PORT.md) · [Source](Spectral433/) · [Kernel replay](Spectral433/verification/Replay.log) · [v1.1.0 release](https://github.com/wzwzwz9394/spectral-oeis/releases/tag/v1.1.0)

The three projects below retain the original 4.34.1 proofs. The [4.33.1 project](Spectral433/) puts the common library in one place and checks each target separately. Both versions are independent builds. Platform review is tracked in [open-math-agents #385667](https://github.com/lefttosolve2/open-math-agents/issues/385667).

## Original Lean 4.34.1 projects

**Lean 4.34.1 · [A068869](https://oeis.org/A068869) · [A247838](https://oeis.org/A247838) · [A373867](https://oeis.org/A373867)**

How far is a factorial from the next square? When can applying the sum-of-divisors function twice yield a prime? Which sums of two interchanged powers are themselves perfect powers?

The proofs use a common [spectral inequality](A068869/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) from OpenAI's mathematical formalizations. Each project imports its proof and supplies the remaining arithmetic estimates and finite checks. The three final theorems have no added hypotheses.

| Problem and exact Lean theorem | Result | Proof guide | Kernel replay |
| --- | --- | --- | ---: |
| [A068869](A068869/A068869.lean) | For every positive $n$, the least nonnegative $k$ making $n!+k$ square differs from $n^2$. | [Factorial shifts](A068869/Proof.md) | [119,058 declarations](A068869/reports/replay.log) |
| [A247838](A247838/A247838.lean) | If $k>0$ and $\sigma(\sigma(k))$ is prime, then $k$ is a product of distinct Mersenne primes and the resulting prime is Mersenne. | [Iterated divisor sums](A247838/Proof.md) | [120,830 declarations](A247838/reports/replay.log) |
| [A373867](A373867/A373867.lean) | For integers $1<x<y$, the number $x^y+y^x$ is a perfect power exactly for $(2,4)$ and $(2,6)$. | [Leyland numbers](A373867/Proof.md) | [118,867 declarations](A373867/reports/Replay.log) |

Each project has its own Lake manifest, dependency sources and audit program. This allows each directory to be built separately. The mathematical guides are in Chinese. Earlier conditional arguments mentioned in the guides are intermediate steps.

## Verification

The recorded runs replayed the declarations reachable from each final theorem in an empty environment using the same Lean kernel. The three axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. Inspect the reports for [A068869](A068869/reports/exact.log), [A247838](A247838/reports/exact.log) and [A373867](A373867/reports/Exact.log).

The [reference statements](targets) are text fixtures outside Lean's import graph. The projects address the formal targets for [A068869](https://lefttosolve.com/p/oeis-a068869), [A247838](https://lefttosolve.com/p/oeis-a247838) and [A373867](https://lefttosolve.com/p/oeis-a373867). This independent release makes no claim of acceptance by the Left to Solve Lean 4.33.1 single-file checker or of priority.

From the repository root, check hashes, target text and stored reports offline with Python 3.9 or later.

```sh
python3 -B check.py
```

To verify the proofs themselves, install Git and Elan and allow network access for the pinned Mathlib packages and cache. Run any one of the following lines from the repository root. The checks are serial and can take considerable time. The A247838 replay allows up to 9600 MB for Lean.

```sh
(cd A068869 && lake exe cache get && lake env python3 -B Serial.py)
(cd A247838 && lake exe cache get && lake env python3 -B Serial.py --replay)
(cd A373867 && lake exe cache get && lake env python3 -B Serial.py --replay)
```

Details of the reference runs, cache use and individual build options appear in [A068869](A068869/README.md), [A247838](A247838/README.md) and [A373867](A373867/README.md). All three pin [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).

## Sources and license

The projects build on [OpenAI's formalizations](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI) and [Alex Berish's Brocard–Ramanujan project](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan). See [NOTICE](NOTICE) and the individual project notes for prior work and adaptations. Original code is released under [Apache-2.0](LICENSE). Upstream notices and licenses are preserved.
