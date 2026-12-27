# A068869 独立复编源码

本包在 Lean 4.34.1 和 Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` 上完成了无前提原题的复编和空内核重放。完整导入图包含 815 个模块。其中 802 个 OpenAI 模块与同一机器上的另一项目共享编译缓存。源码、版本、祖先依赖和目标文件核验通过后，只读复用这部分产物，另外 13 个模块按依赖顺序独立编译。随后从原题结论遍历真实依赖并在空的 Lean 内核中重新核验。独立重放使用同版本 Lean，并非另一种内核。具体签名、公理集和重放结果见 reports 子目录。
 
Proof.md 有两条数学论证，Lean 使用其中第二条。不含 LTS 题面占位符、题库原题证明或预编译产物。平台锁定 4.33.1 的单文件资格须另行核验。

在独立目录解压源码包后可依次执行

```sh
cd A068869
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build A068869
lake env lean -j1 A068869.lean
python3 -B Check.py
```

最后一个 Lean 命令应显示 `OMA.S_oeis_a068869.main : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a068869.a n ≠ n ^ 2`，且 `ShiftFactorial.signed_comparison` 和主定理均只依赖 `propext`、`Classical.choice`、`Quot.sound`。Python 复算仅用于 Proof.md 第一条路线。第二条的有限段证书已内嵌在 `ShiftFinite.lean`，由 Lean 内核检查。Proof.md 中的 MakeFinite.py 和 Finite.lean 指工作目录的生成器及与本包 ShiftFinite.lean 逐字节一致的源码。

需要按单线程流程从头复编并核验实际证明依赖时，在新目录核验 SHA256SUMS 并执行 `lake exe cache get` 后使用

```sh
lake env python3 -B Serial.py
```

该脚本只使用 Mathlib 的预编译缓存，会从源码逐个编译项目中的 815 个模块，再运行 audit 目录中的类型核验和空内核重放。运行时使用临时目标目录。包内不含任何已编译的 OAI 或本题文件。

如已拥有 [Berish 工程](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan) 的独立干净副本，也可以只把本目录根下五个 Lean 文件复制到该副本根目录，保留原工程的 OAI、Brocard 和工具链，在副本里执行

```sh
lake build Brocard.FiberGlobal OAI.NumberTheory.Beal.Cyclic.LocalEstimate OAI.NumberTheory.Beal.Cyclic.Bridge OAI.NumberTheory.Beal.SpectralBound.Inequality
lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; for f in ShiftSplit ShiftFinite ShiftCost ShiftTarget A068869; do lean -j1 -o "$f.olean" "$f.lean" || exit 1; done'
```

## 题面和作者

题目来自 Alexander R. Povolotsky 的 [OEIS A068869](https://oeis.org/A068869)，文本来源 OEIS Foundation，许可 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)。定义和命题按 [Left to Solve 题面 PR 13815](https://github.com/lefttosolve2/open-math-agents/pull/13815) 抄录，Lean 文件采用 Apache-2.0。素数情形也见 [Value-DD 的归约](https://github.com/lefttosolve2/open-math-agents/pull/64270)。

OAI 下 806 个源文件来自 [OpenAI 的数学形式化库](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI)，Brocard 下 4 个源文件来自 Alex Berish 的上述工程。全部逐文件按原工程 SHA256SUMS 校验，保留许可证和 BerishNOTICE。ShiftCost.lean 把加权法改为扣除 n² 并吸收额外素数代价。ShiftFinite.lean 改造了原工程的 Brocard/Check.lean 及见证生成方案，所有有限段见证均重新计算。新证明不使用上游对 n!+1 的分类定理。
