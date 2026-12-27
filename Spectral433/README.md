# 三道 OEIS 原题的 Lean 4.33.1 移植

本包从 [Lean 4.34.1 版](https://github.com/wzwzwz9394/spectral-oeis/tree/baf53a46c4044cad47e03ee8973f5c599d4b6c92) 迁回 Lean 4.33.1。三个证明共用随包附带的 OpenAI 数学形式化源码，外部只需标准 Lean 工具链与锁定版本的 Mathlib 及其依赖。原版目录结构及参考文献见 guides 下的原项目说明。各文件相对原版的改动与摘要见 [sources.tsv](verification/sources.tsv)。

| 题号 | 结论 | 证明入口 | 类型核对 |
|---|---|---|---|
| [A068869](https://lefttosolve.com/p/oeis-a068869) | 对每个正整数 n，使 n! + k 为平方数的最小非负整数 k 不等于 n²。 | [A068869.lean](A068869.lean) | [Exact](verification/A068869Exact.lean) |
| [A247838](https://lefttosolve.com/p/oeis-a247838) | 若正整数 k 的二次迭代约数和为素数，则 k 是不同梅森素数的乘积，且所得素数为梅森素数。 | [A247838.lean](A247838.lean) | [Exact](verification/A247838Exact.lean) |
| [A373867](https://lefttosolve.com/p/oeis-a373867) | 对 1 < x < y，x^y + y^x 是完全幂当且仅当 (x,y) 为 (2,4) 或 (2,6)。 | [A373867.lean](A373867.lean) | [Exact](verification/A373867Exact.lean) |

共用定理 [OAI.NumberTheory.Beal.Spectral.inequality](OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) 给出证明所需的谱不等式。原题定理名称均为相应命名空间下的 main。targets 目录保存 Left to Solve 的原始题面文本，证明没有导入带占位符的题面。A068869 使用内部生成模证书的紧凑实现，文章中早期有限段的做法可另作参考。

## 离线核对

在本目录运行以下命令，校验文件摘要、导入顺序、关键定义和最终命题文本。Python 检查本身不执行 Lean 证明。

```sh
python3 -B Rebuild.py check
```

## 从源码复编

准备 Git、Python 3.9 或更高版本以及 Elan。从解压后的干净目录运行以下命令。首次获取锁定依赖及缓存需要联网。串行编译会花较长时间，并需为内核重放预留足够内存。

```sh
lean --version
lake exe cache get Mathlib
python3 -B Rebuild.py replay
```

复编脚本会核对 Lean 提交和 Lake 各依赖版本，在空的临时输出目录内按 [模块顺序](verification/modules.txt) 编译 806 个共用模块和 51 个原题模块，再分别检查三个最终命题。最后的 [ReplayAll](verification/ReplayAll.lean) 会从每个证明的类型和证明项遍历实际依赖，检查公理，并分别在同版 Lean 的空环境中重放各自依赖。A247838 使用为该题修改的 Fiber 定义，与其他两题所用原版同名。请分别导入三个入口，在同一文件导入三个入口会发生名称冲突。若只需遍历而不重放，将 replay 替换为 inspect。复编不需要先安装 OAI、Brocard 或其他自定义库。

本地参考运行采用相同工具链和证明源码，使用可断点的多进程编译及独立的终端检查。共用模块中 193 个有修改，见[改动对照](verification/SharedChanges.diff) 和[模块摘要](verification/SharedModules.tsv)。另可查看[谱不等式的独立接口](verification/Verify.lean)及[公理报告](verification/SpectralAxioms.log)。随包脚本提供在其他机器完整串行复编的方法。本次没有在归档内额外重跑一次全部串行编译。

## 验证范围

[重放日志](verification/Replay.log) 和 verification 下各原题的公理报告来自锁定工具链的独立工程。空环境重放使用同一个 Lean 内核。平台另有单文件、导入、文件大小及运行时间约束。该工程没有获得 Left to Solve 原题验收或计分。

原项目和上游的许可与来源见 [NOTICE](NOTICE)、[LICENSE](LICENSE)、[OAI/LICENSE](OAI/LICENSE)、[BerishNOTICE](BerishNOTICE) 和 [OpenMathAgents-NOTICE.txt](OpenMathAgents-NOTICE.txt)。


## 与官方题面对接

使用以下可选命令重新编译工程，测试三份单独的 OMA.solution 声明。这个测试另外编译 targets 里的平台原题文件，沿用原题文件中的占位目标。证明通过 type_of% 引用目标的类型，证明项不使用占位目标。单独运行每个客户端时，可在 diagnostics 中核对相应源码和公理检查日志。原题占位声明不进入上面的独立内核重放。

```sh
python3 -B Rebuild.py interface
```

这三份客户端分别合并自同题的源文件，保留 OAI 模块导入。来源与许可沿用未合并版，详见各源码和 NOTICE。A247838 和 A373867 各有一次大指数化简的警告，证明均通过公理检查。静态投稿检查使用去掉末尾 #print 行的版本。

## 平台格式测试

在本地按[官方贡献说明](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md)检查过两种方案。两种都未提交。

* 各题分别保留外部 OAI 导入时，提交文件在固定题面导入后还会导入非 Mathlib 模块。[A068869](diagnostics/068869.json)、[A247838](diagnostics/247838.json)、[A373867](diagnostics/373867.json) 中记录了静态检查结果。
* 仅将谱不等式及所导入的 774 个共用模块按顺序拼入一份源码，得到 [5,449,238 字节](diagnostics/FullSpectral.json)，尚未加入任何一道题的专用证明。该实验文件超过默认的 524,288 字节上限，也超过可申请的 4,194,304 字节上限。代码模式静态检查还报告了 151 项问题，包括属性、选项及自定义语法。此测试没有把拼接文件当作可编译证明。可达代码的[缩减估算](diagnostics/compact.json)仅评估现有实现，不给出其他数学证明长度的下界。

共享证明已随包提供，在独立工程内不需要预先安装自定义库。若将来平台允许导入已审核的共享证明库，可优先复用这里的源码和依赖报告。
