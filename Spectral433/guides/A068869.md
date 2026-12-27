# A068869 的数学证明

## 结论与依赖范围

对每个整数 \(n\ge 1\)，\(n!+n^2\) 都不是平方。因此使 \(n!+k\) 为平方的最小非负整数 \(k\) 不等于 \(n^2\)。这就给出了 [OEIS A068869](https://oeis.org/A068869) 中 Povolotsky 猜想的证明，同时得到 [A004664](https://oeis.org/A004664) 的对应结论。以下第一条路线引用公开预印本的一个定理，第二条路线直接引用 Berish 库的加权估计。两条路线都涉及同一类谱高度理论。引用外部定理给出的是数学证明，本文不声称所有依赖均在本项目内独立复编。

## 一条短证法

[Hotta，The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers，定理 1.6](https://hexagonmath.org/pdf/2612.02559v1) 断言，正整数满足 \(n!+a^2=y^2\) 且 \(n\ge10^5\) 时，有 \(n!<a^{38}\)。取 \(a=n\)，该结论与 \(n!\ge n^{38}\) 矛盾。事实上，取前 38 对 \((j,n+1-j)\)，它们彼此不重叠，每对乘积等于 \(n+(j-1)(n-j)\ge n\)。余下的 \(1\le n<100000\) 由下文的模筛逐一排除，独立复算脚本为 [Check.py](Check.py)。这一条路线不用 Hotta 同一论文中关于 310 个三元组的分类结论，不依赖其未附的计算程序。

## 直接使用带符号的加权估计

我们将 Berish 对 \(n!+1\) 的方法推广到 \(n!+n^2\)。下述证明只需检查 \(1\le n<49152\)。它覆盖所有正整数，特别包括素数平方，这一支不能直接代入 [Tariolle 的商分类定理 1](https://arxiv.org/pdf/2612.33466)，因为 \(T(p^2)=p^3\) 而 \((p^2)^2=p^4\)。

**外部定理。** 记 \(v_p\) 为素数赋值，用自然对数。对非负整数 \(s,t\)，定义
\[
 r(s,t)=\begin{cases}
 \min(0,s/6-1) & s>0,\\
 0.46t & s=0,\ t\ge12,\\
 0.44t & s=0,\ 5\le t<12,\\
 0.4t & s=0,\ 3\le t<5,\\
 0 & s=0,\ t<3 .
 \end{cases}
\]
记 \(D_n(U,V)=\sum_{p\le n} r(v_p(U),v_p(V))\log p\)，和遍及素数。若整数 \(X\) 给出 \(U=|X|>1\)、\(V=|X-1|>0\)，两者均整除 \(n!\)，且 \(\log U\ge27\)，则
\[
 D_n(U,V)\le\tfrac13\log U+5.\tag{1}
\]
这是 [Berish 的 SignedBound](https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Brocard/Sharp.lean#L170-L173)。[signed_of_global](https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Brocard/FiberGlobal.lean#L119-L167) 经 [global_of_spectral 和 localBridge](https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Solution.lean#L18-L26) 使用 [OpenAI 的谱高定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean)。这里引用的是估计 (1) 本身，不使用 Brocard–Ramanujan 分类结论。

**提取连续因子。** 假设 \(n\ge49152\) 且 \(n!+n^2=m^2\)。若 \(n=p\) 为素数，\(p\nmid(p-1)!\)，故 \(p!+p^2=p((p-1)!+p)\) 的 \(p\) 赋值是 1，矛盾。对合数写 \(n=ab\)，\(2\le a\le b\)。则 \(b\ge3\)，\((a-1)(b-1)\ge2\)，所以 \(a+b\le n-1\)。由 \(2b\mid b!\)、\(a\mid a!\) 和二项式系数的整性，
\[
 2n\mid a!b!\mid(a+b)!\mid(n-1)!.
\]
于是 \(2n^2\mid n!\)，从 \(n^2\mid m^2\) 得 \(m=ny\)，其中 \(y\) 是奇数且大于 1。令 \(V=(y-1)/2\) 及 \(U=V+1\)。得到
\[
 n!=4n^2UV,\qquad V\ge1,\qquad \gcd(U,V)=1.\tag{2}
\]

**加权损失。** 沿用 [Berish 的权函数及代价界](https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Brocard/Weight.lean)。写 \([x]=\lfloor x\rfloor\)，置
\[
 W(t)=1.30t-[t/2]-2.21[t/3]-0.40[t/4]+0.16[t/6]+0.12[t/12].
\]
它在自然数上以 12 为周期，前 12 项乘以 100 依次为
\(0,130,160,69,59,189,14,144,134,43,73,203\)。
特别地，\(0\le W(t)\le3\)。以 \(\Lambda\) 表示冯·曼戈尔特函数，定义
\[
 C(n)=\sum_{d=1}^{n}W([n/d])\Lambda(d).
\]
在 \(n\ge49152\) 时有
\[
 0\le C(n)\le1.23n+6(1+\log n).\tag{3}
\]
为复核上式，记 \(L(x)=\log([x]!)\)。用 \(L(x)=\sum_{d\le x}[x/d]\Lambda(d)\) 展开得
\(C(n)=\sum c_jL(n/j)\)，其中 \(j=1,2,3,4,6,12\) 对应 \(c_j=1.30,-1,-2.21,-0.40,0.16,0.12\)。
由对数的单调性和积分比较，\(x\ge1\) 时有
\(x\log x-x-\log x\le L(x)\le x\log x-x+1+\log x\)。
因 \(\sum c_j/j=0\)，主项是 \(-n\sum (c_j/j)\log j\)，其系数为 \(\tfrac{49}{75}\log2+\tfrac{7}{10}\log3\)。以 \(\log2<0.694\)、\(\log3<1.10\) 代入得到主项小于 \(1.23n\)，误差不超过 \(\sum |c_j|(1+\log n)<6(1+\log n)\)。

对每个素数 \(p\le n\)，记 \(s=v_p(U),t=v_p(V),k=s+t\)。因 \(st=0\)，代入定义，直接核对 \(0\le k<12\) 可得
\[
 0.46k\le r(s,t)+r(t,s)+W(k).
\]
若 \(k\ge12\)，去掉 \(W(k)\) 仍成立。我们主张有
\[
 0.46k\le r(s,t)+r(t,s)+W([n/p])+3v_p(n).\tag{4}
\]
当 \(p\mid n\) 时，\(3v_p(n)\ge3\ge W(k)\)，故成立。当 \(p\nmid n\) 时，若 \([n/p]\ge14\)，由 (2) 得 \(k=v_p(n!)-v_p(4)\ge12\)。若 \([n/p]<14\)，则 \(p>n/14>14\)，从而 \(p^2>n\)，且 \(p\nmid4\)。此时 \(k=[n/p]\)，证明了 (4)。

将 (4) 乘 \(\log p\) 后对 \(p\le n\) 求和。由 (2)，\(U,V\) 的质因子都不超过 \(n\)。包含所有素数幂的 \(C(n)\) 至少等于只在素数上计的代价，故
\[
 0.46\log(UV)\le D_n(U,V)+D_n(V,U)+C(n)+3\log n.\tag{5}
\]
额外的 \(3\log n\) 正是本题除去 \(n^2\) 后处理全部例外素数所需的代价。
若 \(\log(UV)>60\)，则 \(U\le2V\) 给出 \(2\log V>60-\log2\)，从而 \(V>1\) 且 \(\log U\ge\log V>27\)。对 \(X=U\) 及 \(X=-V\) 分别使用 (1)，代入 (5) 得
\[
 (0.46-1/3)\log(UV)\le C(n)+3\log n+16.\tag{6}
\]
若 \(\log(UV)\le60\)，则左端至多 7.6，而右端至少 16，故 (6) 同样成立。

**排除尾段。** 由 (2)、(3)、(6) 和 \(\log(n!)\ge n\log n-n+1\)，以 \(c=19/150=0.46-1/3\) 得
\[
 c(n\log n-n+1-2\log2-2\log n)\le1.23n+22+9\log n.
\]
利用 \(\log n\ge\log49152>10.79\)，以及 \(\log n\le n/4096+8\)（对 \(n/4096\) 使用 \(\log x\le x-1\)），得到
\[
 \bigl(9.79c-1.23-(9+2c)/4096\bigr)n
 \le 22+8(9+2c)+c(2\log2-1).
\]
左侧大于 380，右侧小于 97，矛盾。所用对数常数也可由 \(49152=3\cdot 2^{14}\)、\(0.6931<\log 2<0.6932\) 和 \(1.0986<\log3<1.0987\) 验证。

## 验证有限段和原题

有限模筛的原理是，对每个下标找一个 \(p\equiv3\pmod4\) 的素数及整数 \(t\)，使
\[
 (n!+n^2)t^2\equiv-1\pmod p .
\]
若 \(n!+n^2=m^2\)，则 \((mt)^2\equiv-1\pmod p\)，不可能。独立程序 [Check.py](Check.py) 用逐一试除保证素性并逐项检查。另一套 工作目录中的 MakeFinite.py 和 [ShiftFinite.lean](ShiftFinite.lean) 为第二条路线生成并核验压缩见证。Lean 的下降法甚至只需 \(p\equiv3\pmod4\)，不依赖外部素性判断。首项 \(1!\) 的模余数是 1，窗口相连时逐个核对同一端点的模余数。最后一个窗口检查到 49151。

为避免依赖任何一组预先给出的逐项证书，还可用下列固定参数直接验证第一条路线的全部有限段。这是工作目录中 `Short.lean` 的 19,175 字节内核检验。取参数集合
\[
\begin{aligned}
L=\{&(25,29,35),(26,29,34),(26,31,32),(29,29,31),\\
    &(25,25,40),(23,32,35),(26,29,35),(28,28,34),\\
    &(22,28,41),(25,25,41),(25,26,40),(22,34,35),\\
    &(23,31,37),(26,28,37),(25,31,35),(25,32,34)\}.
\end{aligned}
\]
记 \(d=4abc+3\)，\(M=\prod_{(a,b,c)\in L}d\)。从 \(f=1\) 开始，逐次令 \(z=f+n^2\)，尝试每组参数所给的
\[
 t=\bigl(((z\bmod d)^a\bmod d)^b\bmod d\bigr)^c\bmod d .
\]
找到一个 \(d\mid M\) 且 \(d\mid zt^2+1\) 的参数后，更新 \(f\leftarrow (n+1)f\bmod M\)，进入下一轮。由于 \(f\equiv n!\pmod M\)，每次成功都排除了相应的平方。对每个 \(n=1,\ldots,99999\) 均成功，前 24 个核验窗口各覆盖 4096 项，末个窗口覆盖剩余 1695 项。

这里可完全不假设 \(d\) 为素数。假定有最小的 \(d\equiv3\pmod4\) 满足 \(d\mid x^2+1\)。取 \(x\) 或 \(-x\) 模 \(d\) 的偶数代表元 \(0\le y<d\)，这是可行的，因为 \(d\) 为奇数。则 \(e=(y^2+1)/d\) 是小于 \(d\) 的正整数，又有 \(de\equiv1\pmod4\)，故 \(e\equiv3\pmod4\)。它同样整除 \(y^2+1\)，与最小性矛盾。

最后，令 \(f=n!\)。因 \(f\ge1\)，集合 \(\{k\in\mathbb N:f+k\text{ 为平方}\}\) 至少含 \(f^2-f\)，故其自然数下确界属于集合。若 \(a(n)=n^2\)，就得到已经排除的平方。这里不需要由平方反推最小性，也不需用相邻平方间距。\(n=1\) 时 \(a(1)=0\)，而 \(n=0\) 不在原题范围。
