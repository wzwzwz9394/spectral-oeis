# A373867 数学证明

**结论与核验层级。** 对所有正整数 $1<x<y$，$x^y+y^x$ 为完全幂当且仅当 $(x,y)=(2,4)$ 或 $(2,6)$。下文是引用外部数学定理并使用有限整数计算的纸笔证明。核心外部输入为 [OpenAI，Beal 工程中具体的循环高度不等式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean)，其证明来自同版本谱不等式。本文逐项说明实例化过程。独立 Lean 工程的核验记录与重放方法见随包 README.md。这个数学证明本身不构成平台已验收的单文件证明。

题目来自 [OEIS A373867](https://oeis.org/A373867)，原录入者 Gonzalo Martínez，Lean 题面署名 @azmiozgen。已知两例直接给出 $2^4+4^2=2^5=32$ 和 $2^6+6^2=10^2=100$。以下排除其余解。

## 1. 一个有限的整数检验及初等下界

假设 $S=x^y+y^x=z^r$，$r\ge2$，且输入不是两例之一。取
$$
d=\gcd(x,y),\quad u=x/d,\quad v=y/d,\quad M=\operatorname{lcm}(x,y)=uy,
\quad g=\gcd(x^y,y^x).
$$
把 $x^y/g,y^x/g$ 按降序排为 $A,D$，记 $C=A+D=S/g$。于是 $A,D,C$ 两两互素，$A\ge C/2$，$A<C$。有
$$
C>u^y,\qquad C>M^{398}. \tag{1}
$$

第一式因为 $g\mid\gcd(x^y,y^y)=d^y$。这个初等观察也见 [Pham，Corollary 7.1 的证明](https://hexagonmath.org/pdf/2612.02660v1#page=14)。第二式的证明分两段。

* $y\ge6144$ 时，$2^y>(2y)^{398}$，且 $2^y>y^{400}$。起点用 $6144<2^{13}$，归纳用 $(1+1/y)^k\le\sum_{j=0}^k(k/y)^j<(1-k/y)^{-1}<2$，其中 $k=398,400$。若 $u\ge2$，由 $u^{y-398}\ge 2^{y-398}>y^{398}$ 即得。若 $u=1$，则 $y=kx$，$k\ge2$，$M=y$，并且 $C>x^y/y^x=(x^{k-1}/k)^x$。$x=2$ 时右边为 $2^y/y^2>y^{398}$。$x\ge8$ 时由 $k=2$ 开始归纳得 $x^{k-1}\ge k2^k$，因为右侧的相邻比至多是 3。$3\le x\le7$ 时 $k\ge16$，从 $3^{15}>16\cdot 2^{16}$ 作同样归纳。所以 $x\ge3$ 时右边至少为 $2^y$。
* 对 $2\le x<y<6144$，运行 `python3 -B Check.py`，记录为 `Check.log`。其中 18,329,582 对由二分阈值确认 $y>398$ 且 $u^{y-398}>y^{398}$，123,243 对用 $g=\gcd(x^v,y^u)^d$ 直接确认 $S>g M^{398}$。余下 406,186 对进行了完全幂判定，只有已知两例。三项合计 18,859,011 对，恰等于 $6142\cdot6141/2$。前两类只需大小检验。

完全幂判定只用精确整数。只须测试素数指数 $p$，因为任意 $r\ge2$ 有素因子。由 $S<2\cdot8192^{6144}$，指数至多为 $13\cdot6144$。对每个小于 128 的素数，若其在 $S$ 中有正赋值，则候选 $p$ 必须整除该赋值。若全部赋值都为零，所有可能的底数至少为 128，故 $p\le\lfloor\log_2 S\rfloor/7$。$p=2$ 用整数平方根复核。对奇素数 $p$ 先用试除验证辅助素数 $q=ap+1$，检验 $S^a\bmod q$ 是否为 0 或 1。费马小定理保证这一步不会排除真解。通过筛选的输入再用整数二分搜索正根，严格上界为 $2^{\lceil\mathrm{bitlength}(S)/p\rceil}$，最终取幂回代。

以下只用 (1) 和三个简单的素因子性质。令 $B=xy$，对任意素数 $p$ 记
$$
a=\nu_p(A),\quad b=\nu_p(B),\quad c=\nu_p(C),\quad f=\nu_p(D).
$$

1. 若 $a>0$ 或 $f>0$，则 $b\ge1$。
2. $a,f$ 均不可能为 1。若 $d=1$，两数分别为 $x^y,y^x$。若 $d\ge2$，两数都是 $d$ 次幂，因为 $g=\gcd(x^v,y^u)^d$。
3. 若 $c=1$，则 $b\ge1$。否则 $p\nmid g$，而 $\nu_p(S)=1$ 与 $S=z^r$ 矛盾。

## 2. 外部高度不等式与代入

采用 [Cyclic.Global](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean)、[Shape.Local](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Local.lean) 与 [Cover 中的常数](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Cover.lean) 的原定义。具体上游定理是
`global_of_spectral Spectral.inequality localBridge`。同一组合见 [Beal/Main.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Main.lean)。本证明用的是高度不等式，比尔猜想的结论本身不作为输入。

在代数闭包内取 $U^2=C,V^2=A$。对 `Global` 取形状 hex，$n=3,e=1$，选 $w^2+w+1=0$，频率参数 $q=2$，索引集为单点。令
$$
X=U+V,\quad Y=U-V,\quad t=X/Y,\quad R=\{t,t^{-1}\}.
$$
因为 $XY=D>0$，$X-Y=2V\ne0$，$X+Y=2U\ne0$，所以 $R$ 避开 $0,1,-1$。任一共轭仅可能改变 $U,V$ 的符号，故 $R$ 在所有共轭及求逆下封闭。这比 `inverseStable` 要求更强。

设 $w_2=\mathbf 1_{p=2}$，$w_3=\mathbf 1_{p=3}$。局部目标值、公共赋值上界、无穷处上界取为
$$
G_p=\tfrac9{25}a-b-w_2-w_3,\qquad K_p=w_2,\qquad
L=\tfrac13\log C+2\log2.
$$

这两个素数函数均只有有限支撑。每个复嵌入下 $|X|,|Y|\le2\sqrt C$，故 $\log(|X|^{2/3}+|Y|^{2/3})\le\tfrac13\log C+\tfrac53\log2\le L$。由 (1)、$M\ge3$ 知 $L\ge9+\log2=9+\sum K_p\log p$。

第 3 节证明每个素数和每个 $p$ 进嵌入均满足
$$
\texttt{Shape.Local}\ (\mathrm{hex},p,2,t,G_p),\qquad
0\le \tfrac23\min(\nu_p(X),\nu_p(Y))\le K_p.
$$
因此 `Global` 的局部见证可直接取 $G_p$。全部前提满足后，它给出
$$
\frac9{25}\log A-\log B-\log2-\log3
\le L+\tfrac12\log3+\max(0,\log3+6\log2-4.83).\tag{2}
$$
这里 $|R|=2$，$\mathrm{budget}(2)=6\log2-4.83$，$\mathrm{hex.delta}=\frac12\log 3$。

## 3. 逐素数核查

本节用 [Jets](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets.lean) 中的精确谓词。$J(s;h,k)$ 表示 `JExact s h k`，即赋值恰为 $h$ 且满足该文件定义的全称 jet 下界 $k$。$J_\ge$ 表示赋值只要求下界的 `JBound`。使用的加减乘除、开方和整数嵌入规则来自 [Jets/Algebra](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets/Algebra.lean)、[Jets/Cast](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets/Cast.lean) 与 [Jets/Peel](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets/Peel.lean)。

对正整数 $N$，$k=\nu_p(N)$，有 $J(N;k,k-1)$ 及 $J_\ge(N;0,0)$。由 `JExact.of_pow`，
$$
J(\sqrt N;k/2,k/2-1-w_2).
$$
若 $k=0$，用 $J(N;0,0)$ 代入同一规则得到更强的 $J(\sqrt N;0,-w_2)$。若 $k\ge2$，同样有 $J_\ge(\sqrt N;0,-w_2)$。两者适用于任一根的任一嵌入。

对 hex 的非活跃判据，若 $J(t;m,m-\lambda)$ 且 $\lambda\ge0$，可给出任何不超过
$$
\min(-w_3/2,-w_3/2-\lambda+|m|/3)
$$
的目标值。这是 `Shape.Local.inactive` 的直接展开。

### 3.1 当 $p\mid D$

此时 $f\ge2$ 且 $a=c=0$。对 $U^2-V^2=D$ 用 `JExact.peel_sq`。它的各条件为 $J(D;f,f-1)$、$J(V;0,-1)$、$\nu_p(2)=w_2$、$w_2<f$、$w_2\le f-w_2$，均已满足。于是 $X,Y$ 的赋值按某种顺序是 $f-w_2,w_2$，且各自 jet 下界等于赋值减 1。由 `JExact.div_loss` 得 $J(t;m,m-1)$。非活跃判据至少给出 $-1-w_3/2\ge G_p$，因为 $b\ge1$。公共赋值项为 $2w_2/3$。

### 3.2 当 $p\nmid AD$

此时 $a=f=0$。由 $c=1\Rightarrow b\ge1$，开方规则给出 $U,V$ 都满足 $J_\ge(\cdot;0,-w_2-b)$。因此 $X,Y$ 也满足这一界。因 $XY=D$ 为单位，两者的赋值均为 0，公共赋值项为 0。相除得 $J(t;0,-w_2-b)$，由非活跃判据即得目标。

### 3.3 当 $p\mid A$

有 $c=f=0$，$b\ge1$，$h=a/2\ge1$。与前一段同理有 $J(X;0,-w_2),J(Y;0,-w_2)$，公共赋值项为 0。另有 $J(V;h,h-1-w_2)$。乘以 2 时使用 $J(2;w_2,w_2-1)$，乘积的 jet 下界为
$$
\min(w_2+h-1-w_2, h+w_2-1)=h-1.
$$
除以 $Y$ 后仍至少为 $h-1$。于是
$$
J_\ge(t-1;h,h-1),\qquad t-1=2V/Y.
$$

若 $p=3$ 且 $h<5/2$，由 $a$ 为整数知 $a\le4$，故 $G_p\le 36/25-2<-1/2$。此时 $J(t;0,0)$，非活跃判据已经足够。

其余情况取短标志，即 `short=true`，$s=h-1-3w_3/2\ge0$。有 $w_3/2<h-w_3$，且短标志深度为 $h-3w_3/2=s+1$。在 [Local.scaled](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Score.lean) 中取缩放 $s$、斜率参数 1、单位得分 $18/25$。单位得分要求可直接验证
$$
\operatorname{score}(2,\log(4/3)/4,1,1)
=2\big((3/4)^{1/8}\sqrt2-1\big) >18/25,
$$
因为括号中减去 1 以前的正数的八次方是 12，而 $(34/25)^8<12$。故允许的目标至少为
$$
w_3+\tfrac{18}{25}s
=\tfrac9{25}a-\tfrac{18}{25}-\tfrac{2}{25}w_3\ge G_p.
$$
三种情形穷尽所有素数。

## 4. 矛盾

由 $B=xy\le M^2$、$A\ge C/2$ 和 (2) 得
$$
\tfrac2{75}\log C
\le 2\log M+\tfrac{84}{25}\log2+\tfrac32\log3+
\max(0,\log3+6\log2-4.83)
<2\log M+5.
$$
最后用 $\log 2<0.70$、$\log3<1.10$。而 (1) 给出左边大于 $\frac{796}{75}\log M$，与 $\log M\ge\log3>1$ 矛盾。故不存在额外解。

## 来源与复核边界

* [Pham 的同题推论 7.1](https://hexagonmath.org/pdf/2612.02660v1#page=14) 及其 Remark 1.1 明列谱论前提。本证在归一化后直接给出了新一组循环高度不等式的代入和逐素数检验。没有假定 Pham 的推论或其 Kummer 估计。
* 上游的三个接口分别见 [SpectralBound/Inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean)、[Cyclic/LocalEstimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean) 和 [Cyclic/Bridge](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Bridge.lean)。上游 OpenAI 代码为 Apache-2.0。等式 (2) 的应用是本题需要另行检查的地方。
* 对有限段计算不引入浮点数。未导入或执行 Pham 附件脚本。复核方法为独立运行本目录 `Check.py`，并检查 `Check.log` 的三个分流计数与两个命中结果。

## 5. Lean 有限检查的独立路径

上面第一节的 Python 计算为纸笔稿提供独立核查。Lean 证明不依赖该程序、输出或外部计算结果。它先用第 2 至 4 节的推导取得 $\frac{2}{75}\log C\le\log(xy)+5$。如果 $\log C<30$，这一步显然成立，无须调用外部高度不等式。取指数得
$$
C\le 2^{271}(xy)^{38}
$$
，因为 $271\log 2>187.5$。另有 $2^y\le C y^7$。确实，$x\nmid y$ 时 $u\ge2$。$x\mid y$ 且 $x\le7$ 时 $C>x^y/y^x\ge2^y/y^7$。$x\mid y$ 且 $x\ge8$ 时用第一节的归纳即可。因此 $2^y\le2^{271} y^{83}$。对 $\log(y/1024)$ 用 $\log w\le w-1$，把上界代回后得到
$$
(\log 2-83/1024)y\le1101\log 2-83.
$$
左侧的系数为正，若 $y\ge1152$ 则 $51\log 2\le83/8$，与 $\log 2>1/2$ 矛盾。因此 $y<1152$。

有限检验用 $u=x/d,v=y/d$，$d=\gcd(x,y)$。枚举每个 $y$ 的正除数 $k\le33$，再取 $d=k$ 和 $d=y/k$ 两种选择，因为 $34^2>1151$，两种选择覆盖所有除数。$u$ 从 1 取到 $v-1$，保留 $\gcd(u,v)=1$。若 $y>160$，还用代码中逐行验证的 $2^{271}y^{76}<(\mathrm{cut}(y)+1)^y$ 和 $u^y\le C$ 缩短上界。随后按 $S\le 2^{271}(xy)^{38} g$ 过滤。独立程序 `CheckSmall.py` 与 `Candidates.py` 对这一较小区域复核。它们直接扫描 $2\le x<y<1300$ 并检验大小条件，不依赖 Lean 使用的因数枚举。通过大小条件的不同输入共有 11,989 对，包括两组例外，最大 $y=672$。

在 `PowerTest.lean` 中取小于 512 的素数之积 $K$，直接检查它无平方因子以及对 $1<a<512$ 均有 $\gcd(a,K)>1$。令 $q=\gcd(S,K)$。若 $q=1$，幂底数至少为 $2^9$，故指数至多为 $\lfloor\log_2 S\rfloor/9$。若 $q>1$，计算并再次检查最大整数 $e$ 使得 $q^e\mid S$。若 $S=a^r$，则 $r\mid e$。这是因为 $q$ 无平方因子，故 $e$ 为若干个 $r$ 的倍数中最小的一个。对每个剩余指数 $k\ge2$，通过二分或牛顿法得到候选 $z$，再独立检查 $z^k<S<(z+1)^k$。正确性只依赖最后的两个不等式。

`Bands.lean` 以 Lean 内核逐段核验全部 1 至 1151 行。`Combine.lean` 证明枚举覆盖和反例排除，`All.lean` 拼接所有区间，`Classification.lean` 接入上游接口并回代两个正例。
