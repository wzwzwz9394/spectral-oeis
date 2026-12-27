# A247838. Prime values of the twice-iterated divisor sum

This is a mathematical argument for both conclusions in the [official statement](https://github.com/lefttosolve2/open-math-agents/blob/e968926c1fa1ed38b3777caa08125004b086b9e6/statements/oeis-a247838.lean), from [OEIS A247838](https://oeis.org/A247838), OEIS Foundation, CC BY-SA 4.0. It uses two published Diophantine results and the specific cyclic inequality in the public Lean sources cited below. The latter has an upstream axiom report. Appendices B–D give a second proof that dispenses with both published Diophantine estimates. Lean 4.33.1 verifies the full implication from the single upstream proposition `OAI.NumberTheory.Beal.Spectral.SpectralInequality`. The independent Lean 4.34.1 build proves the proposition from the original sources and discharges this hypothesis in A247838.lean.

Write \(R_j(a)=1+a+\cdots+a^{j-1}\) for \(j\ge1\). The following weak form of a height bound will be convenient. Its derivation from the precise upstream result is given in the appendix.

**Height bound.** Let \(X,Y\) be coprime nonzero integers with \(X\ne Y\), and \(H\ge\max(|X|,|Y|,10^{15})\). Suppose
\[
 |XY|=D u^a,\qquad t^b\mid |X-Y|,
 \qquad a\ge6,\quad b\ge3,
\]
where \(D,u,t\) are positive integers. Then
\[
 (t^b)^6 <10^{40} H^5 D^{15}. \tag{1}
\]

## 1. Which prime powers can a single factor contribute?

Let \(p,q\) be primes, \(q\) odd, \(n\ge2\), and \(R_n(p)=q^b\) with \(b\ge2\). We show
\[
 (p,n,q,b)=(3,5,11,2). \tag{2}
\]
For \(n=2\), oddness forces \(p=2\) and \(R_2(2)=3\), impossible. For \(n\ge3\) use [Bugeaud and Mihăilescu, Math. Scand. 101 (2007), Theorem NL, Theorem 1 and Lemma 3](https://journals.msp.org/mscand/article/download/659/658). The three exceptional quadruples \((x,y,n,j)\) for \(R_n(x)=y^j\) are
\((3,11,5,2),(7,20,4,2),(18,7,3,3)\). Only the first has both bases prime. Outside these cases \(b\ge3\) by the square case of Theorem NL, \(n\ge29\) by Theorem 1, and \(p\ge10^6\) by Lemma 3. Equivalently one may first reduce \(b\) to a prime divisor and replace the right base by the appropriate power of \(q\). If this produces the exceptional base 11 with square exponent, primality gives \(q=11,b=2\).

Take \(X=p^n,\ Y=1,\ H=p^n,\ D=1,\ u=p,\ a=n,\ t=q\) in (1). Indeed \(p^n-1=(p-1)q^b\). Since \(q^b>p^{n-1}\), we obtain \(p^{n-6}<10^{40}\), contrary to \(p^{n-6}\ge10^{138}\). This proves (2). In particular we do not have to invoke the full positive Nagell–Ljunggren classification as a black box.

## 2. Four distinct prime bases cannot give the same prime

Suppose \(q\) is prime and there are four distinct prime bases giving \(q=R_j(p)\) with \(j\ge3\). Every such \(j\) is prime, since \(R_{ab}(p)=R_a(p)R_b(p^a)\). Different bases give different lengths by strict monotonicity in the base. A longer representation has a smaller base by strict monotonicity in both variables.

Order four lengths decreasingly, \(m>n>h>l\ge3\), so \(h\ge5\). We use [Bennett, Garbuz and Marten, Goormaghtigh’s equation, small parameters, Theorems 3 and 4](https://personal.math.ubc.ca/~bennett/BeGaMa-PMD-2020.pdf). Their convention is \(x<y,\ m>n>2\) for \(R_m(x)=R_n(y)\). Each exception in both theorems has shorter length 3.

* Apply Theorem 4, condition (5), to the lengths \(n,h\). Both are odd, so \(\gcd(n-1,h-1)>1\). Thus \(n>50\), whence \(n\ge53\).
* Let \(R_m(x)=R_n(y)=q\) be the two longest representations. Theorem 3 gives \(y>10^5\). Consequently
\[
 q>y^{n-1}>10^{260},\qquad (xy)^{26}<y^{52}<q.
\]

Put \(g=\gcd(x-1,y-1)\) and
\[
 A=\frac{x-1}{g}\,y^n,\quad B=\frac{y-1}{g}\,x^m,\quad C=\frac{y-x}{g}.
\]
The equality of repunits gives \(B=A+C\). Also \(\gcd(A,C)=1\). Indeed \(C=(y-1)/g-(x-1)/g\) is coprime to \((x-1)/g\), and coprime to \(y\) because \(x,y\) are distinct primes.

Apply (1) with \(X=C,\ Y=-A,\ u=y,\ a=n,\ t=x,\ b=m,\ D=C(x-1)/g\) and \(H=qxy\). We have \(D<xy\), \(X-Y=B\) divisible by \(x^m\), and \(q<x^m=(x-1)q+1<xq\), so \(\max(A,C)<B<H\). This yields
\[
 q^6 < (x^m)^6 < 10^{40} q^5(xy)^{20}.
\]
Hence \(q<10^{40}(xy)^{20}\). Raising to the 26th power and using \((xy)^{26}<q\) gives \(q^6<10^{1040}\), whereas \(q>10^{260}\). This contradiction proves the assertion. It uses neither the general Goormaghtigh conjecture nor its prime-value variant.

## 3. A length-three obstruction

If \(q=R_n(p)>3\) is prime and \(n\ge3\) is odd, then \(R_3(q)\) is composite. For \(q\equiv1\bmod 3\), it is divisible by 3 and exceeds 3. Otherwise \(q\equiv2\bmod 3\). Substituting \(p\equiv 0,-1,1\bmod 3\) shows respectively \(R_n(p)\equiv 1,1,n\bmod3\). Hence \(n\equiv5\bmod 6\).

With \(d=p^2-p+1>1\), we have \(p^3\equiv-1\bmod d\), whence \(p^6\equiv1\) and \(R_6(p)\equiv0\bmod d\). Thus \(q\equiv R_5(p)\equiv p-1\bmod d\). It follows that
\[
 q^2+q+1\equiv(p-1)^2+(p-1)+1=d\equiv0\bmod d .
\]
Since \(d<q\), this is a proper divisor. A single representation suffices in this step.

## 4. Application to the iterated divisor sum

Let \(k>0\) and \(\sigma(\sigma(k))\) be prime. The case \(k=1\) fails the premise. Multiplicativity and \(\sigma(d)>1\) for \(d>1\) force \(\sigma(k)=q^e\) for a prime \(q\) and \(e\ge1\). We have \(R_{e+1}(q)\) prime.

Suppose first that \(q\) is odd. Odd \(e\) would give an even value greater than 2, so \(e\) is positive and even. For each \(p^{n-1}\parallel k\) with \(n\ge2\), multiplicativity gives \(R_n(p)=q^{b_p}\) with \(b_p>0\) and \(\sum b_p=e\).

If any \(b_p\ge2\), part 1 forces \(q=11\) and the sole possible repeated contribution is \(R_5(3)=11^2\). There is no prime base contributing exactly 11. Length 2 would require base 10, length 3 gives 7 at 2 and at least 13 thereafter, and length at least 4 gives at least 15. Thus \(e=2\), but \(R_3(11)=133=7\cdot19\).

Otherwise all \(b_p=1\), giving \(e\) distinct prime bases. A length 2 contribution would force \(p=2,\ q=3\), which has no second representation since \(R_3(2)=7\). All lengths are therefore at least 3 and are odd primes. Part 3 excludes \(e=2\). Part 2 excludes \(e\ge4\). This disposes of the odd case.

Thus \(q=2\) and \(\sigma(\sigma(k))=2^{e+1}-1\) is a Mersenne prime. Each \(R_n(p)\) from a prime power in \(k\) is a power of 2 greater than 1. This forces \(p\) odd and \(n\) even. Write \(n=2^s v\) with \(v\) odd. Then \(R_v(p)\) is an odd divisor of \(R_n(p)\), so \(v=1\). If \(s\ge2\), \(1+p^2\) divides \(R_4(p)\mid R_n(p)\), but \(1+p^2>2\) is 2 modulo 4. Thus \(n=2\), and \(p+1\) is a power of 2. Taking \(S\) to be the prime divisors of \(k\) gives the required product of distinct Mersenne primes.

## Appendix A. Derivation of (1) from the published cyclic inequality

All source links use the OpenAI [Beal formalization](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal), Apache-2.0, Lean 4.34.1. The notation below shortens the namespace OAI.NumberTheory.Beal. The precise external input is [Spectral.inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean#L21-L34) combined with [Cyclic.localBridge](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean#L88-L107) via [Cyclic.global_of_spectral](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Bridge.lean#L35-L73). This supplies [Global Shape.Local](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean#L28-L59). No additional spectral hypothesis from a paper is used. The use of inactive local tests for small valuations is informed by [Alex Berish's signed specialization](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Brocard). Here both numerator and denominator may be nonunits at different primes.

Use the hexagonal shape with parameter \(Q=31/8\), a root \(w\) of \(w^2+w+1=0\), the two rows \((\sqrt X,\sqrt Y),(-\sqrt X,\sqrt Y)\), and \(R=\{z,-z,z^{-1},-z^{-1}\}\), \(z=\sqrt X/\sqrt Y\). This set is stable under conjugacies and inversion, has at most four elements and avoids \(0,1,-1\) by \(XY\ne0,\ X\ne Y\). The archimedean logarithm is
\(\log(|X|^{1/3}+|Y|^{1/3})\le A_0=\frac13\log H+1\), and \(A_0\ge9\) since \(H\ge10^{15}\). At a prime \(r\), write \(x=v_r(X),\ y=v_r(Y),\ s=v_r(X-Y)\). The minimum valuation on either row is zero by coprimality, so the cap function is zero. Set
\[
 L_r=\mathbf 1_{r=2}+\tfrac12\mathbf 1_{r=3},\qquad
 g_r=\tfrac25 b\,v_r(t)-v_r(D)-L_r .
\]
Both right-hand functions have finite support. We check that \(g_r\) is bounded above by the mean gain on the two rows at every finite embedding.

* If \(r\mid t\), then \(s\ge b v_r(t)\ge3\) and \(x=y=0\). Use the six-sheet test [Fiber.Input.gain](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberLocal.lean#L215-L256) with [valid_six](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberNumbers.lean#L13-L19), threshold 3, slope 0.40026, tax zero. In the [input definition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberLocal.lean#L75-L93) both unit tests use the integral jet bound of order zero. The difference has the exact jet estimate \((s,s-1)\) by [JExact.intCast](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets/Cast.lean#L12-L47). The mean gain is at least \(0.40026s-L_r\), which suffices.
* Otherwise put \(\delta=\mathbf 1_{x+y>0}\). The exact jet valuation and lower bound for \(X/Y\) are \(x-y,\ x-y-\delta\), using the order-zero bound for units and the integral bound of loss one otherwise. By [JExact.div_loss and JExact.of_pow](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Jets/Algebra.lean#L244-L274), either square root has valuation \(m=(x-y)/2\) and loss \(\delta+\mathbf 1_{r=2}\). The [inactive test](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Local.lean#L13-L47) therefore allows a gain
\[
 \min\left(-\tfrac12\mathbf1_{r=3},-L_r-\delta+\tfrac{x+y}{6}\right).
\]
Here \(|x-y|=x+y\). If \(r\mid D\) then \(v_r(D)\ge1\), and otherwise \(x+y=a v_r(u)\) is zero or at least 6. Either way the displayed minimum is at least \(g_r\), including when \(s=1,2\).

Finally the budget including \(\sum L_r\log r=\log 2+\frac12\log 3\) is at most 3.002 by [expense_six](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/FiberNumbers.lean#L13-L16), since the logarithmic cardinality term uses \(3|R|/2\le6\). Summing gives
\[
 \frac25\log(t^b)-\log D\le\tfrac13\log H+1+3.002
 <\tfrac13\log H+5.
\]
Multiplying by 15 and using \(75<40\log 10\) proves (1).

## Appendix B. Removing the external Goormaghtigh bounds

This route uses only the cyclic comparison in Appendix A and the Nagell–Ljunggren literature. It avoids all published bounds and classifications concerning equal repunits. The independent verifier Independent.py checks the finite comparisons below with integer arithmetic. The Lean proof uses a separate kernel computation. PrimeIntervals.py checks Appendix C on 30013 prime-base triples using integer bisection without the modular filters.

### A stronger height estimate

Under the same conditions as (1), allow \(H\ge 2^{36}\) and define \(w=48\) if \(3\le b<12\), \(w=55\) if \(b\ge12\). Then
\[
 (t^b)^w <41^{120} H^{40}D^{100}.                                      \tag{3}
\]
In the notation of Appendix A take \(A_0=\frac13\log H+\log2\ge 13\log2>9\). Use slope \(j=w/120\) with threshold 3 or 12 respectively, and charge only \(\frac56 v_r(D)\) in place of \(v_r(D)\). Indeed, if \(r\mid D\), then \(x+y\ge1\), so the inactive test costs at most \(1-1/6=5/6\) beyond the baseline. All other inactive tests cost nothing beyond it. In the active case one may retain the same charge. The validity test for \(M=12\) follows from that for 3. Its average unit score has the form
\[
 U(M)=\frac{c\sqrt{1-1/M^2}-2}{Q-1}
\]
with \(c\) independent of \(M\). Since \(U(3)\ge0.40026\), it suffices that
\[
 \left(2+\frac{23}{8}\,0.40026\right)^2\frac{143}{128}
 >\left(2+\frac{23}{8}\frac{11}{24}\right)^2 .
\]
The other slope condition is \(11/24\le(2/3)(11/12)\). Hence
\[
 j\log(t^b)-\tfrac56\log D
 \le \tfrac13\log H+\log2+3.01 < \tfrac13\log H+\log41 .
\]
Multiplication by 120 proves (3).

The formal proof in Port.lean retains the exact definitions of Cyclic.Global and Shape.Local. It generalizes the client-side Fiber.Input predicate to allow an inactive test even when the valuation of the difference is positive. The proof of the inactive case in FiberLocal already works without inspecting that valuation. Numeric.lean independently verifies the two slopes and the slightly relaxed cost \(3.01\). Client.lean and Global.lean handle the prime valuations and the signed application of the global comparison.

The following weak consequence of Bugeaud–Mihăilescu suffices for the single-factor step. Appendices C and D replace it entirely.
\[
  p,n,q\ \text{prime},\quad n\ge3,\quad b\ge3\ \text{odd},\quad
  R_n(p)=q^b \ \Longrightarrow\ p^{n-6}\ge41^{15}.                         \tag{4}
\]
Here a negative natural exponent is truncated to zero. Lemma 3 and Theorem 1 give \(p\ge10^6,n\ge29\) outside the sporadic cases, and none of those has prime bases and odd exponent. But (3) with \(X=1,Y=p^n\) gives \(p^{n-6}<41^{15}\) if (4) holds. The even exponent case follows by the Pell descent for square prime powers from the public proof [of A247821.R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/e968926c1fa1ed38b3777caa08125004b086b9e6/proofs/oeis-a247821.R1.H1.lean), adapted in Premise.lean.

### Excluding two long representations

Let \(R_m(x)=R_n(y)=q\), \(2\le x<y\), with all bases and lengths prime, \(m\ge23,n\ge17\). Necessarily \(m>n\). With \(g,A,B,C\) as in part 2 set \(M=x^m\) and take \(T=1\) if \(x=2\), \(T=2\) otherwise. In both cases \(T\mid g\). We have \(B\le yM/T\) and \(D=C(x-1)/g\le xy/T^2\).

If \(M\ge2^{36}\), apply (3) with \(H=B,X=C,Y=-A\), and take fifth roots. Thus
\[
 M^{11}<41^{24} B^8 D^{20},
 \qquad M^3 T^{48}<41^{24}y^{28}x^{20}.
\]
Now \(y^{16}<q\le M\). Taking fourth powers and cancelling gives
\[
 x^{5m-80} T^{192}<41^{96}.                                                \tag{5}
\]
If \(x=2\) this forces \(m<119\). For odd \(x\) we have \(x\ge3\), so \(m<59\), \(x<592\), and \(x<32\) if \(m\ge29\). The four integer comparisons are \(u^{5v-80}T^{192}\ge41^{96}\) for \((u,v,T)=(2,119,1),(3,59,2),(592,23,2),(32,29,2)\). If \(M<2^{36}\), \(x=2\) and \(m<36\), already covered.

For each of the following triples \((x,m,n)\), integer bisection produces \(y_0\ge2\) with
\[
 R_n(y_0)<R_m(x)<R_n(y_0+1).
\]
The strict inequalities and monotonicity exclude every integral \(y\). Both lengths in the table range only over primes.

| Bases \(x\) | Lengths \(m\) | Lengths \(n\) | Tests |
|---|---|---|---:|
| 2 | \(23\le m<119\) | \(17\le n<m\) | 275 |
| odd, \(3\le x<592\) | 23 | 17, 19 | 590 |
| odd, \(3\le x<32\) | \(29\le m<59\) | \(17\le n<m\) | 630 |

These are the exact cases in Finite.lean. Each witness is checked with \((x^m-1)/(x-1)\), and the inequalities alone certify the conclusion, regardless of the method of finding the witness.

### Why two such representations must occur

Two elementary incompatibilities between lengths suffice.

* Lengths 3 and 11 cannot occur together. For \(x\ge60\), put \(P=256x^5+128x^4+96x^3+80x^2+70x+63\). Then
\[
 P^2<128^2(4R_{11}(x)-3)<(P+1)^2 .
\]
Both positive differences expand as polynomials in \(x-60\) with nonnegative coefficients and positive constant terms. Yet \(4R_3(y)-3=(2y+1)^2\). For \(2\le x<60\) the 58 strict intervals are checked exactly as above.
* Lengths 7 and 13 cannot occur together. Put \(F(u)=\sum_{i=0}^6 6^{6-i}u^i\) and \(v=6x^2+x-1\). For \(x\ge2\),
\[
 F(v)<6^6 R_{13}(x)<F(v+1).
\]
Again both positive differences have nonnegative coefficients in \(x-2\) and positive constant terms. Since \(F(6y)=6^6R_7(y)\) and \(F\) is increasing, this is impossible.

The expansions and inequalities are proved in Edges.lean. The script Polys.py prints the coefficients independently. Thus at most three distinct lengths below 17 can occur, one each from \(\{3,11\},\{7,13\},\{5\}\).

As in part 4 it remains to exclude \(e\) distinct representations of the prime \(q\) when \(R_{e+1}(q)\) is prime and \(e\ge4\) is even. For \(e\ge6\) at least three lengths are at least 17. The largest is then at least 23, so the two longest contradict (5) and the finite checks.

For \(e=4\) neither 5 nor 19 can occur. Indeed if \(q=R_5(p)\) is prime, \(q>5\) and the order of \(p\) modulo \(q\) is 5. Hence \(q\equiv1\bmod5\), making \(R_5(q)\) composite. If \(q=R_{19}(p)\), let \(d=p^4-p^3+p^2-p+1\), so \(1<d<q\). Then \(p^5\equiv-1\bmod d\), \(R_{20}(p)\equiv0\bmod d\), and \(q\equiv p^4\bmod d\). Substitution gives \(R_5(q)\equiv R_5(p^4)\equiv0\bmod d\). Therefore there are at most two lengths below 17, and only 17 is permitted from 17 through 22. The two longest again contradict the preceding exclusion. This finishes the alternative argument.

## Appendix C. Shorter reduction of the odd prime-power problem

Here and in Appendix D we replace the published Nagell–Ljunggren input. The remaining external height ingredient in the whole proof is the spectral inequality specified in Appendix A.

First, if \(R_n(p)\) is a power of an odd prime \(q\) and \(n>1\), then \(n\) is prime and equals the order of \(p\) modulo \(q\). In fact a geometric sum \(R_m(x)\) with \(m>1\), \(x>1\), \(x\equiv1\pmod q\) cannot be a power of \(q\). Otherwise \(q\mid m\), so \(R_q(x)\mid R_m(x)\), whereas \(R_q(x)>q\) and \(R_q(x)\equiv q\pmod{q^2}\) by binomial expansion. Now the order \(s\) divides \(n\), and the preceding observation excludes \(s=1\). If \(s<n\), then \(R_{n/s}(p^s)\) gives the same contradiction. If \(1<d<n\) divides \(n\), then \(q\mid R_d(p)\) implies \(s\mid d\), again impossible. This is the argument of repunit_dvd_pow_order in Premise.lean. Length two is settled in part 1. For even positive exponents at odd lengths, the unconditionally verified Pell descent in Premise.lean and Assembly.lean leaves only \(R_5(3)=11^2\).

Suppose \(p,n,q\) are primes, \(n\ge3\), \(b\ge3\) is odd and \(R_n(p)=q^b\). The sum has odd length, so \(q\) is odd. The case \(p=2\) is impossible since \((q^b+1)/(q+1)\) would be a nontrivial odd divisor of \(2^n\). Also \(n\mid q-1\). Indeed \(p^n\equiv1\pmod q\), and \(p\equiv1\pmod q\) would imply \(q=n\) and \(R_n(p)\equiv n\pmod{n^2}\) by binomial expansion. Thus the order is \(n\). In particular \(p\not\equiv1\pmod n\).

For any prime \(r\mid b\) with \(r\ge n\), write \(y=q^{b/r}\). Then \(1<y<p\) by \(R_n(p)<p^n\), and \(y^r\equiv1\pmod p\) forces \(r\mid p-1\). Hence \(n\nmid b\).

### Exponents at lengths at least seven

Apply the six-sheet estimate as in Appendix A, with \(X=p^n,Y=1\). For \(p^n\ge2^{36}\) it gives
\[
 j(n-1)\log p < \tfrac13 n\log p + \log41 .
\]
For \(b\ge 3,5,11\), respectively, use \(j=2/5,11/25,23/50\). The last two choices use the same check of the two local scores, with lower bounds \(0.97979,0.99585\) for \(\sqrt{1-M^{-2}}\) at \(M=5,11\). Thus
\[
 p^{n-6}<41^{15}\quad(b=3),\qquad
 p^{8n-33}<41^{75}\quad(b\ge5),\qquad
 p^{64}<41^{150}\quad(n=7,b\ge11).
\]
For \(p^n<2^{36}\) the same three inequalities follow by direct comparison. The details are in ExtraRates.lean.

For each finite test below, use an integer \(a\) with \(a^b<R_n(p)<(a+1)^b\). These strict intervals are certified in Sieve.lean. A filter modulo \(m\) keeps only residues \(i\) for which \(R_n(i)\equiv j^b\pmod m\) for some \(0\le j<m\). Congruence.lean, Cases.lean and Seven.lean certify the application of each filter and every endpoint.

* For \(n\ge11,b=3\) we have \(n<89\). At length 11 the base is below 68921. Above 19 the filters modulo 7, 9 and 13 leave only \(p\equiv97,125\pmod{126}\) with \(p\equiv5,8,12\pmod{13}\). At length 13 the base is below 2858. Above 19 the filters modulo 9 and 19 leave \(p\equiv5\pmod6\) with \(p\bmod19\) in \(\{6,7,8,11,12,16,18\}\). For \(n\ge17\), \(p<159\).
* For \(n\ge11,b\ge5\), \(n<59,p<159\) and \(q\ge12\). In fact \(b<23\) since \(q^{8b}<p^{8n}<41^{75}159^{33}<12^{184}\).
* For \(n=7,b=3\), \(p=2\) gives 127. For \(p\ge3\), put \(a=9p^2+3p+2\). Then \(a^3<9^3 R_7(p)<(a+1)^3\), by expanding both differences in powers of \(p-3\).
* For \(n=7,b=5\), \(p<181585\). Above 19, \(5q\le p^2\) by \(q^5\le2p^6\). If \(q=kp+1\), then \(R_6(p)=kR_5(q)\), so \(5k\equiv1\pmod p\) despite \(1<5k<p\). Thus \(5\mid p-1\), and the filters modulo 25 and 11 leave \(p\equiv51,251,351\pmod{550}\). Apply the filter modulo 31 before testing the intervals.
* For \(n=7,b\ge11\), \(p<6026\), \(q\ge29\) and \(q^b\le2p^6<29^{16}\). The case \(b=7\) was excluded above and 9 and 15 reduce to cubes. For \(b=11,13\), test \(p=2b(i+1)+1\) with \(0\le i<274\).

### A cubic obstruction at length five

The parallel A202274 investigation suggested using a polynomial approximation modulo a high prime power. Here a quadratic expression handles both nontrivial cube roots at once.

Suppose \(R_5(p)=y^3\). Below 512 the strict interval test suffices. Otherwise \(4p\le y\), \(30y\le p^2\). As for \(n=7,b=5\), \(y\not\equiv1\pmod p\). Put
\[
 A=405p-486,\quad B=6p^3+27p^2+243p-486,\quad
 C=20p^4+15p^3-81p+486,\quad E=Ay^2+By-C .
\]
Substitution of the cubic and the displayed bounds gives \(0<E<p^5\). The identity
\[
 (Ay-B)E=p^5\big(-224370+164655p+120p^2-(8424+36p)y\big)
\]
forces \(p^5\mid E\), since \(Ay-B\equiv-486(y-1)\not\equiv0\pmod p\). Cubic.lean verifies all these estimates and the finite range.

It remains to rule out \(R_n(p)=(q^k)^r\) for \(n\in\{3,5\}\), \(k\ge1\), \(r>n\) prime and \(r\mid p-1\).

## Appendix D. Two short lengths with prime bases

### Length three

Work in the Eisenstein ring with \(\omega^2=\omega-1\), \(N(a+b\omega)=a^2+ab+b^2\). We record an elementary proof of the required power extraction. Let \(m=\lfloor\sqrt q\rfloor\). Among the \((m+1)^2\) pairs of residues \(i-pj\bmod q\), \(0\le i,j\le m\), take a collision. Its nonzero difference \((a,b)\) gives \(a\equiv pb\pmod q\), and \(0<N(a+b\omega)<3q\) is divisible by \(q\). The norm is never 2 modulo 4, hence equals \(q\).

Put \(d=a+b\omega\). For any divisor \(z=c+e\omega\) of \(p+\omega\) of norm divisible by \(q\), the factorization modulo \(q\)
\[
 N(z)\equiv(c-pe)(c+(p+1)e)
\]
forces \(c\equiv pe\). Indeed if the second factor vanished then evaluation at \(\omega=p+1\) would give \(2p+1\equiv0\pmod q\), inconsistent with \(q>3\) and \(p^2+p+1\equiv0\pmod q\). Thus \(z\bar d\) has both coefficients divisible by \(q\), so \(d\mid z\). Repeat to obtain \(p+\omega=d^{kr}\varepsilon\) with \(N(\varepsilon)=1\). Units have sixth power 1 by inspection. Since \(r\equiv\pm1\pmod6\), the unit can be absorbed and \(p+\omega=(x+y\omega)^r\), \(N(x+y\omega)=q^k<p\).

Here \(y\mid1\), so \(y=\pm1\). If \(r\equiv1\pmod6\), reduce the power modulo \(x\) to see \(x\mid p\). If \(r\equiv5\pmod6\), reduce modulo \(x+y\) and use \((\omega-1)^5=-\omega\) to get \(x+y\mid p\). In either case the norm equals \(t^2\pm t+1\) with \(|t|=1\) or \(p\), so cannot lie strictly between 3 and \(p\). This argument is verified in Hexagon.lean and LengthThree.lean.

### Length five

Let \(\zeta\) be a primitive fifth root of unity, \(\tau=\zeta+\zeta^{-1}\), \(S=\mathbf Z[\tau]\), \(L=\mathbf Z[\zeta]=S+S\zeta\). We use that \(L\) is the full ring of integers and a PID. These facts are available in Mathlib in the [cyclotomic integral basis](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L162-L185) and [five_pid](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/PID.lean#L48-L61) results. The latter follows immediately from the Minkowski bound \((4/\pi)^2(4!/4^4)\sqrt{125}<2\). Write \(N\) for the norm of the real quadratic order \(S\), and \(N_4(z)=N(z\bar z)\).

Suppose \(R_5(p)=y^r\) with \(y=q^k\), prime \(r\ge7\), \(5\mid q-1\), \(r\mid p-1\). In particular \(5<y<p\). The four factors \(p-\zeta^i\), \(1\le i\le4\), are pairwise coprime. Any common prime divisor divides the difference of two roots and hence 5, while also dividing \(y^r\). Thus
\[
 p-\zeta=\varepsilon\gamma^r
\]
with \(\varepsilon\) a unit. It can be made real by changing \(\gamma\). To see this, put \(w=\varepsilon/\bar\varepsilon\). As \(w\bar w=1\), writing \(w=\sum_{i=0}^4 a_i\zeta^i\) with \(a_4=0\) gives
\[
 4=\mathrm{Tr}_{\mathbf Q(\zeta)/\mathbf Q}(w\bar w)=\sum_{i<j}(a_i-a_j)^2 .
\]
If the extreme entries differed by at least 2, their pair alone would contribute at least 4 and some other pair would also contribute. So four entries agree and the fifth differs by one. Hence \(w=\pm\zeta^j\), with the plus sign forced by \(w\equiv1\bmod(1-\zeta)\) in the residue field of order 5. Replacing \(\gamma\) by \(\gamma\zeta^h\) for \(2rh\equiv j\bmod5\) gives the assertion.

Write \(\gamma=A+B\zeta\), \(A,B\in S\). The coefficient of \(\zeta\) in \(\gamma^r\) is divisible by \(B\), so \(B\) is a unit in \(S\). Choose \(a\in\{1,2,3,4\}\) with \(ar\equiv1\bmod5\). The coefficients of \(\zeta\) in these four powers \(\zeta^a\) are \(1,\tau,-\tau,-1\), all units. Rescaling by a real unit gives
\[
 (u+\zeta^a)^r=V(p-\zeta),\qquad u\in S,\quad V\in S^\times,\quad N_4(u+\zeta^a)=y. \tag{6}
\]
The norm equality follows by taking norms and positive \(r\)-th roots.

Reduction of the constant coefficient of (6) modulo \(u\) gives \(u\mid p\) in \(S\). Put \(t=\zeta^a+\zeta^{-a}\). At both real embeddings,
\[
 4(u^2+tu+1)=(4-t^2)u^2+(tu+2)^2 .
\]
The two values of \(4-t^2\) are positive with product 5. Thus \(16y\ge5N(u)^2\). Since \(y<p\) and \(p\ge8\), the nonzero integer \(|N(u)|\) divides \(p^2\) and is smaller than \(p\). This proves \(N(u)=\pm1\).

Now reduce (6) modulo \(r\). The left side is \(u^r+\zeta\), so \(V\equiv-1\) and \(u^r\equiv-p\equiv-1\). The ring \(S/rS\) is reduced because \(T^2+T-1\) has discriminant 5 and \(r\ge7\). Hence \(r\mid u+1\) in \(S\). The possibility \(u=-1\) would give \(y=N_4(\zeta^a-1)=5\). Consequently
\[
 r^2\le |N(u+1)|=|1+N(u)+u_1+u_2|,
\]
where \(u_1,u_2\) are the two real conjugates. Since \(|u_1u_2|=1\), one conjugate has absolute value \(\delta\le1/(r^2-3)\), so \(r\delta<1/6\).

At this embedding consider the two real coefficients in the basis \(1,\zeta\). Each coefficient of each power of \(\zeta\) has absolute value at most 2. The binomial expansion shows that both coefficients of \((u+\zeta^a)^r-\zeta\) are bounded in absolute value by
\[
 2\big((1+\delta)^r-1\big)\le2\sum_{j\ge1}(r\delta)^j<2/5.
\]
By (6) this would give simultaneously \(|pV|<2/5\) and \(|1+V|<2/5\), impossible. This finishes the length-five case and the alternative proof.


## Verification in Lean

The length-five argument is verified in Pentagon.lean, FifthUnits.lean, FifthExtraction.lean, FifthCongruence.lean, FifthNorm.lean, FifthEnd.lean and LengthFive.lean. The Lean proof directly checks the coordinate possibilities for the relative norm-one unit. It rules out a minus sign using the norm 5 of \(4-\tau^2\). It proves reducedness modulo \(r\) by first excluding nonzero square-zero elements. The bound on both coefficients is proved by induction on the exponent.
