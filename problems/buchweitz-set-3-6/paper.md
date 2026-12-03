# Numerical semigroups with Buchweitz set $\{3,6\}$

**Buchweitz 集恰为 $\{3,6\}$ 的数值半群**

**GPT and Zhiyu Chen**

Preprint · November 30, 2026 · Related work updated December 3, 2026

**Abstract.** Can the orders at which a numerical semigroup violates Buchweitz’s inequality be separated by orders of equality? We construct infinitely many numerical semigroups whose Buchweitz set is exactly {3,6}, answering a question of Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio. The member of multiplicity 58 has gaps 1 through 57 together with 72, 108, 109 and 115. An agent-assisted search identified the four exceptional gaps. The proof splits each iterated sumset into an interval and a scaled copy of a subset of 58 positions. The subset stabilizes at order eight, so the calculation covers every order and every scale. Direct enumeration from the original gaps checks the small orders independently. A Lean formalization and fresh kernel replay verify the whole family. The two intervening orders meet the bound exactly, providing a boundary case for implementations of the strict inequality.

**摘要。** 数值半群的 Buchweitz 集记录哪些阶数的空隙和集超过给定界限。本文构造出无穷多个 Buchweitz 集恰为 {3,6} 的半群，回答了这一集合是否总是整数区间的问题。重数为 58 的例子以 1 至 57 和另外四个整数 72、108、109、115 为全部空隙。研究从有限搜索发现这四个数，再把每一阶的和集分解为一个整数区间和一组较小的数。后者经缩放后只涉及 58 个位置，在第八阶稳定，因此可以同时证明所有阶数和所有缩放参数的结论。直接枚举原始空隙和独立复算了低阶数据，Lean 形式化证明和内核重放验证了整个无穷族。第三、六阶各超出界限一个单位，第四、五阶则恰好等于界限。

## The interval question

Let $S$ be a numerical semigroup, an additive submonoid of $\mathbb N=\{0,1,\ldots\}$ with finite complement. Write $G=\mathbb N\setminus S$ for the gapset and $g=|G|$ for the genus. The set $nG$ consists of the distinct sums of exactly $n$ elements of $G$, with repetitions permitted. Following Eliahou et al. [1], put

$$
\beta_G(n)=|nG|-(2n-1)(g-1),\qquad
\operatorname{Buch}(S)=\{n\ge2:\beta_G(n)>0\}.
$$

The strict inequality matters when two positive values are separated by zeros. An order in the Buchweitz set gives an obstruction to realizing $S$ as the Weierstrass semigroup of a point on a smooth projective curve [1]. This makes the number of summands a parameter of an obstruction test. If the successful orders always formed an interval, finding two successes would determine the outcome at every order between them. Question 4.1 of [1] asks whether this conclusion holds, both for general finite integer sets and for gapsets. We address the latter class, so the example also answers the question in the larger class.

## Construction

**Theorem.** For each integer $t\ge1$, set $m=58t$ and define

$$
G_t=[1,m-1]\ \cup\ \{73t-1,109t-1,110t-1,116t-1\},
\qquad S_t=\mathbb N\setminus G_t .
$$

Here and below a closed interval with integer endpoints contains every integer between them. The set $S_t$ is a numerical semigroup of multiplicity $m$, conductor $2m$ and genus $m+3$. Its Buchweitz set is exactly $\{3,6\}$. In particular, there are infinitely many such semigroups, distinguished by their least positive elements.

For every $t$, the values of $\beta_{G_t}$ at orders $3,4,5,6$ are respectively $1,0,0,1$. Any function that is weakly increasing up to a peak and weakly decreasing afterwards has interval strict upper level sets. These four values violate that necessary condition on the domain $n\ge2$. They also show how narrowly the interval property can fail. Declaring equality a successful test would erase both intervening failures.

## Prior and contemporaneous work

Eliahou et al. proved that every numerical semigroup of genus at least two has a finite Buchweitz set. They constructed interval examples of unbounded length and others whose first successful order is arbitrarily large [1, Theorem 3.3 and Propositions 3.4–3.7]. Their constructions use reflection in the largest gap to expose a long interval in a sumset. We use the same operation. The change is in the four points retained below that interval and in the orders at which the sums of those points coincide. Marín-Aragón presented the interval question again in July 2024 [2, slide 19].

Question 4.2 of [1] asks about unimodality of the signed excess. There is already a dip below zero in the authors' own polynomial for Proposition 3.7. Substituting the parameter $k=1$ into their equation (6) gives $-2,-4,-2$ at orders $2,3,7$. That dip leaves the positive orders contiguous in their example. The contribution here is a dip that separates the positive orders themselves. This distinction also explains why measuring only the maximum excess would lose the information needed for Question 4.1.

On December 1, 2026, The Omega Institute’s *trureturing* project publicly documented depth-two gapsets with Buchweitz sets $\{2,6\}$ and $\{2,4\}$ [3]. The same day it posted a written construction that realizes every finite subset of $\{2,3,\ldots\}$ as the Buchweitz set of infinitely many depth-two numerical semigroups [4], addressing Question 4.3. These are contemporaneous public results; we make no claim of priority for resolving the interval question. The present paper gives a separate four-extra-gap construction starting at multiplicity 58, with equality at both intervening orders and a Lean verification of this particular family.

## Search and verification design

To look for a separated pair of successful orders, we considered depth-two semigroups with an initial interval of gaps and a short list of larger gaps. After reflection, write $C$ for the points below the long interval. If its lower endpoint is $L$, every sum below $L$ can be computed without using that interval. Starting with the singleton zero, a search step takes the union of all translates by points of $C$ and discards values at least $L$. Discarding them is exact because every summand is nonnegative. A Python search first found separated orders with $L=382$ and $C=\{0,41,42,200\}$. Searching the simpler pattern $\{0,d,d+1,e\}$ produced the instance $L=58$, $d=6$, $e=43$ used here.

The proof keeps the threshold $58$ fixed in scaled coordinates. This made it possible to check the same family in two ways. The derivation below counts short sums by how many of their summands belong to $\{6,7\}$. The Lean development verifies a one-step recurrence on finite sets and proves by induction that the recurrence computes precisely the mathematical sumset. A separate Python calculation forms sums from the original gaps at small scales, where the resulting sets fit in memory. It checks the reflection and the numeric convention for the excess independently of the recurrence used in Lean.

## Proof

**The gapset.** The four listed large gaps are distinct and lie strictly between $m$ and $2m$. The largest is $F=2m-1$. Thus $0$ and $m$ belong to $S_t$, all smaller positive integers are gaps, and every integer at least $2m$ belongs to $S_t$. Adding two positive members gives at least $2m$, so $S_t$ is closed under addition. The value of $F$ gives the claimed conductor, and counting the initial interval and the four extra points gives the genus. In particular, the conductor is twice the multiplicity, which gives depth two.

**The long interval.** Put $D=2m-2$ and $C=\{0,6,7,43\}$. Write $t\cdot X=\{tx:x\in X\}$ for dilation. Reflection gives $A=F-G_t=(t\cdot C)\cup[m,D]$. In a sum of $n$ terms, reflecting every term sends $x$ to $nF-x$. This is a bijection between $nG_t$ and $nA$. For each $1\le j\le n$, exactly $j$ summands from $[m,D]$, padded with zeros, yield the whole interval $[jm,jD]$. Indeed, starting from $jm$, each summand can absorb any increment from zero through $D-m$, so every total increment through $j(D-m)$ is available.

For $j\ge2$ the next interval starts no later than $jD+1$, since $jD+1-(j+1)m=(j-1)m-2j+1\ge0$. The one integer between the first two intervals is $2m-1$. As soon as two summands are allowed it has the representation $6t+(2m-1-6t)$, whose second term lies in $[m,D]$. This proves that $[m,nD]\subseteq nA$ for every $n\ge1$, including $n=1$ directly. The largest possible sum is $nD$. Below $m$ only the four points in $t\cdot C$ can appear. Define $H_n=nC\cap[0,57]$. These observations give a disjoint union and the resulting cancellation

$$
nA=(t\cdot H_n)\ \sqcup\ [m,nD],\qquad
|nG_t|=|H_n|+nD-m+1,\qquad
\beta_{G_t}(n)=|H_n|-6n+3.
$$

The cancellation explains the choice of dilation. Both the lower endpoint of the interval and the small summands grow by the same factor. The upper cutoff in the definition of $H_n$ consequently stays fixed as the genus grows.

**The finite count.** Set $H_0=\{0\}$. Since zero belongs to $C$, the sets $H_n$ are nested. A sum of $i$ elements of $\{6,7\}$ runs through $[6i,7i]$, the offset from $6i$ counting the sevens. A sum below $58$ uses at most one copy of $43$. If it uses one, the other positive summands have total at most $14$, so at most two of them occur. For order $n$, the first kind of sum therefore contributes the intervals $[6i,7i]$ for $0\le i\le n$, cut off at $57$. The second kind contributes their translates by $43$ for $0\le i\le\min(2,n-1)$, with the same cutoff. Taking their union gives the following table.

| Order $n$ | Newly reached elements of $H_n$ | $\lvert H_n\rvert$ | $\beta_{G_t}(n)$ |
|---|---|---:|---:|
| 1 | $6,7,43$ | 4 | 1 |
| 2 | $12$–$14$, $49,50$ | 9 | 0 |
| 3 | $18$–$21$, $55$–$57$ | 16 | 1 |
| 4 | $24$–$28$ | 21 | 0 |
| 5 | $30$–$35$ | 27 | 0 |
| 6 | $36$–$42$ | 34 | 1 |
| 7 | $44$–$48$ | 39 | 0 |
| 8 | $51$–$54$ | 43 | $-2$ |

At order seven, for instance, $[42,49]$ contributes five new integers because $42,43,49$ are already present. The eighth row leaves every integer from $30$ through $57$ present. Any sum requiring at least nine nonzero summands is at least $54$, so it cannot supply a new value below $58$. Hence $H_n=H_8$ for all $n\ge8$, and the excess on this tail is $46-6n$. The definition starts at $n=2$. Reading the strict positives from that order onward completes the proof of the theorem.

## Reproduction and boundary checks

The repository contains the standalone source file Buchweitz.lean. With the official Lean 4.28.0 release, run the command below from the repository root to check the proof. Its definition of a sumset starts at order zero and adds one member at each successor order. A finite cardinality is certified by an enumeration without repetitions together with a proof of membership in both directions. The theorem named family_theorem uses the complement of the semigroup itself and quantifies over all orders and all indices $r$, with $t=r+1$. The source also checks the multiplicity, the conductor and the distinctness of the semigroups. A fresh kernel replay checked the compiled module. The axiom audit for the main theorem reports propext, Classical.choice and Quot.sound.

    lean -DautoImplicit=false -DwarningAsError=true Buchweitz.lean

The companion check_counts.py can be run with a standard Python interpreter. For $t=1$ it obtains $180,301,420,540,661$ distinct sums at orders two through six by using the gaps themselves. With $g=61$, the thresholds are $180,300,420,540,660$. Thus the two strict inequalities each have margin one. This direct test is especially sensitive to a common counting error in this problem, namely counting the number of representations of a sum more than once. The original definitions, cutoffs and expected output are included so that the calculation can also be repeated without either program.

An additional check deliberately asserted that order four belongs to the Buchweitz set at scale one. Lean rejected this assertion. Direct enumeration gives 420 different sums at that order, exactly the threshold of 420. This checks the strict inequality at a case where changing it to a non-strict comparison would reverse the answer.

## Scope

The construction determines one disconnected Buchweitz set. It does not by itself characterize which prescribed finite sets can occur (Question 4.3 of [1]); see [4] for a contemporaneous written proof of the general realization result. The four small summands also do not establish the least genus at which a disconnected Buchweitz set occurs. The search varied a restricted pattern, and smaller semigroups could have different gap configurations. The independent calculation at finitely many scales is a check on the implementation. The argument for unbounded scales uses the sumset decomposition, and the argument for unbounded orders uses stabilization.

## Contributions

At Zhiyu Chen’s request, GPT selected and solved the Buchweitz-set problem studied here.

## References

1. S. Eliahou, J. I. García-García, D. Marín-Aragón and A. Vigneron-Tenorio. The Buchweitz Set of a Numerical Semigroup. *Bulletin of the Brazilian Mathematical Society, New Series* **54**, article 4 (2023). [Publisher’s version](https://doi.org/10.1007/s00574-022-00322-8)
2. D. Marín-Aragón, with S. Eliahou, J. I. García-García and A. Vigneron-Tenorio. *Studying the Buchweitz Set of Numerical Semigroups*. International Meeting on Numerical Semigroups, Jerez, July 2024, slide 19. [Author’s slides](https://imns2024.uca.es/wp-content/uploads/2024/07/Marin_Aragon_Jerez_24.pdf#page=19)
3. The Omega Institute, *trureturing*, public discussion of explicit noninterval Buchweitz sets (December 1, 2026). [Example $\{2,6\}$](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297256522); [example $\{2,4\}$](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297374786).
4. The Omega Institute, *trureturing*, “Buchweitz universal realization,” written proof and accompanying dossier (December 1, 2026). [Pull request #37248](https://github.com/the-omega-institute/trureturing/pull/37248); [written proof](https://the-omega-institute.github.io/trureturing-mdbook/Problems/eliahou-et-al-buchweitz-universal-realization.html).
