#set document(title: "Eventual periods in MINNIE", author: ("Zhiyu Chen", "ChatGPT"), keywords: ("combinatorial games", "Sprague–Grundy function", "eventual periodicity", "Lean"))
#set page(paper: "us-letter", margin: (top: 0.85in, bottom: 0.85in, left: 1.02in, right: 1.02in),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 8.5pt)
    Zhiyu Chen and ChatGPT #h(1fr) Eventual periods in MINNIE
  ], footer: align(center, context text(size: 9pt, str(counter(page).get().first()))))
#set text(font: "New Computer Modern", size: 11.5pt, lang: "en")
#set par(justify: true, leading: 0.72em, spacing: 0.93em)
#set heading(numbering: none)
#set math.equation(numbering: none)
#show <tail>: set math.equation(numbering: "(1)")
#show heading.where(level: 1): it => block(above: 0.92em, below: 0.45em, text(size: 14pt, weight: "bold", it.body))
#let mex = math.op("mex")
#let lineblock(body) = block(width: 100%, above: 0.65em, below: 0.65em, inset: (left: 0.15in, right: 0.08in), body)
#let ref(n) = text(size: 10pt)[#link(label("ref" + str(n)))[\[#n\]]]

#align(center)[
  #text(size: 23pt, weight: "bold")[Eventual periods in MINNIE] \
  #v(0.35em)
  #text(size: 13pt)[Zhiyu Chen, ChatGPT] \
  #v(0.08em)
  #text(size: 10pt)[1 December 2026; revised 5 December 2026]
]
#v(0.35em)
#block(inset: (x: 0.24in))[
  *Abstract.* Mullen and Nowakowski asked whether each row and column of the two-heap MINNIE nim-value table is eventually periodic. We prove this for every positive index. On any fixed strip, all rows have a common eventual period, with an explicit bound on the sum of the onset and period. The key step removes the unbounded one-heap option from the recurrence without changing its minimum excluded value. The least period of row $r$ exceeds $r$, so no period works for all rows. Rows 1 through 6 have least periods 2, 4, 4, 36, 72, and 144, respectively. For arbitrarily many heaps, fixing all but one heap also gives eventual periodicity, with a common period on each finite box of fixed heap sizes. When the fixed heaps have sizes 2 and 3, the remaining heap has earliest onset 7 and least period 4. The general theorems and exact certificates are verified in Lean 4.
]

= 1. The question and the strip theorem

MINNIE is a normal-play impartial game. A move takes tokens from exactly one heap, and the amount taken is any positive integer at most the size of the smallest *nonempty* heap. Empty heaps are discarded. Write $G(r,n)$ for the Sprague–Grundy value of heaps of sizes $r$ and $n$. Its value is the least nonnegative integer missing from the values of the legal followers, denoted by $mex$. With one heap this gives $G(0,n)=G(n,0)=n$, including the empty position.

Mullen and Nowakowski determined the losing positions on two heaps, but knowing which entries are zero does not determine the other nim-values. The second part of their Question 11 asks whether each row and column eventually repeats #ref(1). Larsson, Saha, and Yokoo proved a related row and column theorem for win/loss outcomes of games with a fixed finite set of subtraction vectors #ref(2). In MINNIE the legal subtraction amounts depend on both heaps, and the boundary row is unbounded. We use a finite window only after resolving that boundary.

#let theorem(body) = lineblock(body)
#theorem[
  *Theorem 1 (common period on a strip).* Let $w>=1$ and
  $ B_w = product_(r=1)^w (2r)^r. $
  There exist integers $N>=0$ and $p>=1$ with $N+p<=3w+B_w$ such that
  $ G(r,n+p)=G(r,n) quad (1<=r<=w, " " n>=N). $
]

Exchanging the heaps gives the same statement for columns. Thus precisely the positive-indexed rows and columns are eventually periodic. The zero-indexed row and column are not.

As an example, row 4 starts repeating at column 5 with period 36. Since $10^12-5$ leaves remainder 23 modulo 36, a heap of a trillion tokens paired with a heap of four has the same nim-value as heaps of 28 and four, namely 5. Section 3 certifies the period, its minimality, and this evaluation.

#pagebreak()
= 2. Why the unbounded boundary disappears

Fix a positive row $r$. At a column $n>=2r$, reducing the first heap can leave any of $0,1, …, r-1$ tokens. Reducing the second heap can take between 1 and $r$ tokens. Separate off the move that leaves zero tokens in the first heap and define
$ S(r,n) = {G(i,n) : 1<=i<r} union {G(r,n-j) : 1<=j<=r}. $
The omitted move has value $G(0,n)=n$, so the original recurrence takes the mex of $S(r,n) union {n}$. There are at most $2r-1$ entries in $S(r,n)$. A set of at most $k$ nonnegative integers misses at least one of $0,1, …, k$. Hence $mex S(r,n) <= 2r-1 < n$, and adding $n$ cannot fill its first gap. We have proved
$ G(r,n)=mex S(r,n)<2r quad (n>=2r). $ <tail>

*Proof of Theorem 1.* For a column $t>=2w$, record the last $r$ entries in each positive row $r<=w$. In newest-first order this gives the tuple
$ H(w,t)= lr(( (G(r,t), G(r,t-1), …, G(r,t-r+1)) ))_(r=1)^w . $

Suppose $H(w,t)=H(w,u)$ for two columns $t,u>=2w$. Compute the next column in the order $r=1,2, …, w$. In row $r$, the $r$ horizontal options belong to the stored row window. The remaining $r-1$ options lie in smaller rows of the new column, already computed. Equation #link(<tail>)[(1)] therefore gives the same new entry on both sides. Shifting each window by one place gives $H(w,t+1)=H(w,u+1)$. Induction now gives equality at every further shift.

If $t>=3w$, even the oldest stored entry of row $r$ has column at least $2r$. By #link(<tail>)[(1)], each of its $r$ stored values lies in $\{0, …, 2r-1\}$. Row $r$ has at most $(2r)^r$ possible windows, so the number of strip states is at most $B_w$. Among the $B_w+1$ consecutive states ending at columns $3w$ through $3w+B_w$, two coincide. Take $N$ to be the earlier endpoint and $p$ the difference. Propagation of the equal windows proves the assertion. #h(1fr) $square.stroked$

#theorem[
  *Proposition 2 (period separation).* If row $r>0$ is periodic with period $p>0$ from some column onward, then $p>=r+1$.
]

*Proof.* Assume $1<=p<=r$, and choose $n$ in the periodic tail with $n>=r$. From $(r,n+p)$ it is legal to remove $p$ tokens from the second heap and reach $(r,n)$. A position's mex cannot equal the value of one of its own followers. Thus $G(r,n+p)!=G(r,n)$, contrary to periodicity. #h(1fr) $square.stroked$

In particular, the common period in Theorem 1 must depend on the strip width. To evaluate a distant column, compute columns until a complete tail state repeats and reduce the remaining distance modulo that cycle length. A repeated entry, as opposed to a repeated state, does not justify this reduction.

#pagebreak()
= 3. Exact periods and onsets in the first six rows

For a row $r$, let $A_r$ be the earliest start of any periodic tail and $p_r$ its least positive eventual period. Here the column numbering starts at zero. The two minima can be attained together.

#align(center)[
  #set text(size: 10.8pt)
  #table(columns: (2.0in,) + (0.46in,) * 6, align: (left,) + (center,) * 6,
    inset: (x: 3pt, y: 4.3pt), stroke: none,
    table.hline(stroke: 0.65pt),
    [Row $r$], [1], [2], [3], [4], [5], [6],
    table.hline(stroke: 0.35pt),
    [Earliest onset $A_r$], [0], [1], [5], [5], [3], [58],
    [Least period $p_r$], [2], [4], [4], [36], [72], [144],
    table.hline(stroke: 0.65pt))
]

*Proof of the table.* For each row the certificate supplies a prefix of length $A_r$ and a word of length $p_r$. A proposed value $v$ at a positive position is checked by verifying that no legal follower has value $v$ and that every integer from 0 to $v-1$ occurs among its followers. These two conditions characterize the mex. The boundary values are checked separately. Induction on the total number of tokens then identifies the proposed and actual values throughout the rectangle $0<=r<=6$, $0<=n<=208$.

All six words have lengths dividing 144 and all prefixes end by column 58. The oldest coordinate in $H(6,64)$ is at column 59. Hence the proposed windows at 64 and 208 agree, and both lie in the verified rectangle. Theorem 1's propagation argument shows that the actual values repeat with shift 144 from column 64 onward. The proposed rows do the same. They therefore give the actual values at *every* column.

To verify minimality, observe that if a sequence has period $p>0$ from $A$, any other eventual period $q>0$ already works from $A$. For $n>=A$, shift $n$ and $n+q$ forward by a sufficiently large multiple of $p$ into the $q$-periodic tail, apply $q$ there, and shift back. For each $1<=q<p_r$, the certificate exhibits a mismatch within one rotation of the proposed word. If $A_r>0$, it also checks a mismatch at $A_r-1$ under shift $p_r$. Were another periodic tail to start earlier, the same observation with the periods interchanged would make $p_r$ work there as well. These mismatches thus certify both minima. #h(1fr) $square.stroked$

*Formalization and scope.* The two-heap Lean development defines the game by recursion on $r+n$. Its main results are `strip_periodicity`, `rows_and_columns`, `period_exceeds_row`, and `six_exact_cycles`. The #link("https://github.com/chenzhyu070405-web/math-problems-and-proofs/tree/main/problems/minnie-periodicity")[proof files and build instructions] require only Lean 4.28.0. This answers the periodicity part of Question 11, not its separate request for a general closed-form nim-value formula or the original authors' separate winning-strategy conjecture.

#pagebreak()
= 4. Fixing all but one heap

Write $G(a;n)$ for the value of a fixed list of heap sizes $a=(a_1,…,a_k)$ together with one heap of size $n$. Zeros are discarded. Let $m(a)$ be the smallest positive entry of a nonzero list.

#theorem[
  *Theorem 3 (many-heap strips).* Let $k,W>=1$ and let $a$ range over nonzero lists in $\{0,…,W\}^k$. Put $B=(k+1)W$ and $C=(B+1)^((W+1)^k W)$. There are integers $N>=0$ and $p>=1$ with $N+p<=B+W+1+C$ such that $G(a;n+p)=G(a;n)$ for every such $a$ and all $n>=N$. Thus any fixed list with a positive entry gives an eventually periodic sequence in the size of the remaining heap.
]

*Proof.* For $n>B$, legal moves take at most $m(a)<=W$ tokens. A move in the varying heap uses $G(a;n-j)$ with $1<=j<=m(a)$. A move in a fixed heap uses $G(b;n)$ for a list $b$ in the same box with smaller coordinate sum. There are at most $B$ options, so the mex is at most $B$. For all-zero $b$, the option value is $n$. Replacing it by $B+1$ leaves membership of $0$ through $B$, hence the mex, unchanged.

At endpoint $t$, store the last $m(a)$ values for each nonzero list. Compute the next column in increasing order of fixed-coordinate sum. The varying-heap followers are in the stored windows, the other nonzero followers have already been computed in the new column, and the zero-list option is constant. Equal windows at $t,u>=B$ therefore propagate to all later shifts.

From $t=B+W+1$ onward, all stored values are in $\{0,…,B\}$. Pad each window to width $W$ and include a padded zero list. There are $(W+1)^k W$ entries and at most $C$ states. Two of the first $C+1$ states coincide; take the earlier endpoint and the gap as $N$ and $p$. #h(1fr) $square.stroked$

*Example (three heaps).* With $k=2,W=3$, the certificate checks every entry through column 13. The full windows at 9 and 13 match, giving period 4 from 9. Finite comparisons extend the $(2,3)$ tail to 7:
$ (G((2,3);6), …, G((2,3);12)) = (4,3,2,4,5,3,2). $
The mismatch at 6 and 10 rules out an earlier onset. The values at 8, 9 and 10 differ from the value at 7, ruling out periods 1, 2 and 3. Both arguments use the period-transfer observation in Section 3. Since $10^12$ is congruent to 8 modulo 4, $G((2,3);10^12)=2$.

*Formalization.* #raw("ManyMinnie.lean") verifies Theorem 3 and the exact example, with the finite certificate checked by kernel reduction. This does not resolve the separate many-heap winning-strategy conjecture.

= References

#block[\[1\] T. Mullen and R. Nowakowski, #emph[The self-referential impartial game MINNIE], Integers *20* (2020), G8, §3, Question 11. #link("https://doi.org/10.5281/zenodo.10802373")[doi:10.5281/zenodo.10802373].] <ref1>
#block[\[2\] U. Larsson, I. Saha, and M. Yokoo, #emph[Subtraction games in more than one dimension], Theoretical Computer Science *1016* (2024), 114775, Theorem 7. #link("https://doi.org/10.1016/j.tcs.2024.114775")[doi:10.1016/j.tcs.2024.114775].] <ref2>
