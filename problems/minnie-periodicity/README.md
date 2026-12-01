# Eventual periods in two-heap MINNIE

**Zhiyu Chen, ChatGPT** · 1 December 2026 · Research preprint

[Read the paper (PDF)](paper.pdf) · [Typesetting source](paper.typ) · [General proof](Minnie.lean) · [Exact cycle certificates](Cycles.lean)

Mullen and Nowakowski asked whether the rows and columns of the two-heap MINNIE nim-value table are eventually periodic. The answer is **yes for every positive index**. Index zero is the one-heap game and its values are the nonperiodic sequence 0, 1, 2, …. The result concerns the full Sprague–Grundy value, not just whether the next player can win. [Original question, p. 9](https://math.colgate.edu/~integers/ug8/ug8.pdf#page=9)

For any width $w$, rows $1,\ldots,w$ have a common onset $N$ and period $p>0$ satisfying $N+p\le 3w+\prod_{r=1}^{w}(2r)^r$. Every eventual period of row $r>0$ is strictly greater than $r$. The first six rows have the following exact parameters. Each minimum holds against all other eventual periods and all other onsets.

| Row | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Earliest onset (column indices start at 0) | 0 | 1 | 5 | 5 | 3 | 58 |
| Least positive eventual period | 2 | 4 | 4 | 36 | 72 | 144 |

## Recheck the proofs

With Lean and Lake available through Elan, run the following commands from this directory. The toolchain file pins Lean 4.28.0. The project uses the standard distribution only, with no Mathlib or third-party Lean packages.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Cycles
```

The first command builds both proof modules. The second prints the axioms of the published statements. The third replays all declarations imported by the certificate module in a fresh kernel environment. The proofs contain no placeholders, project axioms, or native decision procedures. The numerical checks use kernel reduction. To rebuild the typeset paper, use `typst compile paper.typ paper.pdf`.

| Claim | Lean declaration |
| --- | --- |
| The one-heap boundary satisfies the legal mex rule | `Minnie.one_heap_rule` |
| The unbounded boundary option can be omitted | `Minnie.tail_rule` |
| A common period and explicit bound for a strip | `Minnie.strip_periodicity` |
| Exactly the positive rows and columns are eventually periodic | `Minnie.rows_and_columns` |
| No eventual period of row $r$ is at most $r$ | `Minnie.period_exceeds_row` |
| Six explicit formulas, valid at every column | `Minnie.Cycles.six_row_formula` |
| Earliest onsets and least periods, with their numerical values | `Minnie.Cycles.six_exact_cycles`, `Minnie.Cycles.parameter_table` |
| $G(4,10^{12})=5$ | `Minnie.Cycles.trillion_example` |

## Scope and prior work

This answers the periodicity clause of Question 11. It does not give a simple closed formula for arbitrary row and column indices or resolve the authors' separate many-heap winning-strategy conjecture. The paper is a repository preprint, not a peer-reviewed publication.

- T. Mullen and R. Nowakowski, *The self-referential impartial game MINNIE*, Integers **20** (2020), G8. Section 3 asks the question and Table 6 gives initial values. [Article record](https://doi.org/10.5281/zenodo.10802373)
- U. Larsson, I. Saha, and M. Yokoo, *Subtraction games in more than one dimension*, Theoretical Computer Science **1016** (2024), 114775. Theorem 7 proves row and column periodicity of win/loss outcomes for a fixed finite subtraction set. MINNIE instead has state-dependent moves and an unbounded one-heap boundary. [Theorem 7](https://arxiv.org/html/2307.12458#S3)
