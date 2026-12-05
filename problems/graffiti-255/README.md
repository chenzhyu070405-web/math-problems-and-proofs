# The sharp coefficient in a total domination conjecture of Graffiti.pc

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Main Lean proof](SharpConstant.lean)

The sharp coefficient in Graffiti.pc Conjecture 255 is one. Every finite
connected simple graph of order at least two has total domination number
times maximum edge-neighborhood size strictly greater than the size of its
center. A family of graphs in which every vertex has eccentricity two makes
the ratio approach one. The first member is the 19-vertex counterexample
to the proposed coefficient two.

The proof uses Lean 4.33.1 and its standard library.

## Check the proofs

With Lean and Lake available through elan, run these commands from the directory
containing this README.

```shell
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose SharpConstant
```

Alternatively, run `node check-sharp.cjs` from this directory. The script runs
the same checks and checks the axiom list. On the Windows machine used to
prepare the paper it automatically finds the previously verified portable
toolchain. On other machines it uses Lake on the search path. To select an
existing toolchain explicitly, set `LEAN_BIN` to its bin directory.

## Proof guide

| File | Contents |
|---|---|
| `Graffiti255.lean` | Finite simple graphs, center and domination definitions, and the original independent 19-vertex counterexample. |
| `FiniteBounds.lean` | The covering inequality, its strict edge-neighborhood consequence, nonempty center, and existence of the two extremal invariants. |
| `RookFamily.lean` | Labeled rook family, distances, neighborhood counts and attained graph invariants for arbitrary natural indices. |
| `SharpConstant.lean` | Convergence from above, real-coefficient sharpness, nonattainment, additive deficit, and exact agreement with the original 19 labels. |
| `Audit.lean` | Main statements, transitive axiom lists, and checks of the admissible coefficient one and the inadmissible coefficient 1001/1000. |

The two real-coefficient statements are `Graffiti255.Sharp.sharp_constant_one`
and `Graffiti255.Sharp.sharp_constant_one_diameter_two`. Real numbers are
Dedekind lower cuts of Lean's signed rationals, ordered by inclusion. A
coefficient is admissible if its cut lies below the rational ratio of every
graph in the class. The graph library proves that the center is nonempty and
that the integer defining each invariant is attained. The second statement
restricts to graphs in which every eccentricity is exactly two.
The theorem real_counterexample supplies a family member below each given
real coefficient strictly greater than one.

`Graffiti255.Sharp.rook_tends_to_one` quantifies over every positive rational
epsilon and every sufficiently large index. `rook_tail_lt` provides an explicit
threshold. `same_nineteen_edges` compares the adjacency relations of the two
19-vertex descriptions on all ordered vertex pairs.

## Build the manuscript

Run `pdflatex -halt-on-error paper.tex` twice from this directory.
The figure is drawn in TikZ. The preamble and front matter are based on the
journal's [official template](https://www.dmlett.com/archive/DML-Template.zip),
retrieved on 19 November 2026. Its original ZIP has SHA-256
`4d086bed1ecc2788c232cd016e45de42560486c0be80219d4b62a1978b4464cc`.
The author fields and editorial dates are left out of this working version.

See the [priority check](research/priority-check.txt), [search records](research/search-records.json) and [Lean verification transcript](verification/lean-check.txt).
