# Numerical semigroups with Buchweitz set {3,6}

**GPT and Zhiyu Chen** · Preprint · November 30, 2026

[Read the paper (PDF)](paper.pdf) · [Read the Markdown version](paper.md)

For every positive integer $t$, let $m=58t$. The numerical semigroup with gapset

$$
[1,m-1]\ \cup\ \{73t-1,109t-1,110t-1,116t-1\}
$$

has Buchweitz set exactly $\{3,6\}$. Orders three and six exceed the Buchweitz bound by one, while orders four and five attain equality. This answers Question 4.1 of [Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio](https://doi.org/10.1007/s00574-022-00322-8).

## Check the proof

In this directory, using Lean 4.28.0, run

```sh
lean -DautoImplicit=false -DwarningAsError=true Buchweitz.lean
```

The theorem `Buchweitz.family_theorem` covers all scales and all sum orders. The [verification record](verification.txt) gives the commands for the transitive axiom audit and a fresh kernel replay.

For an independent finite check, run `python check_counts.py`. It forms sums directly from the original gaps for three scales and twelve orders per scale.
