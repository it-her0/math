# Lean supplement

These five modules accompany the preprint in the parent directory. They use
Lean 4.36.0 and its bundled `Std` library. The source files reproduce the
corresponding `Frame*.lean` modules from the research archive.

## Correspondence with the preprint

Lean uses zero-based indices. The preprint writes `r` for the number of rows,
`p = r - k` for the number of columns, and `s` for the column degree of one
block. In `FrameCount` and `FrameMean`, the arguments `n` and `r` stand for
the number of rows minus one and the column degree, respectively. In
`FrameExpansion`, `FrameLink`, and `FrameGap`, `t + 1` is the number of
columns or selected indices.

| # | Module | Preprint passage and formal statement |
|---|---|---|
| 1 | `FrameCount.lean` | “Multidegrees” and “Coefficient conditions.” `mem_matrices` and `matrices_nodup` show that the enumeration contains every matrix of weak-composition columns exactly once. `matrix_hits` gives the exact number of matrices whose designated entries are all at least a given threshold. `C` is the count of one column, defined by enumeration. |
| 2 | `FrameMean.lean` | The average minimum in “Coefficient conditions.” `gain_eq` sums the threshold counts, `average_bound` proves a discrete lower bound, and `mean_min` gives the denominator-cleared inequality for the expected normalized minimum. `cardinal_pos` proves that the enumerated sample space is nonempty. |
| 3 | `FrameExpansion.lean` | The determinant-adapted basis in “Coefficient conditions.” `minimum_spec` characterizes the number of copies of the diagonal product available in a monomial. `triangular` checks preservation of row and column degrees and the strict decrease in total diagonal exponent for every choice sequence containing a nonidentity permutation. `leading` checks the identity choice sequence. These are statements about exponent arrays and permutation sequences. |
| 4 | `FrameLink.lean` | The designated entries used for the average minimum. `decode_min` identifies the counted minimum with the bottom diagonal minimum by swapping row zero with the designated row in each column. `mean_diag` transfers the denominator-cleared mean bound to that statistic. In preprint notation the lower bound is `1/(2r^2)` for the mean of the minimum divided by `s`, with `s ≥ 2r^2` and `p ≤ r`. |
| 5 | `FrameGap.lean` | “A basis with simultaneous row and column bounds,” in the proof of the determinant gain. `gap` checks the weight deficit for a sorted set of `p` indices other than the last `p` indices, for nondecreasing integer weights. Its zero-based gap `a k - a (k-1)` corresponds to the preprint's `a_(k+1) - a_k`. |

The mean proof in Lean uses exact finite counts and a discrete inequality.
The preprint's displayed product and Riemann-sum argument are outside this
formalization. The supplement also leaves the polynomial coefficient
algebra and basis inversion, the real local-height estimates, the
Cauchy–Binet step, the variance and concentration estimates, the imposition
of coefficient conditions, and the height, vanishing, specialization,
nonvanishing, and covering arguments to the preprint. The statements of the
main theorems and their arithmetic applications have no Lean counterpart
in this supplement.

## Reproduce the checks

With Elan and toolchain `leanprover/lean4:v4.36.0` installed, run the following
from this directory. The build products and the generated audit file live in
a temporary directory.

```sh
sh <<'SH'
set -eu
src=$(pwd -P)
build=$(mktemp -d "${TMPDIR:-/tmp}/frame-lean.XXXXXXXX")
trap 'find "$build" -depth -delete' EXIT
(
  cd "$build"
  export LEAN_PATH="$(pwd -P)"
  lean +leanprover/lean4:v4.36.0 --version
  for module in FrameCount FrameMean FrameExpansion FrameLink FrameGap; do
    lean +leanprover/lean4:v4.36.0 -R "$src" -o "$module.olean" "$src/$module.lean"
  done
  {
    printf '%s\n' 'import FrameLink' 'import FrameGap'
    awk '/^theorem / { print "#print axioms Frame." $2 }' "$src"/Frame*.lean
  } > Audit.lean
  lean +leanprover/lean4:v4.36.0 Audit.lean
)
SH
```

All five modules type-checked without warnings with Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The audit reported only
Lean's standard axioms. Of the 47 theorem declarations, 17 use
`propext`, `Classical.choice`, and `Quot.sound`, 26 use `propext` and
`Quot.sound`, three use only `propext`, and one is axiom-free. The source
files contain no `sorry`, `admit`, or custom axiom declaration.
