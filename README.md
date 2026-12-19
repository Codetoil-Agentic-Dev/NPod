# NPod

A Lean 4 / Mathlib formalization of the **N-pod**: N rays glued at a common point 0, with
an addition that is commutative, unital and continuous, but not associative once there are
at least three rays. The case of three rays is the **pleccative line** — positive, negative
and *pleccative* numbers.

## The addition

Numbers on the same ray add as usual. Numbers on two different rays cancel: the one with
the larger magnitude wins and keeps the difference. With rays `+`, `-` and `|`:

| Sum | Result |
|---|---|
| `3 + (-2)` | `1` |
| `3 + \|2` | `1` |
| `\|2 + \|2` | `\|4` |
| `1 + \|5` | `\|4` |

In the formalization the N-pod is the union of the nonnegative coordinate half-axes of
`ℝ^ι` (`ι` a finite type of rays, at least two of them), and the sum is the vector sum
retracted back onto the N-pod by subtracting its second-largest coordinate.

## What is proved

**The framework** (`RanMagma/Framework.lean`): Polish ANR unital magmas whose left and right
inverses are chosen by continuous maps into the Ran space (nonempty finite subsets),
together with their lax morphisms and semimodule/semibimodule classes that do not assume
associativity. Associative examples are exactly the Polish ANR topological groups.

**The N-pod** (`RanMagma/NPod.lean`), for any finite set of at least two rays:

* it is an example of the framework: Polish, an ANR, continuous addition, and every nonzero
  number has `N - 1` opposites, chosen continuously (the inverse map is 1-Lipschitz for the
  Hausdorff metric);
* any two numbers lie on a common line through 0 (a pair of rays), where the addition is
  ordinary addition — so it is **diassociative**, hence alternative, flexible and power
  associative;
* with three rays associativity fails, and so do all four Moufang identities and
  cancellation (`1|5 = |4 = -1|5`);
* **the addition is associative exactly when there are two rays** (`(ℝ, +)`);
* repeated sums, and scaling by `ℕ`, `ℚ≥0` and `ℝ≥0`, satisfy the semibimodule laws.

**Pleccatives** (`Pleccative.lean`) are the case `Plec := NPod (Fin 3)`: every instance is
inherited, and the headline results are restated in pleccative terms.

Not formalized: the tree metric, that no continuous associative structure can have its unit
at the branch point, that inverses near 0 are never unique, and that this addition is the
unique one agreeing with ordinary addition on each line.

## Building

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

| File | Contents |
|---|---|
| `RanMagma/Framework.lean` | ANRs, Ran-continuity, `RanInvertibleAddMagma`, lax morphisms, magma semimodules |
| `RanMagma/NPod.lean` | The N-pod: topology, addition, inverses, lines, failures, scaling |
| `Pleccative.lean` | Pleccatives as `NPod (Fin 3)` |

## Origin

The pleccative line comes from the
["Pleccative" meme on r/mathmemes](https://www.reddit.com/r/mathmemes/comments/1yar72j/pleccative/)
(created by @Kittenfacerb on Twitter); the cancellation addition was proposed in the
comments there.
