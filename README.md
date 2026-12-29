# insertion-covering-lean

Standalone, zero-import Lean `4.37.1` formalization of exact large-alphabet insertion covering numbers for `google-deepmind/formal-conjectures#12843` (`arXiv:2606.15379`, Xie-Sun-Ge Section VII, `insertion_density`).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false InsertionCovering.lean` (`0` errors, `0` warnings).
- All 7 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (with `insertion_cover_n1_exact` using only `[propext, Quot.sound]`).

## Main Result

For ALL `q : Nat`, the exact minimum size of a `1`-insertion cover of `[q]^2` (every triple `(x, y, z) in [q]^3` contains one of `(x, y), (x, z), (y, z)`) is:

```text
I(q, 2, 1) = (q * q + 1) / 2
```

with zero `O(q)` error, hence `insertion_density 2 1 = 1 / 2`.

## Theorems (`InsertionCovering.lean`)

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `insertion_cover_n2_r1_exact` | `[propext, Classical.choice, Quot.sound]` | Exact `I(q, 2, 1) = (q * q + 1) / 2` for all `q : Nat`. |
| `insertion_cover_n2_r1_lower` | `[propext, Classical.choice, Quot.sound]` | Non-codeword digraph has no transitive triangle -> `totalDeg(a) + totalDeg(b) <= 2 * q` -> Cauchy-Schwarz gives `2 * |E| <= q^2` -> `|C| >= (q * q + 1) / 2`. |
| `halfCover_isCover21` | `[propext, Classical.choice, Quot.sound]` | 2-partition `A^2 u B^2` (`A = [0, q/2)`, `B = [q/2, q)`) covers every triple in `[q]^3`. |
| `halfCover_size` | `[propext, Classical.choice, Quot.sound]` | Exact size `codeSize q (halfCover q) = (q * q + 1) / 2`. |
| `insertion_cover_n1_exact` | `[propext, Quot.sound]` | Exact `I(q, 1, R) = q` (hence `insertion_density 1 R = 1`). |
| `modCover_is_R_insertion_cover` | `[propext, Classical.choice, Quot.sound]` | For all `R : Nat`, `(R + 1)`-partition `a % (R + 1) = b % (R + 1)` covers every length-`(R + 2)` word (pigeonhole). |
| `nat_cauchy_schwarz` | `[propext, Classical.choice, Quot.sound]` | Discrete Cauchy-Schwarz over `List Nat`. |

(Honest scope note: `modCover` size formula `insertion_cover_n2_partition_upper` mentioned in header lines 28-32 is a follow-up theorem and is not yet proved in `InsertionCovering.lean`.)

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false InsertionCovering.lean
shasum -a 256 -c SHA256SUMS.txt
```

To print axioms for all 7 headline theorems:

```sh
{ cat InsertionCovering.lean; printf '
#print axioms InsertionCovering.insertion_cover_n1_exact
#print axioms InsertionCovering.insertion_cover_n2_r1_lower
#print axioms InsertionCovering.halfCover_isCover21
#print axioms InsertionCovering.halfCover_size
#print axioms InsertionCovering.insertion_cover_n2_r1_exact
#print axioms InsertionCovering.modCover_is_R_insertion_cover
#print axioms InsertionCovering.nat_cauchy_schwarz
'; } | lean -DautoImplicit=false --stdin
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
