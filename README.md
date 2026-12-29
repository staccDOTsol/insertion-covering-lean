> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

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

(See `InsertionCoveringModSize.lean` below for the complete, zero-warning formalization of `insertion_cover_n2_partition_upper`.)

## Exact Size Bound for `(R + 1)`-Partition Covers (`InsertionCoveringModSize.lean`)

`InsertionCoveringModSize.lean` (`385L`, `17,397B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`) proves the exact closed-form size and uniform `1 / (R + 1)` upper bound for `modCover R` across ALL `q, R : Nat`:

| Theorem | Statement |
| --- | --- |
| `modCover_is_R_insertion_cover` | `modCover R` covers every word of length `>= R + 2` (pigeonhole). |
| `classCount_eq` | `classCount q m r = q / m + if r < q % m then 1 else 0` (`0 < m`, `r < m`). |
| `modCover_size_eq_sum_sq` | `codeSize q (modCover R) = sum_{r=0}^{R} (classCount q (R + 1) r)^2`. |
| `modCover_size_closed_form` | `codeSize q (modCover R) = rem * (d + 1)^2 + (m - rem) * d^2` (`m = R + 1, d = q / m, rem = q % m`). |
| `insertion_cover_n2_partition_upper` | Exact identity `m * codeSize q (modCover R) = q^2 + rem * (m - rem)` and uniform bound `4 * m * codeSize q (modCover R) <= 4 * q^2 + m^2` (establishing `insertion_density 2 R <= 1 / (R + 1)`). |

Prior-art note: Brown and Harary (1970) proved that the maximum arc count in a transitive-`K_{R+2}`-free digraph on `q` vertices is `2 * ex(q, K_{R+2})`, matching the complement of `modCover R` and establishing `insertion_density 2 R = 1 / (R + 1)` for all `R >= 1`.

## Complete Lower Bound & Exact Density for All `R` (`InsertionCoveringAllR.lean`)

`InsertionCoveringAllR.lean` (`439L`, `20,559B`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `4/4` theorems strictly within `[propext, Classical.choice, Quot.sound]`) proves Brown-Harary (1970) from scratch and closes `insertion_density 2 R = 1 / (R + 1)` for ALL `R : Nat`:

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `outNbrs_ttFree` | `[propext]` | If `V` has no transitive tournament `TT_{k+1}`, then `N^+(v)` is `TT_k`-free. |
| `edgeCountOn_split` | `[propext, Classical.choice, Quot.sound]` | Splitting arcs by `S = N^+(v)` gives `\|E(V)\| <= 2 * \|S\| * (\|V\| - \|S\|) + \|E(S)\|`. |
| `brown_harary_tt_free` | `[propext, Classical.choice, Quot.sound]` | Elementary Brown-Harary (1970) bound `k * \|E(V)\| <= (k - 1) * \|V\|^2` for all `k >= 1`. |
| `insertion_cover_n2_all_R_lower` | `[propext, Classical.choice, Quot.sound]` | Exact lower bound `q * q <= (R + 1) * codeSize q inC` for all `q, R : Nat`. |

Combined with `InsertionCoveringModSize.insertion_cover_n2_partition_upper`, this repo proves the complete, self-contained, zero-import two-sided exact sandwich for ALL `q, R : Nat`:

```text
q^2 <= (R + 1) * I(q, 2, R) <= q^2 + (R + 1)^2 / 4
```

hence `insertion_density 2 R = 1 / (R + 1)` for ALL `R : Nat`.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false InsertionCovering.lean
lean -DautoImplicit=false InsertionCoveringModSize.lean
lean -DautoImplicit=false InsertionCoveringAllR.lean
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
