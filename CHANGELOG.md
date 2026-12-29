# Changelog

## 2026-12-29T13:59:00Z - Add `InsertionCoveringAllR.lean` (exact `insertion_density 2 R = 1 / (R + 1)` for all `R : Nat`)

- **Summary:** Added standalone zero-import Lean `4.37.1` proof of Brown-Harary (1970) `k * ex(q, TT_{k+1}) <= (k - 1) * q^2` and exact lower bound `q^2 <= (R + 1) * I(q, 2, R)` for all `q, R : Nat`, completing the two-sided sandwich `q^2 <= (R + 1) * I(q, 2, R) <= q^2 + (R + 1)^2 / 4` and closing `insertion_density 2 R = 1 / (R + 1)` for all `R : Nat`. `InsertionCovering.lean`, `InsertionCoveringModSize.lean`, and `LICENSE` untouched byte-for-byte.
- **Changed files:** `InsertionCoveringAllR.lean` (`439L`, `20,559B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Complete exact lower bound `q * q <= (R + 1) * codeSize q inC` for all `q, R : Nat` (closing `insertion_density 2 R = 1 / (R + 1)` alongside `InsertionCoveringModSize.lean`).
- **Verification status:** Double-`PASS` (zero nits); `lean -DautoImplicit=false InsertionCoveringAllR.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `sorry`, `0` `native_decide`; `4/4` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`outNbrs_ttFree` uses `[propext]`); `SHA256SUMS.txt` verified `6/6 OK`.

## 2026-12-29T13:55:00Z - Add `InsertionCoveringModSize.lean` (exact `modCover R` size & uniform `1 / (R + 1)` upper bound)

- **Summary:** Added standalone zero-import Lean `4.37.1` proof of `modCover_is_R_insertion_cover`, `classCount_eq`, `modCover_size_eq_sum_sq`, `modCover_size_closed_form`, and `insertion_cover_n2_partition_upper` for all `q, R : Nat`, plus Brown-Harary (1970) prior-art note in `README.md`. `InsertionCovering.lean` untouched byte-for-byte.
- **Changed files:** `InsertionCoveringModSize.lean` (`385L`, `17,397B`), `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Exact identity `(R + 1) * codeSize q (modCover R) = q^2 + rem * (m - rem)` and uniform bound `4 * (R + 1) * codeSize q (modCover R) <= 4 * q^2 + (R + 1)^2` for all `q, R : Nat` (`insertion_density 2 R <= 1 / (R + 1)`).
- **Verification status:** Double-`PASS` (zero nits); `lean -DautoImplicit=false InsertionCoveringModSize.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `sorry`, `0` `native_decide`; `5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` verified `5/5 OK`.

## 2026-12-29T13:52:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` proof of exact large-alphabet insertion covering numbers `I(q, 2, 1) = (q * q + 1) / 2` for all `q : Nat` (giving `insertion_density 2 1 = 1 / 2`), exact `I(q, 1, R) = q`, and pigeonhole `modCover_is_R_insertion_cover` for `google-deepmind/formal-conjectures#12843` (`arXiv:2606.15379` Section VII).
- **Changed files:** `InsertionCovering.lean` (`699L`, `31,495B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** New exact closed-form result `I(q, 2, 1) = (q * q + 1) / 2` with zero `O(q)` error (all `q : Nat`).
- **Verification status:** `lean -DautoImplicit=false InsertionCovering.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `sorry`, `0` `native_decide`; `7/7` headline theorems strictly within `[propext, Classical.choice, Quot.sound]` (`insertion_cover_n1_exact` uses `[propext, Quot.sound]`); `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
