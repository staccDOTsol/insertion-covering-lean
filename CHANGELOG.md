# Changelog

## 2026-12-29T13:52:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` proof of exact large-alphabet insertion covering numbers `I(q, 2, 1) = (q * q + 1) / 2` for all `q : Nat` (giving `insertion_density 2 1 = 1 / 2`), exact `I(q, 1, R) = q`, and pigeonhole `modCover_is_R_insertion_cover` for `google-deepmind/formal-conjectures#12843` (`arXiv:2606.15379` Section VII).
- **Changed files:** `InsertionCovering.lean` (`699L`, `31,495B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** New exact closed-form result `I(q, 2, 1) = (q * q + 1) / 2` with zero `O(q)` error (all `q : Nat`).
- **Verification status:** `lean -DautoImplicit=false InsertionCovering.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `sorry`, `0` `native_decide`; `7/7` headline theorems strictly within `[propext, Classical.choice, Quot.sound]` (`insertion_cover_n1_exact` uses `[propext, Quot.sound]`); `SHA256SUMS.txt` verified `4/4 OK`.
