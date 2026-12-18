# Drillable Formal qLDPC Distance Certificates (`drillablehq/qldpc-formal-certs`)

Dedicated single-purpose repository of zero-dependency Lean 4 (`v4.34.0`) machine-checked CSS distance certificates by [Drillable](https://drillable.com) for the [unitaryfoundation/qldpc-challenge](https://github.com/unitaryfoundation/qldpc-challenge) leaderboard.

- **Maintainer / Push Access:** Sole push access is held by `@jallen` (Jared Allen, `jared@drillable.com`).
- **Broader Drillable Proofs & Verifiers:** [drillablehq/proofs](https://github.com/drillablehq/proofs) and [drillable.com](https://drillable.com).
- **Dependencies:** None (`Init`-only Lean 4 `v4.34.0`, zero Mathlib, zero LFS blobs, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`).

---

## Certified Codes

### `[[144, 12, 12]]` IBM Gross Code (`codes/144-12-12.json`)

- **Binding SHA-256 (`checks_sha256`):** `26a8abbca98e650185b3a9518cc0eaee51fe42910895375217a626781256b678`
- **Theorem:** `QldpcFormal.Cert144.gross_144_12_12_exact_css_certificate`
- **Axioms:** `[propext, Classical.choice, Quot.sound]`

Proves directly in Lean 4's kernel:
1. CSS commutation: `H_X H_Z^T = 0` over GF(2) (`CssCommute HX HZ`).
2. Exact ranks via verified RREF basis witnesses: `rank(H_X) = 66` and `rank(H_Z) = 66` (`k = 144 - 66 - 66 = 12`).
3. Exact X-distance `d_X = 12`: every nontrivial X-logical operator has Hamming weight at least 12, paired with an explicit weight-12 X-logical witness in `ker(H_Z) \ rowSpan(H_X)`.
4. Exact Z-distance `d_Z = 12`: transferred from `d_X >= 12` by a verified bijective X/Z duality permutation (`zxSwap`), paired with an explicit weight-12 Z-logical witness in `ker(H_X) \ rowSpan(H_Z)`.

### Replay

```sh
lake build QldpcFormal.Cert144
python3 scripts/check_binding.py
```

---

### `[[90, 8, 10]]` IBM Nature 2024 Bivariate Bicycle Code (`codes/90-8-10.json`)

- **Binding SHA-256 (`checks_sha256`):** `26ab836d65362e3010d5708a75d33e22113b88343ae9abe2f4996a6fb1d3557b`
- **Theorem:** `QldpcFormal.Cert90.bb_90_8_10_exact_css_certificate`
- **Axioms:** `[propext, Classical.choice, Quot.sound]`
- **Replay:** `lake build QldpcFormal.Cert90 && python3 scripts/check_binding.py --module Cert90Data`

### `[[108, 8, 10]]` IBM Nature 2024 Bivariate Bicycle Code (`codes/108-8-10.json`)

- **Binding SHA-256 (`checks_sha256`):** `532a244bb707a9a43fdc8d05cfcc78ea4063d6419a8bd64e039261ef81ec2a55`
- **Theorem:** `QldpcFormal.Cert108.bb_108_8_10_exact_css_certificate`
- **Axioms:** `[propext, Classical.choice, Quot.sound]`
- **Replay:** `lake build QldpcFormal.Cert108 && python3 scripts/check_binding.py --module Cert108Data`

### `[[126, 12, 10]]` Bivariate Bicycle Code (`codes/126-12-10.json`)

- **Binding SHA-256 (`checks_sha256`):** `94779a3fb5583cbe524a6fe21000e1cc5d96c57c979bf77191c7a40978f1a869`
- **Theorem:** `QldpcFormal.Cert126.bb_126_12_10_exact_css_certificate`
- **Axioms:** `[propext, Classical.choice, Quot.sound]`
- **Replay:** `lake build QldpcFormal.Cert126 && python3 scripts/check_binding.py --module Cert126Data`
