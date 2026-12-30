# Local verification on 30 December 2026

**Lean (`lake comparator`), `con-ron` (`--verified`), and `NanoDa` all accepted the proof of all nine headline theorems.**

## Toolchain and pins

- Lean / Lake / `leanexport` / `nanoda_bin`: `leanprover/lean4:v4.37.0-rc1`
- `con-ron`: `leanprover/lean4:v4.37.0-rc2` (SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`, matching Palomar's pinned `checker-revisions.json`)
- Mathlib: `92ac5b105c40dbce136526a6fc8256d5ea58f558`
- Tau Ceti (vendored subset in `vendor/TauCeti`): `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` (235 unmodified modules)

## Source, build, and axiom checks

| Check | Result |
| --- | --- |
| `scripts/sync_tauceti.py` | 235 Tau Ceti modules synced with SHA-256 manifest `vendor/TauCeti/upstream.json` |
| `lake build ExactCategoriesProjectiveInjective Challenge Solution` | Passed (7,531 jobs, 0 errors, 0 warnings outside `Challenge.lean`'s 9 stubs) |
| `scripts/check-lean-sources.py` | Verified 235 Tau Ceti source digests; checked 262 sources and parsed 262 module headers |
| `scripts/generate_challenge.py --check` | Passed (`Challenge.lean` matches `ExactCategoriesProjectiveInjective/Statement.lean` + 9 stubs) |
| `scripts/audit_axioms.py` | 9 queried declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/scan_axioms.py` | Covered 260 modules; scanned 5,073 project and 6,938 Tau Ceti declarations; axioms `#[Quot.sound, Classical.choice, propext]`, other `#[]` |

## Independent comparator and kernel replay (`./scripts/verify-comparator.sh`)

Exported 42 targets covering the 9 theorems in `comparator.json`, allowed axioms, quotient primitives, and Lake's primitive target list.

| Step | Verdict | Elapsed |
| --- | --- | ---: |
| Lake build | Passed | 1.6 s |
| Challenge export | Passed | 4.8 s |
| Solution export | Passed | 78.5 s |
| Direct Mathlib-only `Challenge.lean` build & export | Byte-identical to Lake challenge export | 13.8 s |
| `lake comparator` (statement match, axioms, Lean default kernel) | `Lean default kernel accepts the solution` / `Your solution is okay!` | 338.5 s |
| `con-ron --jobs=2 --verified` (Bubblewrap sandbox) | `con-ron: accepted 48449 declarations (--verified)` | 71.4 s |
| `NanoDa` (4 threads, Bubblewrap sandbox, advisory) | `NanoDa accepted the solution export.` | 87.2 s |

## SHA-256 digests

```text
b2545d8f03bc37feb003f485f2e20dcf3919f2d2662705e4ef3ad06432a80ccb  Challenge.lean
dcc48feaf6a687a83b07d8d5808fec8389f146767fc6197ede9fad0f75047df1  Solution.lean
bc8b0c8a8c0c38d4a593c70df4ce101ec8752cca028e9986a7128e26b219ae0f  comparator.json
77e9e7fb3f353f852076dc8e6505ea4e502b93fd0be42c1ca69ddea4fab69ddb  challenge.export
22d16e632d47b77701a90856b821f9bb4204c582f8fdc9ee375c43e7e1a13f26  solution.export
```
