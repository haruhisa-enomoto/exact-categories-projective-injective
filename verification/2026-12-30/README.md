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
| `scripts/scan_axioms.py` | Covered 260 modules; scanned 5,072 project and 6,938 Tau Ceti declarations; axioms `#[Quot.sound, Classical.choice, propext]`, other `#[]` |

## Independent comparator and kernel replay (`./scripts/verify-comparator.sh`)

Exported 42 targets covering the 9 theorems in `comparator.json`, allowed axioms, quotient primitives, and Lake's primitive target list.

| Step | Verdict | Elapsed |
| --- | --- | ---: |
| Lake build | Passed | 2.4 s |
| Challenge export | Passed | 13.7 s |
| Solution export | Passed | 65.4 s |
| Direct Mathlib-only `Challenge.lean` build & export | Byte-identical to Lake challenge export | 8.2 s |
| `lake comparator` (statement match, axioms, Lean default kernel) | `Lean default kernel accepts the solution` / `Your solution is okay!` | 208.5 s |
| `con-ron --jobs=2 --verified` (Bubblewrap sandbox) | `con-ron: accepted 48449 declarations (--verified)` | 43.4 s |
| `NanoDa` (4 threads, Bubblewrap sandbox, advisory) | `NanoDa accepted the solution export.` | 49.3 s |

## SHA-256 digests

```text
2ed4320116a5607388a2e70eebb19b56bd29f30245fe7b64d50e18da5f68c595  Challenge.lean
bb821e87bd623b3ef83ee5bba03f079067e9167b92c432f4778868f0acfc9ac2  Solution.lean
bc8b0c8a8c0c38d4a593c70df4ce101ec8752cca028e9986a7128e26b219ae0f  comparator.json
dd73409f7105e0d68cf415b5624bb05ca35d4bd2f295f5e50c9d0aaf97094e1c  challenge.export
659dc86ea292182ebb9f5ca80e361af0375e72af838a9fc34a81ad26f2165379  solution.export
```
