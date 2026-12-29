# Local verification on 30 December 2026

**Lean (`lake comparator`), `con-ron` (`--verified`), and `NanoDa` all accepted the proof of all eight headline theorems.**

## Toolchain and pins

- Lean / Lake / `leanexport` / `nanoda_bin`: `leanprover/lean4:v4.37.0-rc1`
- `con-ron`: `leanprover/lean4:v4.37.0-rc2` (SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`, matching Palomar's pinned `checker-revisions.json`)
- Mathlib: `92ac5b105c40dbce136526a6fc8256d5ea58f558`
- Tau Ceti (vendored subset in `vendor/TauCeti`): `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` (235 unmodified modules)

## Source, build, and axiom checks

| Check | Result |
| --- | --- |
| `scripts/sync_tauceti.py` | 235 Tau Ceti modules synced with SHA-256 manifest `vendor/TauCeti/upstream.json` |
| `lake build ResolvingPIC Challenge Solution` | Passed (7,531 jobs, 0 errors, 0 warnings outside `Challenge.lean`'s 8 stubs) |
| `scripts/check-lean-sources.py` | Verified 235 Tau Ceti source digests; checked 262 sources and parsed 262 module headers |
| `scripts/generate_challenge.py --check` | Passed (`Challenge.lean` matches `ResolvingPIC/Statement.lean` + 8 stubs) |
| `scripts/audit_axioms.py` | 8 queried declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/scan_axioms.py` | Covered 260 modules; scanned 4,814 project and 6,939 Tau Ceti declarations; axioms `#[Quot.sound, Classical.choice, propext]`, other `#[]` |

## Independent comparator and kernel replay (`./scripts/verify-comparator.sh`)

Exported 41 targets covering the 8 theorems in `comparator.json`, allowed axioms, quotient primitives, and Lake's primitive target list.

| Step | Verdict | Elapsed |
| --- | --- | ---: |
| Lake build | Passed | 2.1 s |
| Challenge export | Passed | 5.2 s |
| Solution export | Passed | 41.7 s |
| Direct Mathlib-only `Challenge.lean` build & export | Byte-identical to Lake challenge export | 11.2 s |
| `lake comparator` (statement match, axioms, Lean default kernel) | `Lean default kernel accepts the solution` / `Your solution is okay!` | 256.6 s |
| `con-ron --jobs=2 --verified` (Bubblewrap sandbox) | `con-ron: accepted 48396 declarations (--verified)` | 46.0 s |
| `NanoDa` (4 threads, Bubblewrap sandbox, advisory) | `NanoDa accepted the solution export.` | 53.6 s |

## SHA-256 digests

```text
f5075a089f486ea76e7acef061b92ddddc1cf754d2c95106299c0a20bc45fd09  Challenge.lean
bdb542ab816a9e90d1b8ace9609248143ac2dd87c5d126a2c1e6874bed8fdfce  Solution.lean
9485697a4aded617002765c96784b45c2de4829963a9bfc4df7be475e241fed1  comparator.json
31e40b99cae95b628b42ee5a280a5b010e5853ce30a3e98130a49ff1da6efcfb  challenge.export
c2599a2defde70e99c72f299f6b1fae1cba46fb975f7c182c1e77f46d5614ecc  solution.export
```
