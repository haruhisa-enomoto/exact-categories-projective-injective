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
| `lake build ResolvingPIC Challenge Solution` | Passed (7,531 jobs, 0 errors, 0 warnings outside `Challenge.lean`'s 9 stubs) |
| `scripts/check-lean-sources.py` | Verified 235 Tau Ceti source digests; checked 262 sources and parsed 262 module headers |
| `scripts/generate_challenge.py --check` | Passed (`Challenge.lean` matches `ResolvingPIC/Statement.lean` + 9 stubs) |
| `scripts/audit_axioms.py` | 9 queried declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/scan_axioms.py` | Covered 260 modules; scanned 5,072 project and 6,938 Tau Ceti declarations; axioms `#[Quot.sound, Classical.choice, propext]`, other `#[]` |

## Independent comparator and kernel replay (`./scripts/verify-comparator.sh`)

Exported 42 targets covering the 9 theorems in `comparator.json`, allowed axioms, quotient primitives, and Lake's primitive target list.

| Step | Verdict | Elapsed |
| --- | --- | ---: |
| Lake build | Passed | 1.7 s |
| Challenge export | Passed | 4.6 s |
| Solution export | Passed | 36.8 s |
| Direct Mathlib-only `Challenge.lean` build & export | Byte-identical to Lake challenge export | 7.4 s |
| `lake comparator` (statement match, axioms, Lean default kernel) | `Lean default kernel accepts the solution` / `Your solution is okay!` | 184.1 s |
| `con-ron --jobs=2 --verified` (Bubblewrap sandbox) | `con-ron: accepted 48449 declarations (--verified)` | 31.4 s |
| `NanoDa` (4 threads, Bubblewrap sandbox, advisory) | `NanoDa accepted the solution export.` | 38.8 s |

## SHA-256 digests

```text
a6b7967b3c0363a3144391530d8f6b0fbac5827ada7165d1c1590d0b702eb69e  Challenge.lean
e19afd99c574179cd5f90c5d3dff9141044fc9c19867766715f3fcb6fcbf9b87  Solution.lean
5921047119c5370fd44b65e77fca729999502e120e978c3f6d2decacc4cf4c81  comparator.json
070fac8aa2a72591fbac805cef972de530f5a3a35a602a0065d6c703fc3ccc9b  challenge.export
81786517b14895c66eab2ec62fc7987a6fc4eedf27da582bacdf633ed0693025  solution.export
```
