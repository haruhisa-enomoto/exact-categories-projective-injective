# Verification records

The [verification guide](../docs/VERIFICATION.md) lists the commands for the
source check, challenge regeneration check, axiom audits, and independent
kernel replays. The [module inventory](module-origins.json) records provenance
for all project and vendored modules.

## 30 December 2026 · local verification

All required and advisory local checks passed:

- `lake build ExactCategoriesProjectiveInjective Challenge Solution`: 7,531 jobs, 0 errors, 0 warnings (outside the 9 intentional `sorry` stubs in `Challenge.lean`).
- `scripts/check-lean-sources.py`: 235 vendored Tau Ceti digests verified; 262 sources checked and parsed.
- `scripts/generate_challenge.py --check`: `Challenge.lean` matches `ExactCategoriesProjectiveInjective/Statement.lean` plus the 9 stubs.
- `scripts/audit_axioms.py`: all 9 `ExactCategoriesProjectiveInjective.Challenge.*` targets use only `propext`, `Classical.choice`, and `Quot.sound`.
- `scripts/scan_axioms.py`: 260 modules covered; 5,072 project declarations and 6,938 Tau Ceti declarations scanned; only `propext`, `Classical.choice`, `Quot.sound`.
- Direct Mathlib-only build of `Challenge.lean`: export matches Lake's `Challenge` export byte-for-byte.
- `lake comparator` (Lean default kernel): accepted all 9 targets (`208.5s`).
- `con-ron` (`v4.37.0-rc2`, `--jobs=2 --verified` in Bubblewrap): accepted 48,449 declarations (`43.4s`).
- `NanoDa` (4 threads in Bubblewrap, advisory): accepted the solution export (`49.3s`).

See [2026-12-30/README.md](2026-12-30/README.md) for full details and SHA-256 digests.
Hosted Palomar preflight and submission remain separate owner-initiated steps.
