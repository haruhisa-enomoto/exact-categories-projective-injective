# Verification records

The [verification guide](../docs/VERIFICATION.md) lists the commands for the
source check, challenge regeneration check, axiom audits, and independent
kernel replays. The [module inventory](module-origins.json) records provenance
for all project and vendored modules.

## 30 December 2026 · local verification

All required and advisory local checks passed:

- `lake build ResolvingPIC Challenge Solution`: 7,531 jobs, 0 errors, 0 warnings (outside the 8 intentional `sorry` stubs in `Challenge.lean`).
- `scripts/check-lean-sources.py`: 235 vendored Tau Ceti digests verified; 262 sources checked and parsed.
- `scripts/generate_challenge.py --check`: `Challenge.lean` matches `ResolvingPIC/Statement.lean` plus the 8 stubs.
- `scripts/audit_axioms.py`: all 8 `ResolvingPIC.Challenge.*` targets use only `propext`, `Classical.choice`, and `Quot.sound`.
- `scripts/scan_axioms.py`: 260 modules covered; 4,814 project declarations and 6,939 Tau Ceti declarations scanned; only `propext`, `Classical.choice`, `Quot.sound`.
- Direct Mathlib-only build of `Challenge.lean`: export matches Lake's `Challenge` export byte-for-byte.
- `lake comparator` (Lean default kernel): accepted all 8 targets (`256.6s`).
- `con-ron` (`v4.37.0-rc2`, `--jobs=2 --verified` in Bubblewrap): accepted 48,396 declarations (`46.0s`).
- `NanoDa` (4 threads in Bubblewrap, advisory): accepted the solution export (`53.6s`).

See [2026-12-30/README.md](2026-12-30/README.md) for full details and SHA-256 digests.
Hosted Palomar preflight and submission remain separate owner-initiated steps.
