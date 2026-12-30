# Verification

## What is compared

[Challenge.lean](../Challenge.lean) imports Mathlib only (33 Mathlib modules, 997 lines). It contains all definitions used by the nine headline statements and one `sorry` per statement. [ExactCategoriesProjectiveInjective/Statement.lean](../ExactCategoriesProjectiveInjective/Statement.lean) is the canonical statement source (verified byte-for-byte in sync by `scripts/generate_challenge.py --check`). [Solution.lean](../Solution.lean) imports `ExactCategoriesProjectiveInjective` without importing `Challenge` and proves all nine targets.

| Name in `ExactCategoriesProjectiveInjective.Challenge` | Content |
| --- | --- |
| `mainExactSplit` | Theorem A & Corollary B over every field under splitness |
| `mainExactAlgClosed` | Theorem A & Corollary B over every algebraically closed field (arbitrary char) |
| `mainExactOneSidedSplit` | Remark 5.19 (injective cogenerator & finite-rank free `K₀` assuming only `End(P)` split) |
| `resolvingCountingSplit` | Theorem 5.14 & Corollary 5.18 over every field under splitness |
| `resolvingCountingAlgClosed` | Theorem 5.14 & Corollary 5.18 over every algebraically closed field (arbitrary char) |
| `auslanderSmaloSplit` | Theorem C (Auslander–Smalø equality) over every field under splitness |
| `auslanderSmaloAlgClosed` | Theorem C over every algebraically closed field (arbitrary char) |
| `dualizingCharacterizations` | Theorem 2.4 (six equivalent characterizations of dualizing `k`-varieties over every field) |
| `bimoduleTraceTheorem` | Theorem 5.1 (all-characteristic Bimodule Trace Theorem over every split algebra) |

The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce the checks

Use Linux, Python 3.10+, Git, and Bubblewrap (`bwrap`). The build and Lean's kernel use `v4.37.0-rc1`; for this toolchain, Palomar's pinned `checker-revisions.json` selects `con-ron` from `v4.37.0-rc2` (`scripts/verify_comparator.py` checks its SHA-256 before running).

From the package root:

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc2
python3 scripts/check-lean-sources.py
python3 scripts/generate_challenge.py --check
lake exe cache get
lake build ExactCategoriesProjectiveInjective Challenge Solution
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

Note that `.lake/packages` must be a real directory (not a symlink) for `./scripts/verify-comparator.sh`.

### What each check establishes

1. `scripts/check-lean-sources.py` verifies module headers, line limits (≤ 10,000 lines), Lean parser checks on every module header, and SHA-256 digests of all 235 vendored Tau Ceti files against `vendor/TauCeti/upstream.json`.
2. `scripts/generate_challenge.py --check` verifies that `Challenge.lean` matches `ExactCategoriesProjectiveInjective/Statement.lean` plus the nine comparison stubs.
3. `scripts/audit_axioms.py` checks `#print axioms` on all nine `ExactCategoriesProjectiveInjective.Challenge.*` declarations (only `propext`, `Classical.choice`, `Quot.sound`).
4. `scripts/scan_axioms.py` loads every library module and every vendored Tau Ceti module and scans all declarations (including private ones) to confirm no custom axioms or `sorryAx` appear anywhere in the proof closure.
5. `./scripts/verify-comparator.sh`:
   - exports `Challenge` and `Solution` using Lake's pinned primitive target list;
   - builds `Challenge.lean` directly against Lean + Mathlib alone (no project or Tau Ceti artifacts on `LEAN_PATH`) and verifies byte-for-byte equality with the Lake challenge export;
   - runs `lake comparator` (statement comparison, axiom check, Lean kernel);
   - runs `con-ron --jobs=2 --verified` inside a Bubblewrap sandbox;
   - runs `nanoda_bin` (advisory) inside a Bubblewrap sandbox.

## Palomar preflight

On the standalone public repository, `.github/workflows/palomar-preflight.yml` runs `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` at pinned commit `44e9b92236abf993fa0e97c7d01046bd661a8d61` in `full` mode with profile `palomar-standard-v1` and `request_id: exactprojinj`. See [verification/README.md](../verification/README.md) for local replay results and digests.
