# Source manuscript and intentional strengthening

## Frozen draft manuscript

- **Title**: *Grothendieck groups and projective–injective counting for exact categories with a projective generator*
- **Author**: Haruhisa Enomoto
- **Source path**: `paper/resolving-pic/main.tex`
- **Repository commit**: `9e061a583` (frozen 29 December 2026)

| File | SHA-256 |
| --- | --- |
| `main.tex` | `a0371baed20726773277b6a516199d5b04587285b78b38796ec7811ec8af9f25` |
| `main.pdf` | `bc3828336209ef3aef4dcd5214856d7e84f7e71c9f90db74d756475ed28d80e1` |
| `main.aux` | `6c0f367372721abff2b12846336f4867fa09f79d4f4b37e2b996db556b3c9293` |

## Intentional strengthening to arbitrary characteristic under splitness

The frozen draft manuscript states Theorems A (5.15), B (5.16), C (5.17), 5.1, 5.14, and 5.18 over algebraically closed fields of characteristic zero, and notes the split extension in Remark 5.19.

By author direction, this formalization proves the **strong all-characteristic split version**: over **every field `k`** under the split endomorphism-ring assumption, and hence unconditionally over **every algebraically closed field of arbitrary characteristic**.

- Sections 2–4 follow the draft manuscript directly (all arguments work over every field).
- Section 5 (`ResolvingPIC/Bimodule/`) implements both the characteristic-zero cyclic character-space proof (`CharacterSpace.lean`, `StableTrace.lean`) and the positive-characteristic powered cyclic-repetition engine (`WittLift.lean`, `TensorPower.lean`, `PoweredClosing.lean`, `BaseChange.lean`, `TraceTheorem.lean`), proving `BimoduleTraceTheorem` in arbitrary characteristic over every split finite-dimensional algebra.

## Headline theorem mapping

| Declaration in `ResolvingPIC.Challenge` | Frozen draft reference | Scope in Lean |
| --- | --- | --- |
| `mainExactSplit` | Theorem A (5.15), Corollary B (5.16), Remark 5.19 | Every field `k` under splitness |
| `mainExactAlgClosed` | Theorem A (5.15), Corollary B (5.16) | Every algebraically closed field `k`, arbitrary char |
| `resolvingPICSplit` | Theorem 5.14, Corollary 5.18, Remark 5.19 | Every field `k` under splitness |
| `resolvingPICAlgClosed` | Theorem 5.14, Corollary 5.18 | Every algebraically closed field `k`, arbitrary char |
| `auslanderSmaloSplit` | Theorem C (5.17), Remark 5.19 | Every field `k` under splitness |
| `auslanderSmaloAlgClosed` | Theorem C (5.17) | Every algebraically closed field `k`, arbitrary char |
| `dualizingCharacterizations` | Theorem 2.4 | Every field `k` |
| `bimoduleTraceTheorem` | Theorem 5.1 | Every field `k`, arbitrary char, every split algebra |

[Challenge.lean](../Challenge.lean) can be read and built independently of the manuscript using Mathlib alone.
