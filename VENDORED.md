# Module provenance and upstream dependencies

## Upstream Lean dependencies

The formalization uses Lean `v4.37.0-rc1` and the following sources:

| Dependency | Revision | Role |
| --- | --- | --- |
| Mathlib | `92ac5b105c40dbce136526a6fc8256d5ea58f558` | Abelian and module categories, `FGModuleCat`, `Abelian.Ext`, tensor products, linear algebra, Witt vectors (`WittVector`), trace, Artinian/Noetherian rings, algebraically closed fields |
| Tau Ceti (local source package) | `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` | Quillen exact structures and inherited exact subcategories, Krull–Schmidt decomposition on `FGModuleCat`, minimal morphisms, approximations, Wakamatsu's lemma, `Ext` effacement, projective covers, semiperfect rings, finite-length modules |

## Vendored Tau Ceti subset (`vendor/TauCeti`)

The local Lake package `vendor/TauCeti` contains the minimal transitive closure
of **235 unmodified Lean modules** imported by `ResolvingPIC` from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/f98bd9c3c208db35fc8f57a4d28b8c152fb83008),
synchronized deterministically by `scripts/sync_tauceti.py`.

- Every vendored file is byte-identical to upstream and retains its original
  copyright headers and Apache 2.0 license notices.
- `vendor/TauCeti/upstream.json` records the upstream repository URL, commit
  SHA, and SHA-256 digest for all 235 files.
- `scripts/check-lean-sources.py` verifies all 235 digests and module headers.
- `Challenge.lean` and `ResolvingPIC/Statement.lean` do **not** import Tau Ceti;
  they import Mathlib only.

## Project modules (`ResolvingPIC/`)

All 26 Lean source files in `ResolvingPIC/`, `ResolvingPIC.lean`, `Challenge.lean`,
and `Solution.lean` are original to this formalization (see
[verification/module-origins.json](verification/module-origins.json)):

| Directory / File | Files | Lines | Role |
| --- | ---: | ---: | --- |
| `ResolvingPIC/Statement.lean` | 1 | 937 | Independent Mathlib-only definitions and all 9 headline theorem statements |
| `ResolvingPIC/Bimodule/` | 10 | 20,194 | All-characteristic Bimodule Trace Theorem (Section 5 + positive-char Witt/cyclic-repetition engine) |
| `ResolvingPIC/Modules/` | 2 | 3,656 | Radical, Loewy length, projective covers, `k`-duality `DΛ`, split `K₀^sp`, Krull–Schmidt counting |
| `ResolvingPIC/Approximations/` | 4 | 5,126 | Approximation category `App(𝒳)`, lifting, radical criteria, exact functorial approximation (Section 3) |
| `ResolvingPIC/Reduction/` | 2 | 4,914 | Endomorphism bimodule `B_F`, injective-valued functors, contractions, Theorem 5.14 (Section 4) |
| `ResolvingPIC/Exact/` | 3 | 9,168 | Opposite exact structure, Morita embedding, Theorem 2.4 dualizing characterizations, Theorems A/B/C, Remark 5.19, and corollaries (Section 2 & synthesis) |
| `ResolvingPIC/MainTheorems.lean`, `ResolvingPIC.lean`, `Challenge.lean`, `Solution.lean` | 4 | 1,149 | Root umbrella, main theorem re-exports, independent challenge, and solution |
| **Total** | **26** | **45,144** | |
