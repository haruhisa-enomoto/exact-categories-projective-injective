# Grothendieck groups and projective–injective counting for exact categories with a projective generator

[Independent statements](Challenge.lean) · [Main proofs](ExactCategoriesProjectiveInjective/MainTheorems.lean) · [Paper correspondence](docs/PAPER-CORRESPONDENCE.md) · [Manuscript notes](docs/MANUSCRIPT.md) · [Verification](docs/VERIFICATION.md)

This Lean 4 project formalizes Haruhisa Enomoto's *Grothendieck groups and projective–injective counting for exact categories with a projective generator* in its **strong all-characteristic split form**: over **every field `k`** under the split endomorphism-ring assumption (including the one-sided split exact-category result of Remark 5.19), and hence unconditionally over **every algebraically closed field of arbitrary characteristic**. The project is intended for researchers in representation theory of finite-dimensional algebras, exact categories, and homological algebra.

The frozen draft manuscript proves Sections 2–4 over every field (with splitness where stated), Theorem 5.1 for split finite-dimensional algebras over any field of characteristic zero, and Theorems A, B, C, and 5.14–5.18 over algebraically closed fields of characteristic zero (noting the split and one-sided split extensions in Remark 5.19). By author direction, this formalization covers every numbered mathematical statement in Sections 2–5 of the draft and strengthens Section 5 to arbitrary characteristic via the powered cyclic-repetition character formula over a truncated Witt-vector ring `W_{r+1}(K)`.

## The nine compared theorems

All nine statements live in [Challenge.lean](Challenge.lean) (importing only Mathlib) and are proved in [Solution.lean](Solution.lean) from the `ExactCategoriesProjectiveInjective` library without importing `Challenge`.

1. **Theorem A & Corollary B (all fields, split)** · `ExactCategoriesProjectiveInjective.Challenge.mainExactSplit`
   Over any field `k`, let `(C, E)` be an essentially small, idempotent-complete, Hom-finite `k`-linear exact category with a projective generator `P` whose underlying additive category is a dualizing `k`-variety. If every indecomposable projective and every indecomposable injective of `E` has split endomorphism ring, then `E` admits an injective cogenerator `I`, the sets of isomorphism classes of indecomposable projectives and injectives are finite of equal cardinality `n`, and `K₀(C, E) ≅ ℤⁿ`.
2. **Theorem A & Corollary B (all algebraically closed fields)** · `ExactCategoriesProjectiveInjective.Challenge.mainExactAlgClosed`
   Unconditional corollary of `mainExactSplit` over every algebraically closed field `k` in arbitrary characteristic.
3. **Remark 5.19 (one-sided splitting)** · `ExactCategoriesProjectiveInjective.Challenge.mainExactOneSidedSplit`
   Over any field `k`, under the same exact-category hypotheses as `mainExactSplit` but assuming *only* that `End_C(P)` is split (with no splitness assumption on injectives), `E` admits an injective cogenerator `I` and `K₀(C, E)` is free abelian of finite rank.
4. **Resolving subcategory counting (all fields, split)** · `ExactCategoriesProjectiveInjective.Challenge.resolvingCountingSplit`
   Over any field `k`, let `Λ` be a split finite-dimensional `k`-algebra and `𝒳 ⊆ mod Λ` a contravariantly finite resolving subcategory whose indecomposable `Ext`-injectives have split endomorphism rings. Then `𝒳` admits an injective cogenerator `I`, `# ind 𝒫(𝒳) = # ind ℐ(𝒳) = n`, and `K₀(𝒳) ≅ ℤⁿ`.
5. **Resolving subcategory counting (all algebraically closed fields)** · `ExactCategoriesProjectiveInjective.Challenge.resolvingCountingAlgClosed`
   Unconditional corollary over every algebraically closed field `k` in arbitrary characteristic.
6. **Theorem C — Auslander–Smalø equality (all fields, split)** · `ExactCategoriesProjectiveInjective.Challenge.auslanderSmaloSplit`
   Over any field `k`, let `Λ` be a finite-dimensional `k`-algebra and `𝒞 ⊆ mod Λ` a functorially finite extension- and summand-closed subcategory. If either `ind 𝒫(𝒞)` or `ind ℐ(𝒞)` is finite and every indecomposable `Ext`-projective and `Ext`-injective of `𝒞` has split endomorphism ring, then both sets are finite of equal cardinality `n` and `K₀(𝒞) ≅ ℤⁿ`.
7. **Theorem C — Auslander–Smalø equality (all algebraically closed fields)** · `ExactCategoriesProjectiveInjective.Challenge.auslanderSmaloAlgClosed`
   Unconditional corollary over every algebraically closed field `k` in arbitrary characteristic.
8. **Theorem 2.4 — Dualizing `k`-variety characterizations (every field)** · `ExactCategoriesProjectiveInjective.Challenge.dualizingCharacterizations`
   Over every field `k`, for an essentially small, idempotent-complete, Hom-finite `k`-linear exact category `(C, E)` with a projective generator `P`, establishes the equivalence of the six characterizations of `C` being a dualizing `k`-variety (functorially finite module-category realization, weak kernels + enough injectives, finite admissible filtration by `add T`, contravariant/functorial finiteness of the Morita image `ℙ(C)`, and right `ℙ(C)`-approximations of simple `End(P)`-modules).
9. **Theorem 5.1 — All-characteristic Bimodule Trace Theorem** · `ExactCategoriesProjectiveInjective.Challenge.bimoduleTraceTheorem`
   Over any field `k` of arbitrary characteristic and any split finite-dimensional `k`-algebra `Γ`, if `B` is a finite-dimensional biprojective `Γ`-bimodule with a counit `ε : B → Γ` whose left and right contractions `B ⊗_Γ B → B` are stably invertible modulo projective bimodules, then the induced endomorphisms `- ⊗_Γ B` on `K₀^sp(proj Γ)` and `B ⊗_Γ -` on `K₀^sp(proj Γᵒᵖ)` have equal integer traces.

## Proof architecture and reading guide

Start at [ExactCategoriesProjectiveInjective/MainTheorems.lean](ExactCategoriesProjectiveInjective/MainTheorems.lean). The library has 23 modules under `ExactCategoriesProjectiveInjective/` (45,149 physical lines across 26 project files, organized strictly by mathematical topic):

| Area | Modules | Mathematical content |
| --- | --- | --- |
| Independent statements | [Statement.lean](ExactCategoriesProjectiveInjective/Statement.lean) | Mathlib-only definitions and all 9 headline theorem types |
| Module foundations | [RadicalAndCover.lean](ExactCategoriesProjectiveInjective/Modules/RadicalAndCover.lean), [DualityAndK0.lean](ExactCategoriesProjectiveInjective/Modules/DualityAndK0.lean) | Radical, Loewy length, projective covers, `k`-duality `DΛ`, split `K₀^sp`, Krull–Schmidt counting |
| Functorial approximations (Section 3) | [AppCategory.lean](ExactCategoriesProjectiveInjective/Approximations/AppCategory.lean), [RadicalCriteria.lean](ExactCategoriesProjectiveInjective/Approximations/RadicalCriteria.lean), [RadicalLift.lean](ExactCategoriesProjectiveInjective/Approximations/RadicalLift.lean), [ExactApproximation.lean](ExactCategoriesProjectiveInjective/Approximations/ExactApproximation.lean) | Idempotent-complete category `App(𝒳)`, prescribed lifting along exact approximations, additive radical extension criteria, exact functorial approximation `0 → YY → XX → id → 0` (minimal on simples), injective cogenerator `I = XX(DΛ)`, `K₀(𝒳)` rank formula |
| Bimodule reduction (Section 4) | [InjFunctors.lean](ExactCategoriesProjectiveInjective/Reduction/InjFunctors.lean), [BimoduleReduction.lean](ExactCategoriesProjectiveInjective/Reduction/BimoduleReduction.lean) | Endomorphism bimodule `B_F = Hom_Λ(N, F N)` for `N = Λ ⊞ I`, split-free Yoneda trace bridge (`prop_kernel_biprojective_and_traces`), split-epimorphic contractions `ε_L, ε_R` with projective bimodule kernels `B_{XX ∘ YY}` and `B_{YY ∘ XX}` (`prop_contractions`), Theorem 5.14 (`resolvingCountingSplit_main`) |
| All-char Bimodule Trace Theorem (Section 5) | [SplitAlgebra.lean](ExactCategoriesProjectiveInjective/Bimodule/SplitAlgebra.lean), [BalancedTensor.lean](ExactCategoriesProjectiveInjective/Bimodule/BalancedTensor.lean), [ProjectiveTrace.lean](ExactCategoriesProjectiveInjective/Bimodule/ProjectiveTrace.lean), [CharacterSpace.lean](ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean), [StableTrace.lean](ExactCategoriesProjectiveInjective/Bimodule/StableTrace.lean), [WittLift.lean](ExactCategoriesProjectiveInjective/Bimodule/WittLift.lean), [TensorPower.lean](ExactCategoriesProjectiveInjective/Bimodule/TensorPower.lean), [PoweredClosing.lean](ExactCategoriesProjectiveInjective/Bimodule/PoweredClosing.lean), [BaseChange.lean](ExactCategoriesProjectiveInjective/Bimodule/BaseChange.lean), [TraceTheorem.lean](ExactCategoriesProjectiveInjective/Bimodule/TraceTheorem.lean) | Characteristic-0 cyclic character space `Ch(Γ)` and closing lemma; positive-char truncated Witt-vector ring `W_{r+1}(K)` of characteristic `p^{r+1}`, cyclic repetition of tensor powers, powered closing lemma, Frobenius comparison, and Theorem 5.1 in every characteristic |
| Exact categories & main theorems (Section 2 & synthesis) | [MoritaEmbedding.lean](ExactCategoriesProjectiveInjective/Exact/MoritaEmbedding.lean), [Dualizing.lean](ExactCategoriesProjectiveInjective/Exact/Dualizing.lean), [MainResults.lean](ExactCategoriesProjectiveInjective/Exact/MainResults.lean), [MainTheorems.lean](ExactCategoriesProjectiveInjective/MainTheorems.lean) | Opposite exact structure, Morita embedding `ℙ : C ≃ 𝒳 ⊆ mod End(P)` with all-degree `Ext` comparison and unsplit projective-simple counting, Auslander–Smalø enough projectives/injectives, special syzygy descent, minimal-simple Loewy filtration, Theorem 2.4, Theorems A/B/C, Remark 5.19, and all corollaries |

## Build and check

Use Lean `v4.37.0-rc1` (with `elan toolchain install leanprover/lean4:v4.37.0-rc2` for the pinned `con-ron` binary):

```sh
lake exe cache get
lake build ExactCategoriesProjectiveInjective Challenge Solution
python3 scripts/check-lean-sources.py
python3 scripts/generate_challenge.py --check
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

[Challenge.lean](Challenge.lean) imports only Mathlib and contains only the nine comparison stubs. [Solution.lean](Solution.lean) proves all nine without importing `Challenge`. Only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` are used. See [docs/VERIFICATION.md](docs/VERIFICATION.md) and [verification/README.md](verification/README.md) for replay logs and digests.

## Provenance and license

Haruhisa Enomoto directed the AI coding agents (Antigravity) that wrote this formalization on 29–30 December 2026. No independent human review has been recorded, and no priority claim is made. The project includes 235 unmodified modules from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) in `vendor/TauCeti/`. See [PROVENANCE.md](PROVENANCE.md) and [VENDORED.md](VENDORED.md).

Released under the [Apache License 2.0](LICENSE).
