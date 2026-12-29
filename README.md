# Grothendieck groups and projective–injective counting for exact categories with a projective generator

[Independent statements](Challenge.lean) · [Main proofs](ResolvingPIC/MainTheorems.lean) · [Paper correspondence](docs/PAPER-CORRESPONDENCE.md) · [Manuscript notes](docs/MANUSCRIPT.md) · [Verification](docs/VERIFICATION.md)

This Lean 4 project formalizes Haruhisa Enomoto's *Grothendieck groups and projective–injective counting for exact categories with a projective generator* in its **strong all-characteristic split form**: over **every field `k`** under the split endomorphism-ring assumption, and hence unconditionally over **every algebraically closed field of arbitrary characteristic**. The project is intended for researchers in representation theory of finite-dimensional algebras, exact categories, and homological algebra.

The frozen draft manuscript states its main results over algebraically closed fields of characteristic zero (with Remark 5.19 noting the split formulation). By author direction, this formalization follows Sections 2–4 of the draft (which hold over every field) and strengthens Section 5 to arbitrary characteristic via the powered cyclic-repetition character formula and truncated Witt lifts.

## The eight compared theorems

All eight statements live in [Challenge.lean](Challenge.lean) (importing only Mathlib) and are proved in [Solution.lean](Solution.lean) from the `ResolvingPIC` library without importing `Challenge`.

1. **Theorem A & Corollary B (all fields, split)** · `ResolvingPIC.Challenge.mainExactSplit`
   Over any field `k`, let `(C, E)` be an essentially small, idempotent-complete, Hom-finite `k`-linear exact category with a projective generator `P` whose underlying additive category is a dualizing `k`-variety. If every indecomposable projective and every indecomposable injective of `E` has split endomorphism ring, then `E` admits an injective cogenerator `I`, the sets of isomorphism classes of indecomposable projectives and injectives are finite of equal cardinality `n`, and `K₀(C, E) ≅ ℤⁿ`.
2. **Theorem A & Corollary B (all algebraically closed fields)** · `ResolvingPIC.Challenge.mainExactAlgClosed`
   Unconditional corollary of `mainExactSplit` over every algebraically closed field `k` in arbitrary characteristic.
3. **Resolving PIC (all fields, split)** · `ResolvingPIC.Challenge.resolvingPICSplit`
   Over any field `k`, let `Λ` be a split finite-dimensional `k`-algebra and `𝒳 ⊆ mod Λ` a contravariantly finite resolving subcategory whose indecomposable `Ext`-injectives have split endomorphism rings. Then `𝒳` admits an injective cogenerator `I`, `# ind 𝒫(𝒳) = # ind ℐ(𝒳) = n`, and `K₀(𝒳) ≅ ℤⁿ`.
4. **Resolving PIC (all algebraically closed fields)** · `ResolvingPIC.Challenge.resolvingPICAlgClosed`
   Unconditional corollary over every algebraically closed field `k` in arbitrary characteristic.
5. **Theorem C — Auslander–Smalø equality (all fields, split)** · `ResolvingPIC.Challenge.auslanderSmaloSplit`
   Over any field `k`, let `Λ` be a finite-dimensional `k`-algebra and `𝒞 ⊆ mod Λ` a functorially finite extension- and summand-closed subcategory. If either `ind 𝒫(𝒞)` or `ind ℐ(𝒞)` is finite and every indecomposable `Ext`-projective and `Ext`-injective of `𝒞` has split endomorphism ring, then both sets are finite of equal cardinality `n` and `K₀(𝒞) ≅ ℤⁿ`.
6. **Theorem C — Auslander–Smalø equality (all algebraically closed fields)** · `ResolvingPIC.Challenge.auslanderSmaloAlgClosed`
   Unconditional corollary over every algebraically closed field `k` in arbitrary characteristic.
7. **Theorem 2.4 — Dualizing `k`-variety characterizations (every field)** · `ResolvingPIC.Challenge.dualizingCharacterizations`
   Over every field `k`, for an essentially small, idempotent-complete, Hom-finite `k`-linear exact category `(C, E)` with a projective generator `P`, establishes the equivalence of the six characterizations of `C` being a dualizing `k`-variety (functorially finite module-category realization, weak kernels + enough injectives, finite admissible filtration by `add T`, contravariant/functorial finiteness of the Morita image `ℙ(C)`, and right `ℙ(C)`-approximations of simple `End(P)`-modules).
8. **Theorem 5.1 — All-characteristic Bimodule Trace Theorem** · `ResolvingPIC.Challenge.bimoduleTraceTheorem`
   Over any field `k` of arbitrary characteristic and any split finite-dimensional `k`-algebra `Γ`, if `B` is a finite-dimensional biprojective `Γ`-bimodule with a counit `ε : B → Γ` whose left and right contractions `B ⊗_Γ B → B` are stably invertible modulo projective bimodules, then the induced endomorphisms `- ⊗_Γ B` on `K₀^sp(proj Γ)` and `B ⊗_Γ -` on `K₀^sp(proj Γᵒᵖ)` have equal integer traces.

## Proof architecture and reading guide

Start at [ResolvingPIC/MainTheorems.lean](ResolvingPIC/MainTheorems.lean). The library has 23 modules under `ResolvingPIC/` (42,033 physical lines across 26 project files, organized strictly by mathematical topic):

| Area | Modules | Mathematical content |
| --- | --- | --- |
| Independent statements | [Statement.lean](ResolvingPIC/Statement.lean) | Mathlib-only definitions and all 8 headline theorem types |
| Module foundations | [RadicalAndCover.lean](ResolvingPIC/Modules/RadicalAndCover.lean), [DualityAndK0.lean](ResolvingPIC/Modules/DualityAndK0.lean) | Radical, Loewy length, projective covers, `k`-duality `DΛ`, split `K₀^sp`, Krull–Schmidt counting |
| Functorial approximations (Section 3) | [AppCategory.lean](ResolvingPIC/Approximations/AppCategory.lean), [RadicalCriteria.lean](ResolvingPIC/Approximations/RadicalCriteria.lean), [RadicalLift.lean](ResolvingPIC/Approximations/RadicalLift.lean), [ExactApproximation.lean](ResolvingPIC/Approximations/ExactApproximation.lean) | Category `App(𝒳)`, lifting along exact approximations, radical criteria, exact functorial approximation `0 → YY → XX → id → 0`, injective cogenerator `I = YY(DΛ)`, `K₀(𝒳)` rank formula |
| Bimodule reduction (Section 4) | [InjFunctors.lean](ResolvingPIC/Reduction/InjFunctors.lean), [BimoduleReduction.lean](ResolvingPIC/Reduction/BimoduleReduction.lean) | Endomorphism bimodule `B_F = Hom_Λ(N, F N)` for `N = Λ ⊞ I`, Yoneda trace bridge, stably invertible contractions `ε_L, ε_R`, Theorem 5.14 (`resolvingPICSplit_main`) |
| All-char Bimodule Trace Theorem (Section 5) | [SplitAlgebra.lean](ResolvingPIC/Bimodule/SplitAlgebra.lean), [BalancedTensor.lean](ResolvingPIC/Bimodule/BalancedTensor.lean), [ProjectiveTrace.lean](ResolvingPIC/Bimodule/ProjectiveTrace.lean), [CharacterSpace.lean](ResolvingPIC/Bimodule/CharacterSpace.lean), [StableTrace.lean](ResolvingPIC/Bimodule/StableTrace.lean), [WittLift.lean](ResolvingPIC/Bimodule/WittLift.lean), [TensorPower.lean](ResolvingPIC/Bimodule/TensorPower.lean), [PoweredClosing.lean](ResolvingPIC/Bimodule/PoweredClosing.lean), [BaseChange.lean](ResolvingPIC/Bimodule/BaseChange.lean), [TraceTheorem.lean](ResolvingPIC/Bimodule/TraceTheorem.lean) | Characteristic-0 cyclic character space `Ch(Γ)` and closing lemma; positive-char truncated Witt lift (`ZMod (p^e)`), cyclic repetition of tensor powers, powered closing lemma, Frobenius comparison, and Theorem 5.1 in every characteristic |
| Exact categories & main theorems (Section 2 & synthesis) | [MoritaEmbedding.lean](ResolvingPIC/Exact/MoritaEmbedding.lean), [Dualizing.lean](ResolvingPIC/Exact/Dualizing.lean), [MainResults.lean](ResolvingPIC/Exact/MainResults.lean), [MainTheorems.lean](ResolvingPIC/MainTheorems.lean) | Opposite exact structure, Morita embedding `ℙ : C ≃ 𝒳 ⊆ mod End(P)`, Auslander–Smalø enough projectives/injectives, syzygy descent, Loewy filtration, Theorem 2.4, Theorems A/B/C and all corollaries |

## Build and check

Use Lean `v4.37.0-rc1` (with `elan toolchain install leanprover/lean4:v4.37.0-rc2` for the pinned `con-ron` binary):

```sh
lake exe cache get
lake build ResolvingPIC Challenge Solution
python3 scripts/check-lean-sources.py
python3 scripts/generate_challenge.py --check
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

[Challenge.lean](Challenge.lean) imports only Mathlib and contains only the eight comparison stubs. [Solution.lean](Solution.lean) proves all eight without importing `Challenge`. Only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` are used. See [docs/VERIFICATION.md](docs/VERIFICATION.md) and [verification/README.md](verification/README.md) for replay logs and digests.

## Provenance and license

Haruhisa Enomoto directed the AI coding agents (Antigravity) that wrote this formalization on 29–30 December 2026. No independent human review has been recorded, and no priority claim is made. The project includes 235 unmodified modules from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) in `vendor/TauCeti/`. See [PROVENANCE.md](PROVENANCE.md) and [VENDORED.md](VENDORED.md).

Released under the [Apache License 2.0](LICENSE).
