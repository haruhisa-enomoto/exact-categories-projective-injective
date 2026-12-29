# Paper-to-Lean correspondence

Source manuscript: *Grothendieck groups and projective–injective counting for exact categories with a projective generator* (`paper/resolving-pic/main.tex`, commit `9e061a583`), strengthened to every field under splitness (hence every algebraically closed field in arbitrary characteristic).

## Numbered statements

| Number | Kind | Label | Status | Lean declarations |
| --- | --- | --- | --- | --- |
| A | Theorem | `mthm:main` | proved (strengthened) | `ResolvingPIC.mainExactSplit`, `ResolvingPIC.mainExactAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| B | Corollary | `mcor:count` | proved (strengthened) | Bundled in `ResolvingPIC.mainExactSplit`, `ResolvingPIC.mainExactAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| C | Theorem | `mthm:as` | proved (strengthened) | `ResolvingPIC.auslanderSmaloSplit`, `ResolvingPIC.auslanderSmaloAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| 2.1 | Setup | `setup:standing` | defined | Hypotheses of `Statement.MainExactSplit` and `Statement.DualizingCharacterizations` (`ResolvingPIC/Statement.lean`) |
| 2.2 | Proposition | `prop:morita` | proved | `ResolvingPIC.Exact.moritaFunctor`, `moritaImage_isResolving_and_reflects`, `moritaEquiv`, `hasExactLinearEquiv_moritaImage` (`ResolvingPIC/Exact/MoritaEmbedding.lean`) |
| 2.3 | Remark | `rem:cartan-K0` | expository | — |
| 2.4 | Theorem | `thm:char` | proved | `ResolvingPIC.dualizingCharacterizations` (`ResolvingPIC/Exact/Dualizing.lean`) |
| 2.5 | Lemma | `lem:dualizing-cf` | proved | `ResolvingPIC.Exact.isContravariantlyFinite_of_isDualizingVariety` (`ResolvingPIC/Exact/Dualizing.lean`) |
| 2.6 | Lemma | `lem:syzygy-descent` | proved | `ResolvingPIC.Exact.syzygy_descent` (`ResolvingPIC/Exact/Dualizing.lean`) |
| 2.7 | Proposition | `prop:wk-inj-cf` | proved | `ResolvingPIC.Exact.isContravariantlyFinite_of_hasWeakKernels_enoughInjectives` (`ResolvingPIC/Exact/Dualizing.lean`) |
| 3.1 | Proposition | `prop:app` | proved | `ResolvingPIC.Approximations.appCategory_projective_iff`, `appCategory_enough_projectives`, `appCategory_projCover` (`ResolvingPIC/Approximations/AppCategory.lean`) |
| 3.2 | Theorem | `thm:lift` | proved | `ResolvingPIC.Approximations.exists_lifting_hom_of_exact_app` (`ResolvingPIC/Approximations/RadicalLift.lean`) |
| 3.3 | Lemma | `lem:radical` | proved | `ResolvingPIC.Approximations.isRadical_appHom_iff` (`ResolvingPIC/Approximations/RadicalCriteria.lean`) |
| 3.4 | Lemma | `lem:extend-proj` | proved | `ResolvingPIC.Approximations.exists_extend_proj_app` (`ResolvingPIC/Approximations/RadicalLift.lean`) |
| 3.5 | Lemma | `lem:adjoin-proj` | proved | `ResolvingPIC.Approximations.exists_adjoin_proj_app` (`ResolvingPIC/Approximations/RadicalLift.lean`) |
| 3.6 | Theorem | `thm:functor` | proved | `ResolvingPIC.Approximations.exists_exact_approximation`, `ExactApproxData` (`ResolvingPIC/Approximations/ExactApproximation.lean`) |
| 3.9 | Proposition | `prop:inj` | proved | `ExactApproxData.isSubcatInjective_eq_inAdd_injCogen`, `ExactApproxData.exists_inflation_injCogen` (`ResolvingPIC/Approximations/ExactApproximation.lean`) |
| 3.10 | Proposition | `prop:projection` | proved | `ExactApproxData.exactK0_free_and_rank_formula` (`ResolvingPIC/Approximations/ExactApproximation.lean`) |
| 3.11 | Example | `ex:extremes` | expository | — |
| 3.12 | Example | `ex:intermediate` | expository | — |
| 4.1 | Definition | `def:RB` | proved | `ResolvingPIC.Reduction.BimodOfFunctor`, `YonRMod`, `YonLMod` (`ResolvingPIC/Reduction/BimoduleReduction.lean`) |
| 4.2 | Proposition | `prop:kernel` | proved | `ResolvingPIC.Reduction.yonRK0Equiv`, `yonLK0Equiv`, `homToFMod_YY_leftIso`, `resolvingPICSplit_main` (`ResolvingPIC/Reduction/BimoduleReduction.lean`) |
| 4.3 | Lemma | `lem:inj-functors` | proved | `ResolvingPIC.Reduction.exists_natEquiv_hom_YY`, `injFunctor_natRetraction`, `bimodOfInjFunctor_retract_freeBimod` (`ResolvingPIC/Reduction/InjFunctors.lean`) |
| 4.4 | Proposition | `prop:contractions` | proved | `ResolvingPIC.Reduction.isStablyIso_of_splitEpi_retract_freeBimod`, `resolvingPICSplit_main` (`ResolvingPIC/Reduction/BimoduleReduction.lean`) |
| 5.1 | Theorem | `thm:trace` | proved (all char) | `ResolvingPIC.bimoduleTraceTheorem`, `ResolvingPIC.Bimodule.trace_leftMatrix_eq_rightMatrix` (`ResolvingPIC/Bimodule/TraceTheorem.lean`) |
| 5.2 | Example | `ex:trace-trivial` | expository | — |
| 5.3 | Remark | `rem:cartan` | expository | — |
| 5.4 | Definition | `def:char-space` | proved | `ResolvingPIC.Bimodule.CyclicForms`, `chSubCyclic` (`ResolvingPIC/Bimodule/CharacterSpace.lean`) |
| 5.5 | Lemma | `lem:char-props` | proved | `chSubCyclic_finrank_gamma`, `op_chSubCyclic_equiv` (`ResolvingPIC/Bimodule/CharacterSpace.lean`) |
| 5.7 | Definition | `def:operators` | proved | `transferOp`, `rotOp`, `rotPowOp`, `cyclicRot` (`ResolvingPIC/Bimodule/CharacterSpace.lean`) |
| 5.8 | Lemma | `lem:operators` | proved | `transferOp_mem_chSubCyclic`, `rotOp_mem_chSubCyclic`, `rotPowOp_mem_chSubCyclic` (`ResolvingPIC/Bimodule/CharacterSpace.lean`) |
| 5.9 | Lemma | `lem:cyclicity` | proved | `deltaCh_cyclicity`, `lambdaCh_cyclicity` (`ResolvingPIC/Bimodule/CharacterSpace.lean`) |
| 5.10 | Lemma | `lem:free-bimod` | proved | `Statement.FreeBimod`, `Statement.FactorsThroughProjectiveBimodule` (`ResolvingPIC/Statement.lean`, `ResolvingPIC/Bimodule/BalancedTensor.lean`) |
| 5.11 | Lemma | `lem:closing` | proved (all char) | `deltaCh_factorsThroughProj` (`CharacterSpace.lean`), `poweredTrace_transferOp_eq_rotPowOp_of_factorsThroughProj` (`PoweredClosing.lean`) |
| 5.12 | Lemma | `lem:eps-equal` | proved | `exists_common_stable_inverse` (`ResolvingPIC/Bimodule/StableTrace.lean`) |
| 5.13 | Proposition | `prop:char-formula` | proved (all char) | `trace_leftMatrix_eq_char_formula` (`StableTrace.lean`), `powered_char_formula` (`TraceTheorem.lean`) |
| 5.14 | Theorem | `thm:res` | proved (strengthened) | `ResolvingPIC.Reduction.resolvingPICSplit_main`, `ResolvingPIC.resolvingPICSplit`, `ResolvingPIC.resolvingPICAlgClosed` |
| 5.15 | Theorem | `thm:main` | proved (strengthened) | `ResolvingPIC.mainExactSplit`, `ResolvingPIC.mainExactAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| 5.16 | Corollary | `cor:count` | proved (strengthened) | Bundled in `ResolvingPIC.mainExactSplit`, `ResolvingPIC.mainExactAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| 5.17 | Theorem | `thm:as` | proved (strengthened) | `ResolvingPIC.auslanderSmaloSplit`, `ResolvingPIC.auslanderSmaloAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| 5.18 | Corollary | `cor:res-count` | proved (strengthened) | Bundled in `ResolvingPIC.resolvingPICSplit`, `ResolvingPIC.resolvingPICAlgClosed` (`ResolvingPIC/Exact/MainResults.lean`) |
| 5.19 | Remark | `rem:split` | incorporated | Strengthened directly into `mainExactSplit`, `resolvingPICSplit`, `auslanderSmaloSplit`, and `bimoduleTraceTheorem` |

## Cited literature inputs proved from scratch (with Mathlib & Tau Ceti)

| Cited input | Role | Lean declarations |
| --- | --- | --- |
| Enomoto 2017 Props. 2.1, 2.8 | Morita embedding `ℙ : ℰ ≃ 𝒳 ⊆ mod End(P)` | `ResolvingPIC/Exact/MoritaEmbedding.lean` |
| Auslander–Smalø 1980 Prop. 4.2 | `add T` is functorially finite | `isContravariantlyFinite_inAdd`, `isCovariantlyFinite_inAdd` (`Dualizing.lean`) |
| Sikko–Smalø 1993 Cor. 2.8(c) | Extension closure of functorially finite subcategories | `isCovariantlyFinite_extStep`, `isContravariantlyFinite_extStep`, `isFunctoriallyFinite_hasModFiltration` (`Dualizing.lean`) |
| Auslander–Smalø 1981 Thm. 2.3 / Iyama 2007 Prop. 1.2 | Functorially finite module subcategories are dualizing `k`-varieties | `isDualizingVariety_of_functoriallyFinite` (`Dualizing.lean`) |
| Auslander–Smalø 1981 Prop. 2.1(a) | Weak kernels/cokernels from approximations of kernels/cokernels | Proved inside `isDualizingVariety_of_functoriallyFinite` and `dualizingCharacterizations` (`Dualizing.lean`) |
| Mohamed 2009 Cor. 1.3(a) / Auslander–Smalø 1981 | Functorially finite extension- and summand-closed subcategories have enough `Ext`-projectives and `Ext`-injectives | `enoughProjectives_of_covariantlyFinite`, `enoughInjectives_of_contravariantlyFinite` (`Dualizing.lean`) |
| Auslander–Reiten 1991 Prop. 1.1, Lemmas 1.3(a), 3.5 | Minimal approximations, Wakamatsu's lemma, dimension shifting | Vendored Tau Ceti (`FGModuleCat.Approximation.Special`, `Ext.Efface`) + `Dualizing.lean` |
| Auslander–Reiten 1991 Props. 3.6, 3.7(b) & Krause–Solberg 2003 Cor. 2.6(1) | Horseshoe lemma for special approximations, simple approximations suffice for Loewy filtration, contravariantly finite resolving ⇒ functorially finite | `special_approx_horseshoe`, `exists_filtration_of_simple_approx`, `isFunctoriallyFinite_of_resolving_contravariantlyFinite` (`Dualizing.lean`) |
| Positive-characteristic powered character engine | Truncated Witt lift (`ZMod (p^e)`), cyclic repetition of tensor powers, powered closing lemma, Frobenius comparison | `WittLift.lean`, `TensorPower.lean`, `PoweredClosing.lean`, `BaseChange.lean`, `TraceTheorem.lean` (`ResolvingPIC/Bimodule/`) |

## Conventions and proof-route notes

- **Right modules**: `mod Λ` is represented as `RightMod Λ := FGModuleCat.{u} Λᵐᵒᵖ` (finitely generated left `Λᵐᵒᵖ`-modules), and `mod Λᵒᵖ` as `LeftMod Λ := FGModuleCat.{u} Λ`.
- **Dual half of Theorem C (`auslanderSmaloSplit`)**: When `ind ℐ(𝒞)` is finite, instead of transporting `𝒞` via vector-space duality to `mod Λᵒᵖ`, the Lean proof builds an injective cogenerator `I` of `(𝒞.FullSubcategory, E)` from `enoughInjectives_of_contravariantlyFinite` and applies `mainExactSplit` directly to `(𝒞.FullSubcategoryᵒᵖ, exactStructureOp E, op I)`.
- **All-characteristic Theorem 5.1**: In characteristic `0`, `TraceTheorem.lean` uses the direct cyclic character-space trace formula (`StableTrace.lean`). In characteristic `p > 0`, it reduces `tr(leftMatrix B) = tr(rightMatrix B)` in `ℤ` to equality modulo `p^e` for every `e ≥ 1`, realized via the truncated Witt-vector lift over `ZMod (p^e)` and the powered cyclic-repetition closing lemma (`PoweredClosing.lean`, `BaseChange.lean`).
