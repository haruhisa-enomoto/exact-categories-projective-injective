# Paper-to-Lean correspondence

Source manuscript: *Grothendieck groups and projective–injective counting for exact categories with a projective generator* (`paper/resolving-pic/main.tex`, commit `9e061a583`), strengthened to every field under splitness (hence every algebraically closed field in arbitrary characteristic).

Every numbered mathematical statement in Sections 2–5 of the frozen draft is covered in full (including the one-sided split exact-category statement of Remark 5.19).

## Numbered statements

| Number | Kind | Label | Status | Lean declarations |
| --- | --- | --- | --- | --- |
| A | Theorem | `mthm:main` | proved (strengthened) | `ExactCategoriesProjectiveInjective.mainExactSplit`, `ExactCategoriesProjectiveInjective.mainExactAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| B | Corollary | `mcor:count` | proved (strengthened) | Bundled in `ExactCategoriesProjectiveInjective.mainExactSplit`, `ExactCategoriesProjectiveInjective.mainExactAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| C | Theorem | `mthm:as` | proved (strengthened) | `ExactCategoriesProjectiveInjective.auslanderSmaloSplit`, `ExactCategoriesProjectiveInjective.auslanderSmaloAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| 2.1 | Setup | `setup:standing` | defined | Hypotheses of `Statement.MainExactSplit`, `Statement.MainExactOneSidedSplit`, and `Statement.DualizingCharacterizations` (`ExactCategoriesProjectiveInjective/Statement.lean`) |
| 2.2 | Proposition | `prop:morita` | proved | `ExactCategoriesProjectiveInjective.Exact.moritaFunctor`, `moritaFunctor_map_bijective`, `moritaFunctor_exact`, `moritaFunctor_ext_equiv`, `moritaFunctor_ext1_equiv`, `moritaImage_isResolving_and_reflects`, `moritaEquiv`, `hasExactLinearEquiv_moritaImage`, `indecProj_equiv_simpleClasses`, `morita_proj_simple_card_eq` (`ExactCategoriesProjectiveInjective/Exact/MoritaEmbedding.lean`) |
| 2.3 | Remark | `rem:cartan-K0` | expository | — |
| 2.4 | Theorem | `thm:char` | proved | `ExactCategoriesProjectiveInjective.dualizingCharacterizations`, `ExactCategoriesProjectiveInjective.Exact.dualizingCharacterizations_moreover`, `exists_filtration_of_minimal_simple_family` (`ExactCategoriesProjectiveInjective/Exact/Dualizing.lean`) |
| 2.5 | Lemma | `lem:dualizing-cf` | proved | `ExactCategoriesProjectiveInjective.Exact.isFinitelyPresentedCo_dualContra_hom`, `isContravariantlyFinite_of_isDualizingVariety` (`ExactCategoriesProjectiveInjective/Exact/Dualizing.lean`) |
| 2.6 | Lemma | `lem:syzygy-descent` | proved | `ExactCategoriesProjectiveInjective.Exact.syzygy_descent` (`ExactCategoriesProjectiveInjective/Exact/Dualizing.lean`) |
| 2.7 | Proposition | `prop:wk-inj-cf` | proved | `ExactCategoriesProjectiveInjective.Exact.isContravariantlyFinite_of_hasWeakKernels_enoughInjectives` (`ExactCategoriesProjectiveInjective/Exact/Dualizing.lean`) |
| 3.1 | Proposition | `prop:app` | proved | `ExactCategoriesProjectiveInjective.Approximations.AppCat`, `appExactStructure`, `appCat_isIdempotentComplete`, `appKer_exact`, `appSrc_exact`, `appTgt_exact`, `appTgt_exists_obj`, `appTgt_full`, `appTgt_mapExt1_bijective` (`ExactCategoriesProjectiveInjective/Approximations/AppCategory.lean`) |
| 3.2 | Theorem | `thm:lift` | proved | `ExactCategoriesProjectiveInjective.Approximations.exists_exact_lift_prescribed`, `exists_exact_lift` (`ExactCategoriesProjectiveInjective/Approximations/RadicalLift.lean`) |
| 3.3 | Lemma | `lem:radical` | proved | `ExactCategoriesProjectiveInjective.Approximations.isConflationExact_of_radical_sequences` (`ExactCategoriesProjectiveInjective/Approximations/RadicalCriteria.lean`) |
| 3.4 | Lemma | `lem:extend-proj` | proved | `ExactCategoriesProjectiveInjective.Approximations.extend_from_add_D_proj_additive`, `extend_from_add_D_proj`, `exists_unique_natTrans_of_restrict_addDProj`, `exists_natIso_of_restrict_addDProj` (`ExactCategoriesProjectiveInjective/Approximations/RadicalCriteria.lean`) |
| 3.5 | Lemma | `lem:adjoin-proj` | proved | `ExactCategoriesProjectiveInjective.Approximations.adjoin_proj` (`ExactCategoriesProjectiveInjective/Approximations/RadicalLift.lean`) |
| 3.6 | Theorem | `thm:functor` | proved | `ExactCategoriesProjectiveInjective.Approximations.exists_exact_approximation_minimal`, `exists_exact_approximation`, `ExactApproxData`, `ExactApproxData.isRightApproximation_alpha` (`ExactCategoriesProjectiveInjective/Approximations/ExactApproximation.lean`) |
| 3.7 | Remark | — | expository | — |
| 3.8 | Remark | — | expository | — |
| 3.9 | Proposition | `prop:inj` | proved | `ExactApproxData.XX_mem_isSubcatInjective_of_rightOrth`, `alpha_splits_of_mem`, `YY_mem_isSubcatInjective_of_mem`, `injCogen_isSubcatInjective`, `exists_inflation_injCogen`, `isSubcatInjective_eq_inAdd_injCogen` (`ExactCategoriesProjectiveInjective/Approximations/ExactApproximation.lean`) |
| 3.10 | Proposition | `prop:projection` | proved | `ExactApproxData.exactK0_free_and_rank_formula` (`ExactCategoriesProjectiveInjective/Approximations/ExactApproximation.lean`) |
| 3.11 | Example | `ex:extremes` | expository | — |
| 3.12 | Example | `ex:intermediate` | expository | — |
| 4.1 | Definition | `def:RB` | defined | `ExactCategoriesProjectiveInjective.Reduction.BimodOfFunctor`, `YonRMod`, `YonLMod`, `ContractionData.ε` (`ExactCategoriesProjectiveInjective/Reduction/BimoduleReduction.lean`) |
| 4.2 | Proposition | `prop:kernel` | proved | `ExactCategoriesProjectiveInjective.Reduction.prop_kernel_biprojective_and_traces`, `leftTensorEnd`, `rightTensorEnd`, `yonRK0Equiv`, `yonLK0Equiv`, `homToFMod_YY_leftIso` (`ExactCategoriesProjectiveInjective/Reduction/BimoduleReduction.lean`) |
| 4.3 | Lemma | `lem:inj-functors` | proved (different route) | `ExactCategoriesProjectiveInjective.Reduction.injFunctor_iso_biproduct_dualHom`, `injFunctor_natRetraction` (`ExactCategoriesProjectiveInjective/Reduction/InjFunctors.lean`), `bimodOfInjFunctor_retract_freeBimod` (`BimoduleReduction.lean`) |
| 4.4 | Proposition | `prop:contractions` | proved | `ExactCategoriesProjectiveInjective.Reduction.prop_contractions`, `ContractionData`, `isStablyIso_of_splitEpi_retract_freeBimod` (`ExactCategoriesProjectiveInjective/Reduction/BimoduleReduction.lean`) |
| 5.1 | Theorem | `thm:trace` | proved (all char) | `ExactCategoriesProjectiveInjective.bimoduleTraceTheorem`, `ExactCategoriesProjectiveInjective.Bimodule.trace_leftMatrix_eq_rightMatrix` (`ExactCategoriesProjectiveInjective/Bimodule/TraceTheorem.lean`) |
| 5.2 | Example | `ex:trace-trivial` | expository | — |
| 5.3 | Remark | `rem:cartan` | expository | — |
| 5.4 | Definition | `def:char-space` | defined | `ExactCategoriesProjectiveInjective.Bimodule.CyclicForms`, `charFunctional`, `Ch`, `chSubCyclic` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`) |
| 5.5 | Lemma | `lem:char-props` | proved | `pullback_mem_chSubCyclic`, `chGammaBasis`, `moduleChar_eq_sum_simpleChar`, `simpleChar_apply_p`, `rotate_mem_chSubCyclic`, `opEquiv_mem_chSubCyclic`, `opEquiv_symm_mem_chSubCyclic`, `op_chSubCyclic_equiv` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`) |
| 5.6 | Remark | — | expository | — |
| 5.7 | Definition | `def:operators` | defined | `transferOp`, `rotOp` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`); powered variants `rotPowOp`, `cyclicRot` (`ExactCategoriesProjectiveInjective/Bimodule/TensorPower.lean`) |
| 5.8 | Lemma | `lem:operators` | proved | `transferOp_charFunctional`, `transferOp_natural`, `transferOp_unitSwap_moduleChar`, `toMatrix_transferOp_unitSwap`, `transferOp_id_BB`, `rotOp_natural`, `rotOp_unitSwap`, `rotOp_id_BB` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`) |
| 5.9 | Lemma | `lem:cyclicity` | proved | `deltaCh_cyclicity` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`), powered variant `lambdaCh_cyclicity` (`ExactCategoriesProjectiveInjective/Bimodule/PoweredClosing.lean`) |
| 5.10 | Lemma | `lem:free-bimod` | proved | `CyclicForms.freeEquiv`, `chSubCyclic_free_eq_top`, `deltaCh_free` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`) |
| 5.11 | Lemma | `lem:closing` | proved (all char) | `deltaCh_factorsThroughProj` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`), `poweredTrace_transferOp_eq_rotPowOp_of_factorsThroughProj` (`ExactCategoriesProjectiveInjective/Bimodule/PoweredClosing.lean`) |
| 5.12 | Lemma | `lem:eps-equal` | proved | `exists_common_stable_inverse` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`) |
| 5.13 | Proposition | `prop:char-formula` | proved (all char) | `trace_leftMatrix_eq_char_formula` (`ExactCategoriesProjectiveInjective/Bimodule/CharacterSpace.lean`), powered variant `powered_char_formula` (`ExactCategoriesProjectiveInjective/Bimodule/PoweredClosing.lean`) |
| 5.14 | Theorem | `thm:res` | proved (strengthened) | `ExactCategoriesProjectiveInjective.Reduction.resolvingCountingSplit_main`, `ExactCategoriesProjectiveInjective.resolvingCountingSplit`, `ExactCategoriesProjectiveInjective.resolvingCountingAlgClosed` |
| 5.15 | Theorem | `thm:main` | proved (strengthened) | `ExactCategoriesProjectiveInjective.mainExactSplit`, `ExactCategoriesProjectiveInjective.mainExactAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| 5.16 | Corollary | `cor:count` | proved (strengthened) | Bundled in `ExactCategoriesProjectiveInjective.mainExactSplit`, `ExactCategoriesProjectiveInjective.mainExactAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| 5.17 | Theorem | `thm:as` | proved (strengthened) | `ExactCategoriesProjectiveInjective.auslanderSmaloSplit`, `ExactCategoriesProjectiveInjective.auslanderSmaloAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| 5.18 | Corollary | `cor:res-count` | proved (strengthened) | Bundled in `ExactCategoriesProjectiveInjective.resolvingCountingSplit`, `ExactCategoriesProjectiveInjective.resolvingCountingAlgClosed` (`ExactCategoriesProjectiveInjective/Exact/MainResults.lean`) |
| 5.19 | Remark | `rem:split` | proved (strengthened) | `ExactCategoriesProjectiveInjective.mainExactOneSidedSplit` (one-sided splitting: `End(P)` split alone), plus `mainExactSplit`, `resolvingCountingSplit`, `auslanderSmaloSplit`, and `bimoduleTraceTheorem` in arbitrary characteristic |
| 5.20 | Remark | — | expository | — |
| 5.21 | Remark | — | expository | — |

## Cited literature inputs proved from scratch (with Mathlib & Tau Ceti)

| Cited input | Role | Lean declarations |
| --- | --- | --- |
| Enomoto 2017 Props. 2.1, 2.8 | Morita embedding `ℙ : ℰ ≃ 𝒳 ⊆ mod End(P)` | `ExactCategoriesProjectiveInjective/Exact/MoritaEmbedding.lean` |
| Auslander–Smalø 1980 Prop. 4.2 | `add T` is functorially finite | `isContravariantlyFinite_inAdd`, `isCovariantlyFinite_inAdd` (`Dualizing.lean`) |
| Sikko–Smalø 1993 Cor. 2.8(c) | Extension closure of functorially finite subcategories | `isCovariantlyFinite_extStep`, `isContravariantlyFinite_extStep`, `isFunctoriallyFinite_hasModFiltration` (`Dualizing.lean`) |
| Auslander–Smalø 1981 Thm. 2.3 / Iyama 2007 Prop. 1.2 | Functorially finite module subcategories are dualizing `k`-varieties | `isDualizingVariety_of_functoriallyFinite` (`Dualizing.lean`) |
| Auslander–Smalø 1981 Prop. 2.1(a) | Weak kernels/cokernels from approximations of kernels/cokernels | Proved inside `isDualizingVariety_of_functoriallyFinite` and `dualizingCharacterizations` (`Dualizing.lean`) |
| Mohamed 2009 Cor. 1.3(a) / Auslander–Smalø 1981 | Functorially finite extension- and summand-closed subcategories have enough `Ext`-projectives and `Ext`-injectives | `enoughProjectives_of_covariantlyFinite`, `enoughInjectives_of_contravariantlyFinite` (`Dualizing.lean`) |
| Auslander–Reiten 1991 Prop. 1.1, Lemmas 1.3(a), 3.5 | Minimal approximations, Wakamatsu's lemma, dimension shifting | Vendored Tau Ceti (`FGModuleCat.Approximation.Special`, `Ext.Efface`) + `Dualizing.lean` |
| Auslander–Reiten 1991 Props. 3.6, 3.7(b) & Krause–Solberg 2003 Cor. 2.6(1) | Horseshoe lemma for special approximations, simple approximations suffice for Loewy filtration, contravariantly finite resolving ⇒ functorially finite | `special_approx_horseshoe`, `exists_filtration_of_simple_approx`, `isFunctoriallyFinite_of_resolving_contravariantlyFinite` (`Dualizing.lean`) |
| Positive-characteristic powered character engine | Truncated Witt-vector ring `W_{r+1}(K)` of characteristic `p^{r+1}`, cyclic repetition of tensor powers, powered closing lemma, Frobenius comparison | `WittLift.lean`, `TensorPower.lean`, `PoweredClosing.lean`, `BaseChange.lean`, `TraceTheorem.lean` (`ExactCategoriesProjectiveInjective/Bimodule/`) |

## Conventions and proof-route notes

- **Right modules**: `mod Λ` is represented as `RightMod Λ := FGModuleCat.{u} Λᵐᵒᵖ` (finitely generated left `Λᵐᵒᵖ`-modules), and `mod Λᵒᵖ` as `LeftMod Λ := FGModuleCat.{u} Λ`.
- **Dual half of Theorem C (`auslanderSmaloSplit`)**: When `ind ℐ(𝒞)` is finite, instead of transporting `𝒞` via vector-space duality to `mod Λᵒᵖ`, the Lean proof builds an injective cogenerator `I` of `(𝒞.FullSubcategory, E)` from `enoughInjectives_of_contravariantlyFinite` and applies `mainExactSplit` directly to `(𝒞.FullSubcategoryᵒᵖ, exactStructureOp E, op I)`.
- **All-characteristic Theorem 5.1**: In characteristic `0`, `TraceTheorem.lean` uses the direct cyclic character-space trace formula (`CharacterSpace.lean`, `StableTrace.lean`). In characteristic `p > 0`, it reduces `tr(leftMatrix B) = tr(rightMatrix B)` in `ℤ` to equality modulo `p^{r+1}` for every `r ≥ 0`, realized via a truncated Witt-vector ring `W_{r+1}(K)` of characteristic `p^{r+1}` over an algebraically closed residue field `K` and the powered cyclic-repetition closing lemma (`WittLift.lean`, `TensorPower.lean`, `PoweredClosing.lean`, `BaseChange.lean`).
