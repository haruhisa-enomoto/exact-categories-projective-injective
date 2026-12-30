module

public import ExactCategoriesProjectiveInjective

/-!
# Solutions to the challenge statements

Each theorem of `Challenge.lean` is proved here from the `ExactCategoriesProjectiveInjective` library without
importing `Challenge`.
-/

@[expose] public section

universe u v

/-- **Theorem A & Corollary B (all fields, split version).**
Over any field `k`, for an essentially small, idempotent-complete, Hom-finite `k`-linear exact
category `(C, E)` with projective generator `P` whose underlying additive category is a dualizing
`k`-variety, if every indecomposable projective and every indecomposable injective has split
endomorphism ring, then `E` admits an injective cogenerator, `# ind 𝒫(E) = rank K₀(E) = # ind ℐ(E)`,
and `K₀(E) ≅ ℤ^{|P|}`. -/
theorem ExactCategoriesProjectiveInjective.Challenge.mainExactSplit :
    ExactCategoriesProjectiveInjective.Statement.MainExactSplit.{u, v} :=
  ExactCategoriesProjectiveInjective.mainExactSplit

/-- **Theorem A & Corollary B (all algebraically closed fields, arbitrary characteristic).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.mainExactAlgClosed :
    ExactCategoriesProjectiveInjective.Statement.MainExactAlgClosed.{u, v} :=
  ExactCategoriesProjectiveInjective.mainExactAlgClosed

/-- **Remark 5.19 (one-sided splitting)**: over any field `k`, assuming only that `End_C(P)` is
split (without splitness on injectives), `E` admits an injective cogenerator `I` and `K₀(C, E)`
is free abelian of finite rank. -/
theorem ExactCategoriesProjectiveInjective.Challenge.mainExactOneSidedSplit :
    ExactCategoriesProjectiveInjective.Statement.MainExactOneSidedSplit.{u, v} :=
  ExactCategoriesProjectiveInjective.mainExactOneSidedSplit

/-- **Resolving subcategory counting (all fields, split version).**
Over any field `k`, for a split finite-dimensional `k`-algebra `Λ` and a contravariantly finite
resolving subcategory `𝒳 ⊆ mod Λ` whose indecomposable `Ext`-injectives have split endomorphism
rings, `𝒳` admits an injective cogenerator, `# ind ℐ(𝒳) = |Λ|`, and `K₀(𝒳) ≅ ℤ^{|Λ|}`. -/
theorem ExactCategoriesProjectiveInjective.Challenge.resolvingCountingSplit :
    ExactCategoriesProjectiveInjective.Statement.ExactCategoriesProjectiveInjectiveSplit.{u} :=
  ExactCategoriesProjectiveInjective.resolvingCountingSplit

/-- **Resolving subcategory counting (all algebraically closed fields, arbitrary characteristic).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.resolvingCountingAlgClosed :
    ExactCategoriesProjectiveInjective.Statement.ExactCategoriesProjectiveInjectiveAlgClosed.{u} :=
  ExactCategoriesProjectiveInjective.resolvingCountingAlgClosed

/-- **Theorem C (Auslander–Smalø equality, all fields, split version).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.auslanderSmaloSplit :
    ExactCategoriesProjectiveInjective.Statement.AuslanderSmaloSplit.{u} :=
  ExactCategoriesProjectiveInjective.auslanderSmaloSplit

/-- **Theorem C (Auslander–Smalø equality, all algebraically closed fields, arbitrary char).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.auslanderSmaloAlgClosed :
    ExactCategoriesProjectiveInjective.Statement.AuslanderSmaloAlgClosed.{u} :=
  ExactCategoriesProjectiveInjective.auslanderSmaloAlgClosed

/-- **Theorem 2.4 (Equivalent characterizations of dualizing `k`-varieties over every field).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.dualizingCharacterizations :
    ExactCategoriesProjectiveInjective.Statement.DualizingCharacterizations.{u, v} :=
  ExactCategoriesProjectiveInjective.dualizingCharacterizations

/-- **Theorem 5.1 (All-characteristic Bimodule Trace Theorem over every field).** -/
theorem ExactCategoriesProjectiveInjective.Challenge.bimoduleTraceTheorem :
    ExactCategoriesProjectiveInjective.Statement.BimoduleTraceTheorem.{u} :=
  ExactCategoriesProjectiveInjective.bimoduleTraceTheorem
