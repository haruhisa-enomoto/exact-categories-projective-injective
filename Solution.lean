module

public import ResolvingPIC

/-!
# Solutions to the challenge statements

Each theorem of `Challenge.lean` is proved here from the `ResolvingPIC` library without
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
theorem ResolvingPIC.Challenge.mainExactSplit :
    ResolvingPIC.Statement.MainExactSplit.{u, v} :=
  ResolvingPIC.mainExactSplit

/-- **Theorem A & Corollary B (all algebraically closed fields, arbitrary characteristic).** -/
theorem ResolvingPIC.Challenge.mainExactAlgClosed :
    ResolvingPIC.Statement.MainExactAlgClosed.{u, v} :=
  ResolvingPIC.mainExactAlgClosed

/-- **Remark 5.19 (one-sided splitting)**: over any field `k`, assuming only that `End_C(P)` is
split (without splitness on injectives), `E` admits an injective cogenerator `I` and `K₀(C, E)`
is free abelian of finite rank. -/
theorem ResolvingPIC.Challenge.mainExactOneSidedSplit :
    ResolvingPIC.Statement.MainExactOneSidedSplit.{u, v} :=
  ResolvingPIC.mainExactOneSidedSplit

/-- **Resolving PIC (all fields, split version).**
Over any field `k`, for a split finite-dimensional `k`-algebra `Λ` and a contravariantly finite
resolving subcategory `𝒳 ⊆ mod Λ` whose indecomposable `Ext`-injectives have split endomorphism
rings, `𝒳` admits an injective cogenerator, `# ind ℐ(𝒳) = |Λ|`, and `K₀(𝒳) ≅ ℤ^{|Λ|}`. -/
theorem ResolvingPIC.Challenge.resolvingPICSplit :
    ResolvingPIC.Statement.ResolvingPICSplit.{u} :=
  ResolvingPIC.resolvingPICSplit

/-- **Resolving PIC (all algebraically closed fields, arbitrary characteristic).** -/
theorem ResolvingPIC.Challenge.resolvingPICAlgClosed :
    ResolvingPIC.Statement.ResolvingPICAlgClosed.{u} :=
  ResolvingPIC.resolvingPICAlgClosed

/-- **Theorem C (Auslander–Smalø equality, all fields, split version).** -/
theorem ResolvingPIC.Challenge.auslanderSmaloSplit :
    ResolvingPIC.Statement.AuslanderSmaloSplit.{u} :=
  ResolvingPIC.auslanderSmaloSplit

/-- **Theorem C (Auslander–Smalø equality, all algebraically closed fields, arbitrary char).** -/
theorem ResolvingPIC.Challenge.auslanderSmaloAlgClosed :
    ResolvingPIC.Statement.AuslanderSmaloAlgClosed.{u} :=
  ResolvingPIC.auslanderSmaloAlgClosed

/-- **Theorem 2.4 (Equivalent characterizations of dualizing `k`-varieties over every field).** -/
theorem ResolvingPIC.Challenge.dualizingCharacterizations :
    ResolvingPIC.Statement.DualizingCharacterizations.{u, v} :=
  ResolvingPIC.dualizingCharacterizations

/-- **Theorem 5.1 (All-characteristic Bimodule Trace Theorem over every field).** -/
theorem ResolvingPIC.Challenge.bimoduleTraceTheorem :
    ResolvingPIC.Statement.BimoduleTraceTheorem.{u} :=
  ResolvingPIC.bimoduleTraceTheorem
