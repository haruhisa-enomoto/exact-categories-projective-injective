module

public import ExactCategoriesProjectiveInjective.Bimodule.TraceTheorem
public import ExactCategoriesProjectiveInjective.Exact.MainResults

/-!
# Main theorems: Grothendieck groups and projective–injective counting

This file collects the nine proved headline theorems of the all-characteristic split
formalization of *Grothendieck groups and projective–injective counting for exact categories
with a projective generator*:

* `ExactCategoriesProjectiveInjective.mainExactSplit` & `ExactCategoriesProjectiveInjective.mainExactAlgClosed`: Theorem A and Corollary B.
* `ExactCategoriesProjectiveInjective.mainExactOneSidedSplit`: Remark 5.19 (injective cogenerator and finite-rank free
  `K₀(ℰ)` assuming only that `End_ℰ(P)` is split, without splitness on injectives).
* `ExactCategoriesProjectiveInjective.resolvingCountingSplit` & `ExactCategoriesProjectiveInjective.resolvingCountingAlgClosed`: Theorem 5.14 and
  Corollary 5.18 for contravariantly finite resolving subcategories of `mod Λ`.
* `ExactCategoriesProjectiveInjective.auslanderSmaloSplit` & `ExactCategoriesProjectiveInjective.auslanderSmaloAlgClosed`: Theorem C
  (Auslander–Smalø equality).
* `ExactCategoriesProjectiveInjective.dualizingCharacterizations`: Theorem 2.4 (six equivalent characterizations of
  dualizing `k`-varieties over every field).
* `ExactCategoriesProjectiveInjective.bimoduleTraceTheorem`: Theorem 5.1 strengthened to arbitrary characteristic.
-/

@[expose] public section

namespace ExactCategoriesProjectiveInjective

universe u v

/-- **Theorem A & Corollary B (all fields, split version).** -/
theorem mainExactSplit : Statement.MainExactSplit.{u, v} :=
  Exact.mainExactSplit

/-- **Theorem A & Corollary B (all algebraically closed fields, arbitrary characteristic).** -/
theorem mainExactAlgClosed : Statement.MainExactAlgClosed.{u, v} :=
  Exact.mainExactAlgClosed

/-- **Remark 5.19 (one-sided splitting)**: injective cogenerator and finite-rank free `K₀(C, E)`
assuming only that `End_C(P)` is split (without splitness on injectives). -/
theorem mainExactOneSidedSplit : Statement.MainExactOneSidedSplit.{u, v} :=
  Exact.mainExactOneSidedSplit

/-- **Resolving subcategory counting (all fields, split version).** -/
theorem resolvingCountingSplit : Statement.ExactCategoriesProjectiveInjectiveSplit.{u} :=
  Exact.resolvingCountingSplit

/-- **Resolving subcategory counting (all algebraically closed fields, arbitrary characteristic).** -/
theorem resolvingCountingAlgClosed : Statement.ExactCategoriesProjectiveInjectiveAlgClosed.{u} :=
  Exact.resolvingCountingAlgClosed

/-- **Theorem C (Auslander–Smalø equality, all fields, split version).** -/
theorem auslanderSmaloSplit : Statement.AuslanderSmaloSplit.{u} :=
  Exact.auslanderSmaloSplit

/-- **Theorem C (Auslander–Smalø equality, all algebraically closed fields, arbitrary char).** -/
theorem auslanderSmaloAlgClosed : Statement.AuslanderSmaloAlgClosed.{u} :=
  Exact.auslanderSmaloAlgClosed

/-- **Theorem 2.4 (Equivalent characterizations of dualizing `k`-varieties over every field).** -/
theorem dualizingCharacterizations : Statement.DualizingCharacterizations.{u, v} :=
  Exact.dualizingCharacterizations

/-- **Theorem 5.1 (All-characteristic Bimodule Trace Theorem over every field).** -/
theorem bimoduleTraceTheorem : Statement.BimoduleTraceTheorem.{u} :=
  Bimodule.bimoduleTraceTheorem

end ExactCategoriesProjectiveInjective
