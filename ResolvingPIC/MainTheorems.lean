module

public import ResolvingPIC.Bimodule.TraceTheorem
public import ResolvingPIC.Exact.MainResults

/-!
# Main theorems: Grothendieck groups and projective–injective counting

This file collects the nine proved headline theorems of the all-characteristic split
formalization of *Grothendieck groups and projective–injective counting for exact categories
with a projective generator*:

* `ResolvingPIC.mainExactSplit` & `ResolvingPIC.mainExactAlgClosed`: Theorem A and Corollary B.
* `ResolvingPIC.mainExactOneSidedSplit`: Remark 5.19 (injective cogenerator and finite-rank free
  `K₀(ℰ)` assuming only that `End_ℰ(P)` is split, without splitness on injectives).
* `ResolvingPIC.resolvingPICSplit` & `ResolvingPIC.resolvingPICAlgClosed`: Theorem 5.14 and
  Corollary 5.18 for contravariantly finite resolving subcategories of `mod Λ`.
* `ResolvingPIC.auslanderSmaloSplit` & `ResolvingPIC.auslanderSmaloAlgClosed`: Theorem C
  (Auslander–Smalø equality).
* `ResolvingPIC.dualizingCharacterizations`: Theorem 2.4 (six equivalent characterizations of
  dualizing `k`-varieties over every field).
* `ResolvingPIC.bimoduleTraceTheorem`: Theorem 5.1 strengthened to arbitrary characteristic.
-/

@[expose] public section

namespace ResolvingPIC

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

/-- **Resolving PIC (all fields, split version).** -/
theorem resolvingPICSplit : Statement.ResolvingPICSplit.{u} :=
  Exact.resolvingPICSplit

/-- **Resolving PIC (all algebraically closed fields, arbitrary characteristic).** -/
theorem resolvingPICAlgClosed : Statement.ResolvingPICAlgClosed.{u} :=
  Exact.resolvingPICAlgClosed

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

end ResolvingPIC
