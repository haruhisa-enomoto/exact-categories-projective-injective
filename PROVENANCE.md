# Provenance

Haruhisa Enomoto directs and maintains this Lean 4 formalization. The frozen
draft manuscript *Grothendieck groups and projective–injective counting for
exact categories with a projective generator* (`paper/resolving-pic/main.tex`
at commit `9e061a583`) and the all-characteristic strengthening notes are part
of the author's research repository. See [docs/MANUSCRIPT.md](docs/MANUSCRIPT.md).
The project makes no priority claim.

## Contributions

AI coding agents (Antigravity) wrote the Lean 4 development under the author's
direction on 29–30 December 2026. The author specified the target: formalize the
strong all-characteristic split version (every field under the split assumption,
hence every algebraically closed field in arbitrary characteristic), following
the draft paper's architecture in Sections 2–4 and strengthening Section 5 via
the all-characteristic powered cyclic-repetition character formula, and package
the result to Palomar verification standards without submitting.

No independent human review of the Lean statements or proofs has been recorded.
The [verification records](verification/README.md) document compilation, axiom
inspection, and independent kernel replays.

## Dependencies

The package uses Lean `v4.37.0-rc1`, Mathlib at commit
`92ac5b105c40dbce136526a6fc8256d5ea58f558`, and 235 unmodified Lean modules
from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at commit
`f98bd9c3c208db35fc8f57a4d28b8c152fb83008` in the local source package
`vendor/TauCeti`. [Challenge.lean](Challenge.lean) imports only Mathlib. See
[VENDORED.md](VENDORED.md) and [vendor/TauCeti/upstream.json](vendor/TauCeti/upstream.json).

The package is distributed under the [Apache License 2.0](LICENSE). Vendored
Tau Ceti files retain their original copyright notices and Apache 2.0 license.
