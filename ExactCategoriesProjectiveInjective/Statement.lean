module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Simple
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Independent statements: Grothendieck groups and projective–injective counting

This file states the headline theorems of *Grothendieck groups and projective–injective counting
for exact categories with a projective generator* in their strong all-characteristic split form
(every field under the split assumption, hence every algebraically closed field in arbitrary
characteristic), using Mathlib definitions only.

## Main statements

* `ExactCategoriesProjectiveInjective.Statement.MainExactSplit` & `ExactCategoriesProjectiveInjective.Statement.MainExactAlgClosed`:
  Theorem A and Corollary B (`K₀(ℰ) ≅ ℤ^{|P|}`, existence of an injective cogenerator, and
  `# ind 𝒫(ℰ) = rank K₀(ℰ) = # ind ℐ(ℰ)`) over every field under splitness and unconditionally
  over every algebraically closed field.
* `ExactCategoriesProjectiveInjective.Statement.MainExactOneSidedSplit`:
  Remark 5.19 (injective cogenerator and finite-rank free `K₀(ℰ)` assuming only `End_ℰ(P)` split).
* `ExactCategoriesProjectiveInjective.Statement.ResolvingCountingSplit` & `ExactCategoriesProjectiveInjective.Statement.ResolvingCountingAlgClosed`:
  Theorem 5.14 and Corollary 5.18 for contravariantly finite resolving subcategories of `mod Λ`.
* `ExactCategoriesProjectiveInjective.Statement.AuslanderSmaloSplit` & `ExactCategoriesProjectiveInjective.Statement.AuslanderSmaloAlgClosed`:
  Theorem C (Auslander–Smalø equality) for functorially finite extension- and summand-closed
  subcategories of `mod Λ`.
* `ExactCategoriesProjectiveInjective.Statement.DualizingCharacterizations`:
  Theorem 2.4 (six equivalent characterizations of dualizing `k`-varieties over every field).
* `ExactCategoriesProjectiveInjective.Statement.BimoduleTraceTheorem`:
  Theorem 5.1 strengthened to arbitrary characteristic: equal left and right projective traces
  for stably idempotent biprojective bimodules over any split finite-dimensional algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ZeroObject

namespace ExactCategoriesProjectiveInjective.Statement

universe u v

/-! ### Finite-dimensional right modules and split algebras -/

/-- The category `mod Λ` of finite-dimensional right `Λ`-modules, realized as finitely generated
left `Λᵐᵒᵖ`-modules. -/
abbrev RightMod (Λ : Type u) [Ring Λ] : Type (u + 1) := FGModuleCat.{u} Λᵐᵒᵖ

/-- The category `mod Λᵒᵖ` of finite-dimensional left `Λ`-modules. -/
abbrev LeftMod (Λ : Type u) [Ring Λ] : Type (u + 1) := FGModuleCat.{u} Λ

/-- A finite-dimensional `k`-algebra `Λ` is *split* if every simple right `Λ`-module has
endomorphism ring `k`. -/
def IsSplitAlgebra (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ] : Prop :=
  ∀ (I : Ideal Λᵐᵒᵖ), I.IsMaximal →
    Function.Bijective (algebraMap k (Module.End Λᵐᵒᵖ (Λᵐᵒᵖ ⧸ I)))

/-- An object `X` in a `k`-linear category has *split* endomorphism ring if every endomorphism
differs from a scalar multiple of the identity by a nilpotent endomorphism. For an indecomposable
object of a Hom-finite `k`-linear category, this is equivalent to `End(X) / rad End(X) ≅ k`. -/
def IsSplitEnd (k : Type u) [Field k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
    (X : C) : Prop :=
  ∀ f : X ⟶ X, ∃ c : k, IsNilpotent (End.of (f - c • 𝟙 X))

/-! ### Quillen exact structures and Grothendieck groups -/

/-- A short complex `X₁ ⟶ X₂ ⟶ X₃` is a kernel–cokernel pair if `f` is a kernel of `g` and
`g` is a cokernel of `f`. -/
def IsKernelCokernelPair {C : Type v} [Category.{u} C] [HasZeroMorphisms C]
    (S : ShortComplex C) : Prop :=
  Nonempty (IsLimit (KernelFork.ofι S.f S.zero)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))

/-- A Quillen exact structure on an additive category in its self-dual E0/E1/E2 form. -/
structure ExactStructure (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] where
  /-- The distinguished short complexes (conflations). -/
  Conflation : ObjectProperty (ShortComplex C)
  /-- Every conflation is a kernel–cokernel pair. -/
  isKernelCokernelPair : ∀ S, Conflation S → IsKernelCokernelPair S
  /-- Conflations are closed under isomorphism of short complexes. -/
  isClosedUnderIsomorphisms : Conflation.IsClosedUnderIsomorphisms
  /-- E0: identities are inflations. -/
  isInflation_id : ∀ X : C, ∃ (Z : C) (p : X ⟶ Z) (h : 𝟙 X ≫ p = 0),
    Conflation (ShortComplex.mk (𝟙 X) p h)
  /-- E0op: identities are deflations. -/
  isDeflation_id : ∀ X : C, ∃ (W : C) (i : W ⟶ X) (h : i ≫ 𝟙 X = 0),
    Conflation (ShortComplex.mk i (𝟙 X) h)
  /-- E1: inflations are closed under composition. -/
  isInflation_comp : ∀ {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z),
    (∃ (W₁ : C) (p₁ : Y ⟶ W₁) (h₁ : i ≫ p₁ = 0), Conflation (ShortComplex.mk i p₁ h₁)) →
    (∃ (W₂ : C) (p₂ : Z ⟶ W₂) (h₂ : j ≫ p₂ = 0), Conflation (ShortComplex.mk j p₂ h₂)) →
    ∃ (W : C) (p : Z ⟶ W) (h : (i ≫ j) ≫ p = 0), Conflation (ShortComplex.mk (i ≫ j) p h)
  /-- E1op: deflations are closed under composition. -/
  isDeflation_comp : ∀ {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z),
    (∃ (W₁ : C) (i₁ : W₁ ⟶ X) (h₁ : i₁ ≫ p = 0), Conflation (ShortComplex.mk i₁ p h₁)) →
    (∃ (W₂ : C) (i₂ : W₂ ⟶ Y) (h₂ : i₂ ≫ q = 0), Conflation (ShortComplex.mk i₂ q h₂)) →
    ∃ (W : C) (i : W ⟶ X) (h : i ≫ (p ≫ q) = 0), Conflation (ShortComplex.mk i (p ≫ q) h)
  /-- E2: pushouts of inflations exist and are inflations. -/
  pushout_inflation : ∀ {X Y X' : C} (i : X ⟶ Y) (f : X ⟶ X'),
    (∃ (Z : C) (p : Y ⟶ Z) (h : i ≫ p = 0), Conflation (ShortComplex.mk i p h)) →
    ∃ (Y' : C) (i' : X' ⟶ Y') (g : Y ⟶ Y'), IsPushout i f g i' ∧
      ∃ (Z' : C) (p' : Y' ⟶ Z') (h' : i' ≫ p' = 0), Conflation (ShortComplex.mk i' p' h')
  /-- E2op: pullbacks of deflations exist and are deflations. -/
  pullback_deflation : ∀ {Y Z Z' : C} (p : Y ⟶ Z) (g : Z' ⟶ Z),
    (∃ (X : C) (i : X ⟶ Y) (h : i ≫ p = 0), Conflation (ShortComplex.mk i p h)) →
    ∃ (Y' : C) (p' : Y' ⟶ Z') (f : Y' ⟶ Y), IsPullback f p' p g ∧
      ∃ (X' : C) (i' : X' ⟶ Y') (h' : i' ≫ p' = 0), Conflation (ShortComplex.mk i' p' h')

namespace ExactStructure

variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A morphism is an inflation of `E` if it occurs as the first map of a conflation. -/
def IsInflation (E : ExactStructure C) {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (p : Y ⟶ Z) (h : i ≫ p = 0), E.Conflation (ShortComplex.mk i p h)

/-- A morphism is a deflation of `E` if it occurs as the second map of a conflation. -/
def IsDeflation (E : ExactStructure C) {Y Z : C} (p : Y ⟶ Z) : Prop :=
  ∃ (X : C) (i : X ⟶ Y) (h : i ≫ p = 0), E.Conflation (ShortComplex.mk i p h)

/-- Relative projectivity with respect to `E`. -/
def IsProjective (E : ExactStructure C) : ObjectProperty C := fun Q =>
  ∀ ⦃X Y : C⦄ {p : X ⟶ Y}, E.IsDeflation p → ∀ f : Q ⟶ Y, ∃ g : Q ⟶ X, g ≫ p = f

/-- Relative injectivity with respect to `E`. -/
def IsInjective (E : ExactStructure C) : ObjectProperty C := fun J =>
  ∀ ⦃X Y : C⦄ {i : X ⟶ Y}, E.IsInflation i → ∀ f : X ⟶ J, ∃ g : Y ⟶ J, i ≫ g = f

/-- `E` has enough injectives if every object admits an inflation into an `E`-injective object. -/
def EnoughInjectives (E : ExactStructure C) : Prop :=
  ∀ X : C, ∃ (J : C) (i : X ⟶ J), E.IsInjective J ∧ E.IsInflation i

end ExactStructure

/-- The setoid of isomorphism on a category. -/
def isoSetoid (C : Type v) [Category.{u} C] : Setoid C where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X => ⟨Iso.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of objects of an essentially small category, in the small universe `u`. -/
def IsoClass (C : Type v) [Category.{u} C] [EssentiallySmall.{u} C] : Type u :=
  Quotient (isoSetoid (SmallModel.{u} C))

/-- The isomorphism class of an object `X : C` in `IsoClass C`. -/
noncomputable def isoClassOf {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C] (X : C) :
    IsoClass C :=
  Quotient.mk (isoSetoid (SmallModel.{u} C)) ((equivSmallModel.{u} C).functor.obj X)

/-- Conflation relations `[S.X₂] - [S.X₁] - [S.X₃]` in the free abelian group on `IsoClass C`. -/
def conflationRelations {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (E : ExactStructure C) :
    AddSubgroup (FreeAddCommGroup (IsoClass C)) :=
  AddSubgroup.closure
    { r | ∃ S : ShortComplex C, E.Conflation S ∧
      r = FreeAddCommGroup.of (isoClassOf S.X₂) -
          FreeAddCommGroup.of (isoClassOf S.X₁) -
          FreeAddCommGroup.of (isoClassOf S.X₃) }

/-- The Grothendieck group `K₀(C, E)` of an essentially small exact category. -/
def ExactK0 {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (E : ExactStructure C) : Type u :=
  FreeAddCommGroup (IsoClass C) ⧸ conflationRelations E

instance {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (E : ExactStructure C) :
    AddCommGroup (ExactK0 E) :=
  inferInstanceAs (AddCommGroup (FreeAddCommGroup (IsoClass C) ⧸ conflationRelations E))

/-! ### Indecomposables, additive closure, generators, and filtrations -/

/-- An object is indecomposable if it is nonzero and admits no nontrivial binary biproduct
decomposition. -/
def IsIndecomposable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ A B : C, Nonempty (X ≅ A ⊞ B) → IsZero A ∨ IsZero B

/-- The subtype of isomorphism classes of indecomposable objects satisfying `P`. -/
def IndClasses {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (P : ObjectProperty C) : Type u :=
  { c : IsoClass C // ∃ X : C, c = isoClassOf X ∧ P X ∧ IsIndecomposable X }

/-- Finite direct sums `P^{⊕ n}` defined recursively by binary biproducts. -/
noncomputable def finPower {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (P : C) : ℕ → C
  | 0 => 0
  | n + 1 => finPower P n ⊞ P

/-- The additive closure `add P`: direct summands of finite direct sums of copies of `P`. -/
def InAdd {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (P : C) : ObjectProperty C := fun X =>
  ∃ n : ℕ, Nonempty (Retract X (finPower P n))

/-- `P` is a projective generator of `(C, E)`. -/
def IsProjectiveGenerator {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (P : C) : Prop :=
  E.IsProjective P ∧ ∀ X : C, ∃ (P' : C) (p : P' ⟶ X), InAdd P P' ∧ E.IsDeflation p

/-- `I` is an injective cogenerator of `(C, E)`. -/
def IsInjectiveCogenerator {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (I : C) : Prop :=
  E.IsInjective I ∧ ∀ X : C, ∃ (I' : C) (i : X ⟶ I'), InAdd I I' ∧ E.IsInflation i

/-- `Y` admits an admissible filtration of length `d` with successive quotients in `add T`. -/
def HasAdmissibleFiltration {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (T : C) : ℕ → C → Prop
  | 0, Y => IsZero Y
  | d + 1, Y => ∃ (Y' Q : C) (i : Y' ⟶ Y) (p : Y ⟶ Q) (h : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p h) ∧ HasAdmissibleFiltration E T d Y' ∧ InAdd T Q

/-! ### Dualizing `k`-varieties -/

/-- Pointwise `k`-duality on contravariant `k`-linear functors. -/
noncomputable def pointwiseDualContra (k : Type u) [Field k] {C : Type v} [Category.{u} C]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} k) : C ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (Module.Dual k (F.obj (op X)))
  map f := ModuleCat.ofHom (LinearMap.dualMap (F.map f.op).hom)
  map_id X := by
    ext φ x
    change φ ((F.map (𝟙 (op X))).hom x) = φ x
    rw [F.map_id]
    rfl
  map_comp f g := by
    ext φ x
    change φ ((F.map (g.op ≫ f.op)).hom x) = φ ((F.map f.op).hom ((F.map g.op).hom x))
    rw [F.map_comp]
    rfl

/-- Pointwise `k`-duality on covariant `k`-linear functors. -/
noncomputable def pointwiseDualCo (k : Type u) [Field k] {C : Type v} [Category.{u} C]
    (G : C ⥤ ModuleCat.{u} k) : Cᵒᵖ ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (Module.Dual k (G.obj (unop X)))
  map f := ModuleCat.ofHom (LinearMap.dualMap (G.map f.unop).hom)
  map_id X := by
    ext φ x
    change φ ((G.map (𝟙 (unop X))).hom x) = φ x
    rw [G.map_id]
    rfl
  map_comp f g := by
    ext φ x
    change φ ((G.map (g.unop ≫ f.unop)).hom x) = φ ((G.map f.unop).hom ((G.map g.unop).hom x))
    rw [G.map_comp]
    rfl

/-- A contravariant `k`-linear functor `F : Cᵒᵖ ⥤ ModuleCat k` is finitely presented if it is
the cokernel of a map between representable functors. -/
def IsFinitelyPresentedContra (k : Type u) [Field k] {C : Type v} [Category.{u} C] [Preadditive C]
    [Linear k C] (F : Cᵒᵖ ⥤ ModuleCat.{u} k) : Prop :=
  ∃ (X Y : C) (f : X ⟶ Y) (p : (linearYoneda k C).obj Y ⟶ F)
    (h : (linearYoneda k C).map f ≫ p = 0),
    Nonempty (IsColimit (CokernelCofork.ofπ p h))

/-- A covariant `k`-linear functor `G : C ⥤ ModuleCat k` is finitely presented if it is
the cokernel of a map between corepresentable functors. -/
def IsFinitelyPresentedCo (k : Type u) [Field k] {C : Type v} [Category.{u} C] [Preadditive C]
    [Linear k C] (G : C ⥤ ModuleCat.{u} k) : Prop :=
  ∃ (X Y : C) (f : Y ⟶ X) (p : (linearCoyoneda k C).obj (op Y) ⟶ G)
    (h : (linearCoyoneda k C).map f.op ≫ p = 0),
    Nonempty (IsColimit (CokernelCofork.ofπ p h))

/-- A Hom-finite idempotent-complete `k`-linear additive category `C` is a *dualizing `k`-variety*
if pointwise `k`-duality preserves finitely presented functors in both variances. -/
def IsDualizingVariety (k : Type u) [Field k] (C : Type v) [Category.{u} C] [Preadditive C]
    [Linear k C] : Prop :=
  (∀ F : Cᵒᵖ ⥤ ModuleCat.{u} k,
    IsFinitelyPresentedContra k F → IsFinitelyPresentedCo k (pointwiseDualContra k F)) ∧
  (∀ G : C ⥤ ModuleCat.{u} k,
    IsFinitelyPresentedCo k G → IsFinitelyPresentedContra k (pointwiseDualCo k G))

/-! ### Module subcategories, approximations, and inherited exact structure -/

/-- A right `𝒞`-approximation of `M`. -/
def IsRightApproximation {C : Type v} [Category.{u} C] (𝒞 : ObjectProperty C)
    {U M : C} (f : U ⟶ M) : Prop :=
  𝒞 U ∧ ∀ (U' : C), 𝒞 U' → ∀ g : U' ⟶ M, ∃ h : U' ⟶ U, h ≫ f = g

/-- A left `𝒞`-approximation of `M`. -/
def IsLeftApproximation {C : Type v} [Category.{u} C] (𝒞 : ObjectProperty C)
    {M U : C} (f : M ⟶ U) : Prop :=
  𝒞 U ∧ ∀ (U' : C), 𝒞 U' → ∀ g : M ⟶ U', ∃ h : U ⟶ U', f ≫ h = g

/-- `𝒞` is contravariantly finite if every object admits a right `𝒞`-approximation. -/
def IsContravariantlyFinite {C : Type v} [Category.{u} C] (𝒞 : ObjectProperty C) : Prop :=
  ∀ M : C, ∃ (U : C) (f : U ⟶ M), IsRightApproximation 𝒞 f

/-- `𝒞` is covariantly finite if every object admits a left `𝒞`-approximation. -/
def IsCovariantlyFinite {C : Type v} [Category.{u} C] (𝒞 : ObjectProperty C) : Prop :=
  ∀ M : C, ∃ (U : C) (f : M ⟶ U), IsLeftApproximation 𝒞 f

/-- `𝒞` is functorially finite if it is both contravariantly and covariantly finite. -/
def IsFunctoriallyFinite {C : Type v} [Category.{u} C] (𝒞 : ObjectProperty C) : Prop :=
  IsContravariantlyFinite 𝒞 ∧ IsCovariantlyFinite 𝒞

/-- A full subcategory `𝒞 ⊆ mod Λ` is extension- and summand-closed (and contains zero and is
replete). -/
def IsExtensionSummandClosed {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) : Prop :=
  𝒞.IsClosedUnderIsomorphisms ∧ 𝒞.ContainsZero ∧
    𝒞.IsClosedUnderExtensions ∧ 𝒞.IsStableUnderRetracts

/-- A full subcategory `𝒳 ⊆ mod Λ` is resolving if it contains all projectives and is closed
under isomorphisms, extensions, kernels of epimorphisms, and direct summands. -/
def IsResolving {Λ : Type u} [Ring Λ] (𝒳 : ObjectProperty (RightMod Λ)) : Prop :=
  IsExtensionSummandClosed 𝒳 ∧
    (∀ P : RightMod Λ, Projective P → 𝒳 P) ∧
    (∀ S : ShortComplex (RightMod Λ), S.ShortExact → 𝒳 S.X₂ → 𝒳 S.X₃ → 𝒳 S.X₁)

/-- Isomorphism classes of objects of an essentially small category belonging to `P`. -/
def PropIsoClass {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    (P : ObjectProperty C) : Type u :=
  { c : IsoClass C // ∃ X : C, c = isoClassOf X ∧ P X }

/-- The isomorphism class of an object satisfying `P` inside `PropIsoClass P`. -/
noncomputable def propIsoClassOf {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {P : ObjectProperty C} (X : C) (hX : P X) : PropIsoClass P :=
  ⟨isoClassOf X, ⟨X, rfl, hX⟩⟩

/-- Inherited conflation relations for a subcategory `𝒞 ⊆ mod Λ`, defined via short exact
sequences in `mod Λ` with all three terms in `𝒞`. -/
def subcatConflationRelations {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) :
    AddSubgroup (FreeAddCommGroup (PropIsoClass 𝒞)) :=
  AddSubgroup.closure
    { r | ∃ (S : ShortComplex (RightMod Λ)) (h₁ : 𝒞 S.X₁) (h₂ : 𝒞 S.X₂) (h₃ : 𝒞 S.X₃),
      S.ShortExact ∧
      r = FreeAddCommGroup.of (propIsoClassOf S.X₂ h₂) -
          FreeAddCommGroup.of (propIsoClassOf S.X₁ h₁) -
          FreeAddCommGroup.of (propIsoClassOf S.X₃ h₃) }

/-- The exact Grothendieck group `K₀(𝒞)` of a subcategory `𝒞 ⊆ mod Λ` with the inherited
exact structure. -/
def SubcatExactK0 {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) : Type u :=
  FreeAddCommGroup (PropIsoClass 𝒞) ⧸ subcatConflationRelations 𝒞

instance {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) :
    AddCommGroup (SubcatExactK0 𝒞) :=
  inferInstanceAs (AddCommGroup
    (FreeAddCommGroup (PropIsoClass 𝒞) ⧸ subcatConflationRelations 𝒞))

/-- Relative `Ext`-projectivity in `𝒞 ⊆ mod Λ` for the inherited exact structure. -/
def IsSubcatProjective {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) :
    ObjectProperty (RightMod Λ) := fun Q =>
  𝒞 Q ∧ ∀ (S : ShortComplex (RightMod Λ)), S.ShortExact → 𝒞 S.X₁ → 𝒞 S.X₂ → 𝒞 S.X₃ →
    ∀ f : Q ⟶ S.X₃, ∃ g : Q ⟶ S.X₂, g ≫ S.g = f

/-- Relative `Ext`-injectivity in `𝒞 ⊆ mod Λ` for the inherited exact structure. -/
def IsSubcatInjective {Λ : Type u} [Ring Λ] (𝒞 : ObjectProperty (RightMod Λ)) :
    ObjectProperty (RightMod Λ) := fun J =>
  𝒞 J ∧ ∀ (S : ShortComplex (RightMod Λ)), S.ShortExact → 𝒞 S.X₁ → 𝒞 S.X₂ → 𝒞 S.X₃ →
    ∀ f : S.X₁ ⟶ J, ∃ g : S.X₂ ⟶ J, S.f ≫ g = f

/-- Indecomposable isomorphism classes of `mod Λ` satisfying `P`. -/
def SubcatIndClasses {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (P : ObjectProperty (RightMod Λ)) : Type u :=
  IndClasses (C := RightMod Λ) P

/-- Exact `k`-linear equivalence between an exact category `(C, E)` and a subcategory `𝒞 ⊆ mod Γ`
with the inherited exact structure. -/
def HasExactLinearEquiv (k : Type u) [Field k] {C : Type v} [Category.{u} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [Linear k C] (E : ExactStructure C)
    (Γ : Type u) [Ring Γ] [Algebra k Γ] (𝒞 : ObjectProperty (RightMod Γ)) : Prop :=
  ∃ (e : C ≌ 𝒞.FullSubcategory),
    e.functor.Additive ∧
    (∀ {X Y : C} (c : k) (f : X ⟶ Y),
      (e.functor.map (c • f)).hom.hom = c • (e.functor.map f).hom.hom) ∧
    (∀ S : ShortComplex C, E.Conflation S ↔ ((S.map e.functor).map 𝒞.ι).ShortExact)

/-- Right `End P`-module structure on `P ⟶ X` via precomposition (`op a • f = a.asHom ≫ f`). -/
@[instance_reducible]
def moritaHomModule {C : Type v} [Category.{u} C] [Preadditive C] (P X : C) :
    Module (End P)ᵐᵒᵖ (P ⟶ X) where
  smul a f := a.unop.asHom ≫ f
  one_smul f := Category.id_comp f
  mul_smul a b f := Category.assoc a.unop.asHom b.unop.asHom f
  smul_zero _ := Limits.comp_zero
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  add_smul _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_smul _ := Limits.zero_comp

/-- The Morita embedding image `ℙ(C) ⊆ mod End_C(P)`, where `ℙ X = (P ⟶ X)` as a right
`End P`-module via precomposition. -/
def MoritaImage {C : Type v} [Category.{u} C] [Preadditive C] (P : C) :
    ObjectProperty (RightMod (End P)) := fun M =>
  ∃ X : C, Nonempty (letI := moritaHomModule P X; M.obj ≅ ModuleCat.of (End P)ᵐᵒᵖ (P ⟶ X))

/-! ### Balanced tensor products, bimodules, and split projective `K₀` for Theorem 5.1 -/

/-- The balanced tensor product `M ⊗_Γ N` over a `k`-algebra `Γ`, constructed as the quotient of
`M ⊗[k] N` by the `k`-subspace spanned by `(op r • m) ⊗ₜ n - m ⊗ₜ (r • n)`. -/
abbrev BalancedTensor (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module Γᵐᵒᵖ M] [Module Γ N] : Type u :=
  (M ⊗[k] N) ⧸ Submodule.span k
    { z : M ⊗[k] N | ∃ (m : M) (r : Γ) (n : N),
      z = (MulOpposite.op r • m) ⊗ₜ[k] n - m ⊗ₜ[k] (r • n) }

/-- Pure tensor `m ⊗_Γ n` in `BalancedTensor k Γ M N`. -/
noncomputable def BalancedTensor.tmul {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module Γᵐᵒᵖ M] [Module Γ N] (m : M) (n : N) : BalancedTensor k Γ M N :=
  Submodule.Quotient.mk (m ⊗ₜ[k] n)

/-- Scalar multiplication by `r : R` as a `k`-linear endomorphism of `M`. -/
def smulLinearMap (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (r : R) :
    M →ₗ[k] M where
  toFun m := r • m
  map_add' := smul_add r
  map_smul' c m := by
    change r • (c • m) = c • (r • m)
    rw [← algebraMap_smul R c m, ← algebraMap_smul R c (r • m), smul_smul, smul_smul,
      Algebra.commutes]

/-- Left `Γ`-module structure on `BalancedTensor k Γ M N` when `M` is a `Γ`-bimodule. -/
@[instance_reducible]
noncomputable def BalancedTensor.leftModule (k : Type u) [Field k] (Γ : Type u) [Ring Γ]
    [Algebra k Γ] (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module Γ M] [Module Γᵐᵒᵖ M] [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M]
    [Module Γ N] : Module Γ (BalancedTensor k Γ M N) :=
  let act (r : Γ) : BalancedTensor k Γ M N →ₗ[k] BalancedTensor k Γ M N :=
    Submodule.mapQ _ _ (TensorProduct.map (smulLinearMap k M r) LinearMap.id)
      (by
        rw [Submodule.span_le]
        rintro _ ⟨m, s, n, rfl⟩
        refine Submodule.subset_span ⟨r • m, s, n, ?_⟩
        rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change (r • (MulOpposite.op s • m)) ⊗ₜ[k] n - (r • m) ⊗ₜ[k] (s • n) =
          (MulOpposite.op s • (r • m)) ⊗ₜ[k] n - (r • m) ⊗ₜ[k] (s • n)
        rw [smul_comm])
  have hact (r : Γ) (m : M) (n : N) :
      act r (BalancedTensor.tmul m n) = BalancedTensor.tmul (r • m) n := rfl
  let hom : Γ →+* Module.End k (BalancedTensor k Γ M N) :=
    { toFun := act
      map_one' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact 1 m n).trans (congrArg (fun m' => BalancedTensor.tmul m' n) (one_smul Γ m))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, ha, hb]; rfl
      map_mul' := fun r s => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact (r * s) m n).trans
            ((congrArg (fun m' => BalancedTensor.tmul m' n) (mul_smul r s m)).trans
              ((hact r (s • m) n).symm.trans (congrArg (act r) (hact s m n).symm)))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
      map_zero' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact 0 m n).trans
            ((congrArg (fun m' => BalancedTensor.tmul m' n) (zero_smul Γ m)).trans
              (by change Submodule.Quotient.mk (0 ⊗ₜ[k] n) = 0
                  rw [TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, ha, hb, map_add]
      map_add' := fun r s => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact (r + s) m n).trans
            ((congrArg (fun m' => BalancedTensor.tmul m' n) (add_smul r s m)).trans
              (by change Submodule.Quotient.mk ((r • m + s • m) ⊗ₜ[k] n) = _
                  rw [TensorProduct.add_tmul, Submodule.Quotient.mk_add]; rfl))
        | add a b ha hb =>
          rw [Submodule.Quotient.mk_add, map_add, ha, hb]
          change (act r _ + act s _) + (act r _ + act s _) =
            act r (Submodule.Quotient.mk a + Submodule.Quotient.mk b) +
            act s (Submodule.Quotient.mk a + Submodule.Quotient.mk b)
          rw [map_add, map_add, add_add_add_comm] }
  Module.compHom (BalancedTensor k Γ M N) hom

/-- Right `Γ`-module structure on `BalancedTensor k Γ M N` when `N` is a `Γ`-bimodule. -/
@[instance_reducible]
noncomputable def BalancedTensor.rightModule (k : Type u) [Field k] (Γ : Type u) [Ring Γ]
    [Algebra k Γ] (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module Γᵐᵒᵖ M] [Module Γ N] [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N]
    [IsScalarTower k Γᵐᵒᵖ N] : Module Γᵐᵒᵖ (BalancedTensor k Γ M N) :=
  let act (r : Γᵐᵒᵖ) : BalancedTensor k Γ M N →ₗ[k] BalancedTensor k Γ M N :=
    Submodule.mapQ _ _ (TensorProduct.map LinearMap.id (smulLinearMap k N r))
      (by
        rw [Submodule.span_le]
        rintro _ ⟨m, s, n, rfl⟩
        refine Submodule.subset_span ⟨m, s, r • n, ?_⟩
        rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change (MulOpposite.op s • m) ⊗ₜ[k] (r • n) - m ⊗ₜ[k] (r • (s • n)) =
          (MulOpposite.op s • m) ⊗ₜ[k] (r • n) - m ⊗ₜ[k] (s • (r • n))
        rw [← smul_comm s r n])
  have hact (r : Γᵐᵒᵖ) (m : M) (n : N) :
      act r (BalancedTensor.tmul m n) = BalancedTensor.tmul m (r • n) := rfl
  let hom : Γᵐᵒᵖ →+* Module.End k (BalancedTensor k Γ M N) :=
    { toFun := act
      map_one' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact 1 m n).trans
            (congrArg (fun n' => BalancedTensor.tmul m n') (one_smul Γᵐᵒᵖ n))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, ha, hb]; rfl
      map_mul' := fun r s => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact (r * s) m n).trans
            ((congrArg (fun n' => BalancedTensor.tmul m n') (mul_smul r s n)).trans
              ((hact r m (s • n)).symm.trans (congrArg (act r) (hact s m n).symm)))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
      map_zero' := by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact 0 m n).trans
            ((congrArg (fun n' => BalancedTensor.tmul m n') (zero_smul Γᵐᵒᵖ n)).trans
              (by change Submodule.Quotient.mk (m ⊗ₜ[k] 0) = 0
                  rw [TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]))
        | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, ha, hb, map_add]
      map_add' := fun r s => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with | H x =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (hact (r + s) m n).trans
            ((congrArg (fun n' => BalancedTensor.tmul m n') (add_smul r s n)).trans
              (by change Submodule.Quotient.mk (m ⊗ₜ[k] (r • n + s • n)) = _
                  rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]; rfl))
        | add a b ha hb =>
          rw [Submodule.Quotient.mk_add, map_add, ha, hb]
          change (act r _ + act s _) + (act r _ + act s _) =
            act r (Submodule.Quotient.mk a + Submodule.Quotient.mk b) +
            act s (Submodule.Quotient.mk a + Submodule.Quotient.mk b)
          rw [map_add, map_add, add_add_add_comm] }
  Module.compHom (BalancedTensor k Γ M N) hom

/-- A `Γ`-bimodule homomorphism between two `Γ`-bimodules. -/
structure BimodHom (Γ : Type u) [Ring Γ] (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] where
  toFun : X → Y
  map_add' : ∀ x₁ x₂, toFun (x₁ + x₂) = toFun x₁ + toFun x₂
  map_smul_left' : ∀ (r : Γ) (x : X), toFun (r • x) = r • toFun x
  map_smul_right' : ∀ (r : Γᵐᵒᵖ) (x : X), toFun (r • x) = r • toFun x

/-- The free rank-one `Γ`-bimodule `Γ ⊗[k] Γ`, with left `Γ`-action on the first factor
`r • (a ⊗ₜ c) = (r * a) ⊗ₜ c` and right `Γ`-action on the second factor
`op s • (a ⊗ₜ c) = a ⊗ₜ (c * s)`. -/
structure FreeBimod (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ] where
  val : Γ ⊗[k] Γ

namespace FreeBimod

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

instance : AddCommGroup (FreeBimod k Γ) :=
  (show FreeBimod k Γ ≃ Γ ⊗[k] Γ from ⟨FreeBimod.val, FreeBimod.mk, fun _ => rfl, fun _ => rfl⟩).addCommGroup

noncomputable instance : Module Γ (FreeBimod k Γ) where
  smul r x := ⟨TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id x.val⟩
  one_smul x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulLeft k (1 : Γ) = LinearMap.id := LinearMap.ext one_mul
    change TensorProduct.map (LinearMap.mulLeft k (1 : Γ)) LinearMap.id x.val = x.val
    rw [h, TensorProduct.map_id]; rfl)
  mul_smul r s x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulLeft k (r * s) = (LinearMap.mulLeft k r).comp (LinearMap.mulLeft k s) :=
      LinearMap.ext fun a => mul_assoc r s a
    change TensorProduct.map (LinearMap.mulLeft k (r * s)) LinearMap.id x.val =
      TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id
        (TensorProduct.map (LinearMap.mulLeft k s) LinearMap.id x.val)
    rw [h, ← LinearMap.comp_id (LinearMap.id : Γ →ₗ[k] Γ), TensorProduct.map_comp]; rfl)
  smul_zero r := congrArg FreeBimod.mk (map_zero _)
  smul_add r x y := congrArg FreeBimod.mk (map_add _ x.val y.val)
  add_smul r s x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulLeft k (r + s) = LinearMap.mulLeft k r + LinearMap.mulLeft k s :=
      LinearMap.ext fun a => add_mul r s a
    change TensorProduct.map (LinearMap.mulLeft k (r + s)) LinearMap.id x.val = _
    rw [h, TensorProduct.map_add_left]; rfl)
  zero_smul x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulLeft k (0 : Γ) = 0 := LinearMap.ext zero_mul
    change TensorProduct.map (LinearMap.mulLeft k (0 : Γ)) LinearMap.id x.val = 0
    rw [h, TensorProduct.map_zero_left]; rfl)

noncomputable instance : Module Γᵐᵒᵖ (FreeBimod k Γ) where
  smul s x := ⟨TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) x.val⟩
  one_smul x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulRight k (1 : Γ) = LinearMap.id := LinearMap.ext mul_one
    change TensorProduct.map LinearMap.id (LinearMap.mulRight k (1 : Γ)) x.val = x.val
    rw [h, TensorProduct.map_id]; rfl)
  mul_smul r s x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulRight k (r * s).unop =
        (LinearMap.mulRight k r.unop).comp (LinearMap.mulRight k s.unop) :=
      LinearMap.ext fun a => (mul_assoc a s.unop r.unop).symm
    change TensorProduct.map LinearMap.id (LinearMap.mulRight k (r * s).unop) x.val =
      TensorProduct.map LinearMap.id (LinearMap.mulRight k r.unop)
        (TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) x.val)
    rw [h, ← LinearMap.comp_id (LinearMap.id : Γ →ₗ[k] Γ), TensorProduct.map_comp]; rfl)
  smul_zero r := congrArg FreeBimod.mk (map_zero _)
  smul_add r x y := congrArg FreeBimod.mk (map_add _ x.val y.val)
  add_smul r s x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulRight k (r + s).unop =
        LinearMap.mulRight k r.unop + LinearMap.mulRight k s.unop :=
      LinearMap.ext fun a => mul_add a r.unop s.unop
    change TensorProduct.map LinearMap.id (LinearMap.mulRight k (r + s).unop) x.val = _
    rw [h, TensorProduct.map_add_right]; rfl)
  zero_smul x := congrArg FreeBimod.mk (by
    have h : LinearMap.mulRight k (0 : Γ) = 0 := LinearMap.ext mul_zero
    change TensorProduct.map LinearMap.id (LinearMap.mulRight k (0 : Γ)) x.val = 0
    rw [h, TensorProduct.map_zero_right]; rfl)

end FreeBimod

/-- A `Γ`-bimodule homomorphism factors through a projective `Γ`-bimodule if it factors through
a finite free `Γ`-bimodule `(Fin n → FreeBimod k Γ)`. -/
def FactorsThroughProjectiveBimodule (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f : BimodHom Γ X Y) : Prop :=
  ∃ (n : ℕ) (a : BimodHom Γ X (Fin n → FreeBimod k Γ))
    (b : BimodHom Γ (Fin n → FreeBimod k Γ) Y),
    ∀ x : X, f.toFun x = b.toFun (a.toFun x)

/-- Two bimodule homomorphisms are stably equal if their difference factors through a
projective bimodule. -/
def StablyEq (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f g : BimodHom Γ X Y) : Prop :=
  FactorsThroughProjectiveBimodule k Γ
    { toFun := fun x => f.toFun x - g.toFun x
      map_add' := fun x₁ x₂ => by
        rw [f.map_add', g.map_add']
        exact add_sub_add_comm _ _ _ _
      map_smul_left' := fun r x => by
        rw [f.map_smul_left', g.map_smul_left', smul_sub]
      map_smul_right' := fun r x => by
        rw [f.map_smul_right', g.map_smul_right', smul_sub] }

/-- A bimodule homomorphism is stably invertible if it admits a two-sided inverse modulo maps
factoring through projective bimodules. -/
def IsStablyIso (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f : BimodHom Γ X Y) : Prop :=
  ∃ g : BimodHom Γ Y X,
    StablyEq k Γ
      { toFun := fun x => g.toFun (f.toFun x)
        map_add' := fun x₁ x₂ => by rw [f.map_add', g.map_add']
        map_smul_left' := fun r x => by rw [f.map_smul_left', g.map_smul_left']
        map_smul_right' := fun r x => by rw [f.map_smul_right', g.map_smul_right'] }
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul_left' := fun _ _ => rfl
        map_smul_right' := fun _ _ => rfl } ∧
    StablyEq k Γ
      { toFun := fun y => f.toFun (g.toFun y)
        map_add' := fun y₁ y₂ => by rw [g.map_add', f.map_add']
        map_smul_left' := fun r y => by rw [g.map_smul_left', f.map_smul_left']
        map_smul_right' := fun r y => by rw [g.map_smul_right', f.map_smul_right'] }
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul_left' := fun _ _ => rfl
        map_smul_right' := fun _ _ => rfl }

/-- The object property of finitely generated projective right `Γ`-modules. -/
def isRightProj (Γ : Type u) [Ring Γ] : ObjectProperty (RightMod Γ) :=
  fun P => Projective P

/-- The object property of finitely generated projective left `Γ`-modules. -/
def isLeftProj (Γ : Type u) [Ring Γ] : ObjectProperty (LeftMod Γ) :=
  fun Q => Projective Q

/-- Split biproduct relations on a subcategory `P` of an additive category. -/
def propSplitRelations {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (P : ObjectProperty C) :
    AddSubgroup (FreeAddCommGroup (PropIsoClass P)) :=
  AddSubgroup.closure
    { r | ∃ (X Y : C) (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)),
      r = FreeAddCommGroup.of (propIsoClassOf (X ⊞ Y) hXY) -
          FreeAddCommGroup.of (propIsoClassOf X hX) -
          FreeAddCommGroup.of (propIsoClassOf Y hY) }

/-- The split Grothendieck group `K₀^sp(P)` of a subcategory `P` closed under binary biproducts. -/
def PropSplitK0 {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (P : ObjectProperty C) : Type u :=
  FreeAddCommGroup (PropIsoClass P) ⧸ propSplitRelations P

instance {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] (P : ObjectProperty C) :
    AddCommGroup (PropSplitK0 P) :=
  inferInstanceAs (AddCommGroup (FreeAddCommGroup (PropIsoClass P) ⧸ propSplitRelations P))

/-- The class of an object satisfying `P` in `PropSplitK0 P`. -/
noncomputable def PropSplitK0.of {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    (X : C) (hX : P X) : PropSplitK0 P :=
  QuotientAddGroup.mk (FreeAddCommGroup.of (propIsoClassOf X hX))

/-! ### The nine headline theorem statements -/

/-- **Theorem A (one-sided split version, Remark 5.19).**
Over any field `k` of arbitrary characteristic, let `(C, E)` be an essentially small,
idempotent-complete, Hom-finite `k`-linear exact category with a projective generator `P` whose
underlying additive category is a dualizing `k`-variety. Assuming only that `End_C(P)` is a split
`k`-algebra (without assuming splitness on injectives), `E` admits an injective cogenerator `I`
and `K₀(C, E)` is a finitely generated free abelian group. -/
def MainExactOneSidedSplit : Prop :=
  ∀ (k : Type u) [Field k]
    (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : ExactStructure C) (P : C),
    IsProjectiveGenerator E P →
    IsDualizingVariety k C →
    IsSplitAlgebra k (End P) →
    (∃ I : C, IsInjectiveCogenerator E I) ∧
    ∃ r : ℕ, Nonempty (ExactK0 E ≃+ (Fin r → ℤ))

/-- **Theorem A & Corollary B (all fields, split version).**
Over any field `k`, let `(C, E)` be an essentially small, idempotent-complete, Hom-finite
`k`-linear exact category with a projective generator `P` whose underlying additive category is
a dualizing `k`-variety. If every indecomposable projective and every indecomposable injective
of `E` has split endomorphism ring, then `E` admits an injective cogenerator `I`, the sets of
isomorphism classes of indecomposable projectives and injectives are finite of equal cardinality
`n`, and `K₀(C, E) ≅ ℤⁿ`. -/
def MainExactSplit : Prop :=
  ∀ (k : Type u) [Field k]
    (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : ExactStructure C) (P : C),
    IsProjectiveGenerator E P →
    IsDualizingVariety k C →
    (∀ Q : C, E.IsProjective Q → IsIndecomposable Q → IsSplitEnd k Q) →
    (∀ J : C, E.IsInjective J → IsIndecomposable J → IsSplitEnd k J) →
    (∃ I : C, IsInjectiveCogenerator E I) ∧
    ∃ n : ℕ,
      Finite (IndClasses E.IsProjective) ∧
      Finite (IndClasses E.IsInjective) ∧
      Nat.card (IndClasses E.IsProjective) = n ∧
      Nat.card (IndClasses E.IsInjective) = n ∧
      Nonempty (ExactK0 E ≃+ (Fin n → ℤ))

/-- **Theorem A & Corollary B (all algebraically closed fields, arbitrary characteristic).** -/
def MainExactAlgClosed : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : ExactStructure C) (P : C),
    IsProjectiveGenerator E P →
    IsDualizingVariety k C →
    (∃ I : C, IsInjectiveCogenerator E I) ∧
    ∃ n : ℕ,
      Finite (IndClasses E.IsProjective) ∧
      Finite (IndClasses E.IsInjective) ∧
      Nat.card (IndClasses E.IsProjective) = n ∧
      Nat.card (IndClasses E.IsInjective) = n ∧
      Nonempty (ExactK0 E ≃+ (Fin n → ℤ))

/-- **Resolving subcategory counting (all fields, split version).**
Over any field `k`, let `Λ` be a split finite-dimensional `k`-algebra and `𝒳 ⊆ mod Λ` a
contravariantly finite resolving subcategory. If every indecomposable `Ext`-injective of `𝒳`
has split endomorphism ring, then `𝒳` has an injective cogenerator, `# ind ℐ(𝒳) = |Λ|`, and
`K₀(𝒳) ≅ ℤ^{|Λ|}`. -/
def ResolvingCountingSplit : Prop :=
  ∀ (k : Type u) [Field k]
    (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (𝒳 : ObjectProperty (RightMod Λ)),
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    IsSplitAlgebra k Λ →
    IsResolving 𝒳 →
    IsContravariantlyFinite 𝒳 →
    (∀ J : RightMod Λ, IsSubcatInjective 𝒳 J → IsIndecomposable J → IsSplitEnd k J) →
    (∃ I : RightMod Λ, IsSubcatInjective 𝒳 I ∧
      ∀ X : RightMod Λ, 𝒳 X →
        ∃ (I' : RightMod Λ) (S : ShortComplex (RightMod Λ)),
          S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = I' ∧ InAdd I I' ∧ 𝒳 S.X₃) ∧
    ∃ n : ℕ,
      Finite (SubcatIndClasses (IsSubcatProjective 𝒳)) ∧
      Finite (SubcatIndClasses (IsSubcatInjective 𝒳)) ∧
      Nat.card (SubcatIndClasses (IsSubcatProjective 𝒳)) = n ∧
      Nat.card (SubcatIndClasses (IsSubcatInjective 𝒳)) = n ∧
      Nonempty (SubcatExactK0 𝒳 ≃+ (Fin n → ℤ))

/-- **Resolving subcategory counting (all algebraically closed fields, arbitrary characteristic).** -/
def ResolvingCountingAlgClosed : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (𝒳 : ObjectProperty (RightMod Λ)),
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    IsResolving 𝒳 →
    IsContravariantlyFinite 𝒳 →
    (∃ I : RightMod Λ, IsSubcatInjective 𝒳 I ∧
      ∀ X : RightMod Λ, 𝒳 X →
        ∃ (I' : RightMod Λ) (S : ShortComplex (RightMod Λ)),
          S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = I' ∧ InAdd I I' ∧ 𝒳 S.X₃) ∧
    ∃ n : ℕ,
      Finite (SubcatIndClasses (IsSubcatProjective 𝒳)) ∧
      Finite (SubcatIndClasses (IsSubcatInjective 𝒳)) ∧
      Nat.card (SubcatIndClasses (IsSubcatProjective 𝒳)) = n ∧
      Nat.card (SubcatIndClasses (IsSubcatInjective 𝒳)) = n ∧
      Nonempty (SubcatExactK0 𝒳 ≃+ (Fin n → ℤ))

/-- **Theorem C (Auslander–Smalø equality, all fields, split version).**
Over any field `k`, let `Λ` be a finite-dimensional `k`-algebra and `𝒞 ⊆ mod Λ` a functorially
finite extension- and summand-closed subcategory. If either `ind 𝒫(𝒞)` or `ind ℐ(𝒞)` is finite
and every indecomposable `Ext`-projective and `Ext`-injective of `𝒞` has split endomorphism
ring, then both sets are finite of equal cardinality `n` and `K₀(𝒞) ≅ ℤⁿ`. -/
def AuslanderSmaloSplit : Prop :=
  ∀ (k : Type u) [Field k]
    (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (𝒞 : ObjectProperty (RightMod Λ)),
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    IsExtensionSummandClosed 𝒞 →
    IsFunctoriallyFinite 𝒞 →
    (Finite (SubcatIndClasses (IsSubcatProjective 𝒞)) ∨
      Finite (SubcatIndClasses (IsSubcatInjective 𝒞))) →
    (∀ Q : RightMod Λ, IsSubcatProjective 𝒞 Q → IsIndecomposable Q → IsSplitEnd k Q) →
    (∀ J : RightMod Λ, IsSubcatInjective 𝒞 J → IsIndecomposable J → IsSplitEnd k J) →
    ∃ n : ℕ,
      Finite (SubcatIndClasses (IsSubcatProjective 𝒞)) ∧
      Finite (SubcatIndClasses (IsSubcatInjective 𝒞)) ∧
      Nat.card (SubcatIndClasses (IsSubcatProjective 𝒞)) = n ∧
      Nat.card (SubcatIndClasses (IsSubcatInjective 𝒞)) = n ∧
      Nonempty (SubcatExactK0 𝒞 ≃+ (Fin n → ℤ))

/-- **Theorem C (Auslander–Smalø equality, all algebraically closed fields, arbitrary char).** -/
def AuslanderSmaloAlgClosed : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (𝒞 : ObjectProperty (RightMod Λ)),
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    IsExtensionSummandClosed 𝒞 →
    IsFunctoriallyFinite 𝒞 →
    (Finite (SubcatIndClasses (IsSubcatProjective 𝒞)) ∨
      Finite (SubcatIndClasses (IsSubcatInjective 𝒞))) →
    ∃ n : ℕ,
      Finite (SubcatIndClasses (IsSubcatProjective 𝒞)) ∧
      Finite (SubcatIndClasses (IsSubcatInjective 𝒞)) ∧
      Nat.card (SubcatIndClasses (IsSubcatProjective 𝒞)) = n ∧
      Nat.card (SubcatIndClasses (IsSubcatInjective 𝒞)) = n ∧
      Nonempty (SubcatExactK0 𝒞 ≃+ (Fin n → ℤ))

/-- **Theorem 2.4 (Equivalent characterizations of dualizing `k`-varieties over every field).** -/
def DualizingCharacterizations : Prop :=
  ∀ (k : Type u) [Field k]
    (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : ExactStructure C) (P : C),
    IsProjectiveGenerator E P →
    let c1 : Prop := IsDualizingVariety k C
    let c2 : Prop := ∃ (Γ : Type u) (_ : Ring Γ) (_ : Algebra k Γ) (_ : Module.Finite k Γ)
      (𝒞 : ObjectProperty (RightMod Γ)),
      IsExtensionSummandClosed 𝒞 ∧ IsFunctoriallyFinite 𝒞 ∧ HasExactLinearEquiv k E Γ 𝒞
    let c3 : Prop := HasWeakKernels C ∧ E.EnoughInjectives
    let c4 : Prop := ∃ (T : C) (d : ℕ), 1 ≤ d ∧
      ∀ X : C, ∃ Y : C, Nonempty (Retract X Y) ∧ HasAdmissibleFiltration E T d Y
    let c5 : Prop := IsContravariantlyFinite (MoritaImage P)
    let c5' : Prop := IsFunctoriallyFinite (MoritaImage P)
    let c6 : Prop := ∀ S : RightMod (End P), Simple S →
      ∃ (U : RightMod (End P)) (f : U ⟶ S), IsRightApproximation (MoritaImage P) f
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c4 ↔ c5) ∧ (c5 ↔ c5') ∧ (c5' ↔ c6)

/-- **Theorem 5.1 (All-characteristic Bimodule Trace Theorem over every field).**
Let `k` be any field, `Γ` a split finite-dimensional `k`-algebra, `B` a finite-dimensional
biprojective `Γ`-bimodule (central over `k`), and `ε : B → Γ` a bimodule homomorphism whose
left and right contractions `ε ⊗ 1_B` and `1_B ⊗ ε : B ⊗_Γ B → B` are stably invertible modulo
projective bimodules. Then the induced endomorphisms `- ⊗_Γ B` on `K₀^sp(proj Γ)` and
`B ⊗_Γ -` on `K₀^sp(proj Γᵒᵖ)` have equal integer traces. -/
def BimoduleTraceTheorem : Prop :=
  ∀ (k : Type u) [Field k]
    (Γ : Type u) [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ),
    letI := IsNoetherianRing.of_finite k Γ
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    IsSplitAlgebra k Γ →
    (letI := BalancedTensor.leftModule k Γ B B
     letI := BalancedTensor.rightModule k Γ B B
     ∃ (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B),
      (∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y) ∧
      (∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x) ∧
      IsStablyIso k Γ εL ∧ IsStablyIso k Γ εR) →
    ∃ (Φr : PropSplitK0 (isRightProj Γ) →ₗ[ℤ] PropSplitK0 (isRightProj Γ))
      (Φl : PropSplitK0 (isLeftProj Γ) →ₗ[ℤ] PropSplitK0 (isLeftProj Γ)),
      Module.Free ℤ (PropSplitK0 (isRightProj Γ)) ∧
      Module.Finite ℤ (PropSplitK0 (isRightProj Γ)) ∧
      Module.Free ℤ (PropSplitK0 (isLeftProj Γ)) ∧
      Module.Finite ℤ (PropSplitK0 (isLeftProj Γ)) ∧
      (∀ (P : RightMod Γ) (hP : isRightProj Γ P), ∃ (PB : RightMod Γ) (hPB : isRightProj Γ PB),
        (letI : Module k P.obj := Module.compHom P.obj (algebraMap k Γᵐᵒᵖ)
         letI := BalancedTensor.rightModule k Γ P.obj B
         Nonempty (PB.obj ≅ ModuleCat.of Γᵐᵒᵖ (BalancedTensor k Γ P.obj B))) ∧
        Φr (PropSplitK0.of P hP) = PropSplitK0.of PB hPB) ∧
      (∀ (Q : LeftMod Γ) (hQ : isLeftProj Γ Q), ∃ (BQ : LeftMod Γ) (hBQ : isLeftProj Γ BQ),
        (letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
         letI := BalancedTensor.leftModule k Γ B Q.obj
         Nonempty (BQ.obj ≅ ModuleCat.of Γ (BalancedTensor k Γ B Q.obj))) ∧
        Φl (PropSplitK0.of Q hQ) = PropSplitK0.of BQ hBQ) ∧
      LinearMap.trace ℤ (PropSplitK0 (isRightProj Γ)) Φr =
        LinearMap.trace ℤ (PropSplitK0 (isLeftProj Γ)) Φl

end ExactCategoriesProjectiveInjective.Statement
