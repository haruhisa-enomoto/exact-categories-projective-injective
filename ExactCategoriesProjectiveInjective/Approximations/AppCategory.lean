module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.HopkinsLevitzki
public import ExactCategoriesProjectiveInjective.Modules.RadicalAndCover
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.Algebra.Category.FGModuleCat.Approximation.Special
public import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.ThreeByThree
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal

/-!
# Proposition 3.1: The exact category `App(𝒳)` of special right approximations

This file constructs:
1. Functoriality `mapExt1` of Yoneda `Ext¹` for conflation-exact additive functors between
   Quillen exact categories, including compatibility with pushout, pullback, and Baer sum.
2. For a contravariantly finite resolving subcategory `𝒳 ⊆ RightMod Λ` (where `Λ` is a
   finite-dimensional `k`-algebra), the exact category `AppCat 𝒳` of special right approximations
   (realized as the extension-closed full subcategory of `ShortComplex (RightMod Λ)` consisting of
   short exact sequences `0 → K → U → M → 0` with `U ∈ 𝒳` and `K ∈ 𝒳^{⊥_{>0}}`).
3. **Proposition 3.1**: `AppCat 𝒳` is a `k`-linear exact category; the kernel, source, and target
   functors `appKer`, `appSrc`, `appTgt` are exact `k`-linear; and the target functor
   `appTgt : AppCat 𝒳 ⥤ RightMod Λ` is full, essentially surjective, and induces bijections on
   `Ext¹` for every pair of objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.ExactStructure
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Approximations

universe u v w

/-! ### 1. Functoriality of Yoneda `Ext¹` for conflation-exact additive functors -/

section MapExt1

variable {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
variable {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ]
variable {E_A : TauCeti.ExactStructure 𝒜} {E_B : TauCeti.ExactStructure ℬ}

/-- Push a Yoneda extension along a conflation-exact additive functor. -/
def mapExtension (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} (e : E_A.Extension Z X) : E_B.Extension (F.obj Z) (F.obj X) where
  obj := F.obj e.obj
  f := F.map e.f
  g := F.map e.g
  zero := by rw [← F.map_comp, e.zero, F.map_zero]
  conflation := hF e.shortComplex e.conflation

/-- Functoriality of Yoneda `Ext¹` for a conflation-exact additive functor `F : 𝒜 ⥤ ℬ`. -/
noncomputable def mapExt1 (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} : E_A.Ext1 Z X → E_B.Ext1 (F.obj Z) (F.obj X) :=
  Ext1.lift (fun e => Ext1.mk (mapExtension F hF e)) fun e₁ e₂ h => by
    obtain ⟨φ, hf, hg⟩ := (Extension.rel_def e₁ e₂).mp h
    exact (Ext1.mk_eq_mk_iff _ _).mpr ((Extension.rel_def _ _).mpr
      ⟨F.map φ, by simp [mapExtension, ← F.map_comp, hf], by simp [mapExtension, ← F.map_comp, hg]⟩)

@[simp]
theorem mapExt1_mk (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} (e : E_A.Extension Z X) :
    mapExt1 F hF (Ext1.mk e) = Ext1.mk (mapExtension F hF e) :=
  Ext1.lift_mk _ _ e

theorem mapExt1_pushout (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X X' : 𝒜} (ξ : E_A.Ext1 Z X) (v : X ⟶ X') :
    mapExt1 F hF (ξ.pushout v) = (mapExt1 F hF ξ).pushout (F.map v) := by
  induction ξ using Ext1.induction with | h e =>
  rw [Ext1.pushout_mk, mapExt1_mk, mapExt1_mk]
  have h1 : (mapExtension F hF e).f ≫ F.map (e.pushoutInl v) =
      F.map v ≫ (mapExtension F hF (e.pushout v)).f := by
    change F.map e.f ≫ F.map (e.pushoutInl v) = F.map v ≫ F.map (e.pushout v).f
    rw [← F.map_comp, ← F.map_comp, e.f_pushoutInl v]
  have h2 : F.map (e.pushoutInl v) ≫ (mapExtension F hF (e.pushout v)).g =
      (mapExtension F hF e).g ≫ 𝟙 (F.obj Z) := by
    change F.map (e.pushoutInl v) ≫ F.map (e.pushout v).g = F.map e.g ≫ 𝟙 (F.obj Z)
    rw [← F.map_comp, e.pushoutInl_pushout_g v, Category.comp_id]
  have hEq := Ext1.pushout_mk_eq_pullback_mk
    (e := mapExtension F hF e) (e' := mapExtension F hF (e.pushout v))
    (F.map (e.pushoutInl v)) h1 h2
  rw [Ext1.pullback_id] at hEq
  exact hEq.symm

theorem mapExt1_pullback (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z Z' X : 𝒜} (ξ : E_A.Ext1 Z X) (u : Z' ⟶ Z) :
    mapExt1 F hF (ξ.pullback u) = (mapExt1 F hF ξ).pullback (F.map u) := by
  induction ξ using Ext1.induction with | h e =>
  rw [Ext1.pullback_mk, mapExt1_mk, mapExt1_mk]
  have h1 : (mapExtension F hF (e.pullback u)).f ≫ F.map (e.pullbackFst u) =
      𝟙 (F.obj X) ≫ (mapExtension F hF e).f := by
    change F.map (e.pullback u).f ≫ F.map (e.pullbackFst u) = 𝟙 (F.obj X) ≫ F.map e.f
    rw [← F.map_comp, e.pullback_f_pullbackFst u, Category.id_comp]
  have h2 : F.map (e.pullbackFst u) ≫ (mapExtension F hF e).g =
      (mapExtension F hF (e.pullback u)).g ≫ F.map u := by
    change F.map (e.pullbackFst u) ≫ F.map e.g = F.map (e.pullback u).g ≫ F.map u
    rw [← F.map_comp, ← F.map_comp, e.pullbackFst_g u]
  have hEq := Ext1.pushout_mk_eq_pullback_mk
    (e := mapExtension F hF (e.pullback u)) (e' := mapExtension F hF e)
    (F.map (e.pullbackFst u)) h1 h2
  rw [Ext1.pushout_id] at hEq
  exact hEq

theorem mapExt1_zero (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} :
    mapExt1 F hF (0 : E_A.Ext1 Z X) = 0 := by
  have h0 : (0 : E_A.Ext1 Z X) = Ext1.mk (Extension.trivial E_A Z X) := rfl
  rw [h0, mapExt1_mk, Ext1.mk_eq_zero_iff_isSplitEpi]
  exact ⟨⟨F.map biprod.inr, by
    change F.map biprod.inr ≫ F.map biprod.snd = 𝟙 (F.obj Z)
    rw [← F.map_comp, biprod.inr_snd, F.map_id]⟩⟩

private noncomputable def mapBiprodIso (F : 𝒜 ⥤ ℬ) [F.Additive] (P Q : 𝒜) :
    F.obj (P ⊞ Q) ≅ F.obj P ⊞ F.obj Q where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← F.map_comp,
          biprod.inl_fst, F.map_id, Category.comp_id, biprod.inl_fst]
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← F.map_comp,
          biprod.inl_snd, F.map_zero, Category.comp_id, biprod.inl_snd]
    · apply biprod.hom_ext
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← F.map_comp,
          biprod.inr_fst, F.map_zero, Category.comp_id, biprod.inr_fst]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← F.map_comp,
          biprod.inr_snd, F.map_id, Category.comp_id, biprod.inr_snd]

theorem mapExt1_add (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} (ξ₁ ξ₂ : E_A.Ext1 Z X) :
    mapExt1 F hF (ξ₁ + ξ₂) = mapExt1 F hF ξ₁ + mapExt1 F hF ξ₂ := by
  induction ξ₁ using Ext1.induction with | h e₁ =>
  induction ξ₂ using Ext1.induction with | h e₂ =>
  rw [Ext1.add_def, mapExt1_pullback, mapExt1_pushout, Ext1.add_def,
    Ext1.biprod_mk, mapExt1_mk, mapExt1_mk, mapExt1_mk, Ext1.biprod_mk]
  let eX : F.obj (X ⊞ X) ≅ F.obj X ⊞ F.obj X := mapBiprodIso F X X
  let eZ : F.obj (Z ⊞ Z) ≅ F.obj Z ⊞ F.obj Z := mapBiprodIso F Z Z
  let eM : F.obj (e₁.obj ⊞ e₂.obj) ≅ F.obj e₁.obj ⊞ F.obj e₂.obj := mapBiprodIso F e₁.obj e₂.obj
  have h1 : (mapExtension F hF (e₁.biprod e₂)).f ≫ eM.hom =
      eX.hom ≫ ((mapExtension F hF e₁).biprod (mapExtension F hF e₂)).f := by
    change F.map (biprod.map e₁.f e₂.f) ≫ eM.hom = eX.hom ≫ biprod.map (F.map e₁.f) (F.map e₂.f)
    apply biprod.hom_ext
    · dsimp only [eX, eM, mapBiprodIso]
      rw [Category.assoc, biprod.lift_fst, ← F.map_comp, biprod.map_fst, F.map_comp,
        Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
    · dsimp only [eX, eM, mapBiprodIso]
      rw [Category.assoc, biprod.lift_snd, ← F.map_comp, biprod.map_snd, F.map_comp,
        Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
  have h2 : eM.hom ≫ ((mapExtension F hF e₁).biprod (mapExtension F hF e₂)).g =
      (mapExtension F hF (e₁.biprod e₂)).g ≫ eZ.hom := by
    change eM.hom ≫ biprod.map (F.map e₁.g) (F.map e₂.g) = F.map (biprod.map e₁.g e₂.g) ≫ eZ.hom
    apply biprod.hom_ext
    · dsimp only [eM, eZ, mapBiprodIso]
      rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, Category.assoc, biprod.lift_fst,
        ← F.map_comp, ← F.map_comp, biprod.map_fst]
    · dsimp only [eM, eZ, mapBiprodIso]
      rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, Category.assoc, biprod.lift_snd,
        ← F.map_comp, ← F.map_comp, biprod.map_snd]
  have hbip := Ext1.pushout_mk_eq_pullback_mk
    (e := mapExtension F hF (e₁.biprod e₂))
    (e' := (mapExtension F hF e₁).biprod (mapExtension F hF e₂)) eM.hom h1 h2
  have hdiag : F.map (biprod.lift (𝟙 Z) (𝟙 Z)) ≫ eZ.hom = biprod.lift (𝟙 (F.obj Z)) (𝟙 (F.obj Z)) := by
    apply biprod.hom_ext
    · dsimp only [eZ, mapBiprodIso]
      rw [Category.assoc, biprod.lift_fst, ← F.map_comp, biprod.lift_fst, F.map_id, biprod.lift_fst]
    · dsimp only [eZ, mapBiprodIso]
      rw [Category.assoc, biprod.lift_snd, ← F.map_comp, biprod.lift_snd, F.map_id, biprod.lift_snd]
  have hcodiag : eX.inv ≫ F.map (biprod.desc (𝟙 X) (𝟙 X)) = biprod.desc (𝟙 (F.obj X)) (𝟙 (F.obj X)) := by
    apply biprod.hom_ext'
    · dsimp only [eX, mapBiprodIso]
      rw [biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_desc, F.map_id, biprod.inl_desc]
    · dsimp only [eX, mapBiprodIso]
      rw [biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_desc, F.map_id, biprod.inr_desc]
  have hbip' : Ext1.mk (mapExtension F hF (e₁.biprod e₂)) =
      ((Ext1.mk ((mapExtension F hF e₁).biprod (mapExtension F hF e₂))).pullback eZ.hom).pushout eX.inv := by
    have hpush := congrArg (fun η => η.pushout eX.inv) hbip
    rw [Ext1.pushout_pushout, eX.hom_inv_id, Ext1.pushout_id] at hpush
    exact hpush
  rw [hbip', Ext1.pushout_pushout, Ext1.pushout_pullback, Ext1.pullback_pullback, hdiag, hcodiag,
    Ext1.pushout_pullback]

/-- `mapExt1` packaged as an `AddMonoidHom`. -/
noncomputable def mapExt1AddHom (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    (Z X : 𝒜) : E_A.Ext1 Z X →+ E_B.Ext1 (F.obj Z) (F.obj X) where
  toFun := mapExt1 F hF
  map_zero' := mapExt1_zero F hF
  map_add' := mapExt1_add F hF

/-- A conflation-exact additive functor is injective on `Ext¹` iff it reflects zero (split)
extensions. -/
theorem mapExt1_injective_iff (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    {Z X : 𝒜} :
    Function.Injective (mapExt1 (E_A := E_A) (E_B := E_B) F hF (Z := Z) (X := X)) ↔
      ∀ ξ : E_A.Ext1 Z X, mapExt1 F hF ξ = 0 → ξ = 0 :=
  injective_iff_map_eq_zero (mapExt1AddHom F hF Z X)

end MapExt1

/-! ### 2. The exact category `App(𝒳)` of special right approximations -/

section AppCat

open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules

/-- In `ShortComplex C` (for an abelian category `C`), a short complex of short complexes is
short exact iff its three evaluations `π₁, π₂, π₃` are short exact in `C`. -/
theorem shortComplex_shortExact_iff {C : Type*} [Category* C] [Abelian C]
    (T : ShortComplex (ShortComplex C)) :
    T.ShortExact ↔
      (T.map ShortComplex.π₁).ShortExact ∧
      (T.map ShortComplex.π₂).ShortExact ∧
      (T.map ShortComplex.π₃).ShortExact := by
  constructor
  · intro hT
    exact ⟨hT.map_of_exact ShortComplex.π₁, hT.map_of_exact ShortComplex.π₂,
      hT.map_of_exact ShortComplex.π₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have : Mono (T.map ShortComplex.π₁).f := h₁.mono_f
    have : Mono (T.map ShortComplex.π₂).f := h₂.mono_f
    have : Mono (T.map ShortComplex.π₃).f := h₃.mono_f
    have : Mono T.f.τ₁ := h₁.mono_f
    have : Mono T.f.τ₂ := h₂.mono_f
    have : Mono T.f.τ₃ := h₃.mono_f
    have : Epi T.g.τ₁ := h₁.epi_g
    have : Epi T.g.τ₂ := h₂.epi_g
    have : Epi T.g.τ₃ := h₃.epi_g
    have hMono : Mono T.f := ⟨fun {W} a b hab => by
      ext
      · exact (cancel_mono T.f.τ₁).mp (congrArg ShortComplex.Hom.τ₁ hab)
      · exact (cancel_mono T.f.τ₂).mp (congrArg ShortComplex.Hom.τ₂ hab)
      · exact (cancel_mono T.f.τ₃).mp (congrArg ShortComplex.Hom.τ₃ hab)⟩
    have hEpi : Epi T.g := ⟨fun {W} a b hab => by
      ext
      · exact (cancel_epi T.g.τ₁).mp (congrArg ShortComplex.Hom.τ₁ hab)
      · exact (cancel_epi T.g.τ₂).mp (congrArg ShortComplex.Hom.τ₂ hab)
      · exact (cancel_epi T.g.τ₃).mp (congrArg ShortComplex.Hom.τ₃ hab)⟩
    refine ShortComplex.ShortExact.mk' (T.exact_of_f_is_kernel ?_) hMono hEpi
    refine KernelFork.IsLimit.ofι _ _ (fun {W} k hk => ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm => ?_)
    · have hk1 : k.τ₁ ≫ (T.map ShortComplex.π₁).g = 0 := congrArg ShortComplex.Hom.τ₁ hk
      have hk2 : k.τ₂ ≫ (T.map ShortComplex.π₂).g = 0 := congrArg ShortComplex.Hom.τ₂ hk
      have hk3 : k.τ₃ ≫ (T.map ShortComplex.π₃).g = 0 := congrArg ShortComplex.Hom.τ₃ hk
      let l₁ := h₁.exact.lift k.τ₁ hk1
      let l₂ := h₂.exact.lift k.τ₂ hk2
      let l₃ := h₃.exact.lift k.τ₃ hk3
      have hl₁ : l₁ ≫ T.f.τ₁ = k.τ₁ := h₁.exact.lift_f k.τ₁ hk1
      have hl₂ : l₂ ≫ T.f.τ₂ = k.τ₂ := h₂.exact.lift_f k.τ₂ hk2
      have hl₃ : l₃ ≫ T.f.τ₃ = k.τ₃ := h₃.exact.lift_f k.τ₃ hk3
      refine ⟨l₁, l₂, l₃, ?_, ?_⟩
      · apply (cancel_mono T.f.τ₂).mp
        rw [Category.assoc, ← T.f.comm₁₂, ← Category.assoc, hl₁, Category.assoc, hl₂, k.comm₁₂]
      · apply (cancel_mono T.f.τ₃).mp
        rw [Category.assoc, ← T.f.comm₂₃, ← Category.assoc, hl₂, Category.assoc, hl₃, k.comm₂₃]
    · apply ShortComplex.Hom.ext
      · exact h₁.exact.lift_f _ _
      · exact h₂.exact.lift_f _ _
      · exact h₃.exact.lift_f _ _
    · apply (cancel_mono T.f).mp
      rw [hm]
      apply ShortComplex.Hom.ext
      · exact (h₁.exact.lift_f _ _).symm
      · exact (h₂.exact.lift_f _ _).symm
      · exact (h₃.exact.lift_f _ _).symm

variable {Λ : Type u} [Ring Λ] (𝒳 : ObjectProperty (RightMod Λ))

/-- Bridge `Statement.IsResolving 𝒳` to TauCeti's `ObjectProperty.IsARResolving 𝒳`. -/
theorem isARResolving_of_statement (hRes : Statement.IsResolving 𝒳) :
    𝒳.IsARResolving := by
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  refine {
    exists_epi := fun X => by
      obtain ⟨p⟩ := EnoughProjectives.presentation X
      exact ⟨p.p, p.f, hRes.2.1 p.p p.projective, p.epi⟩
    prop_X₁_of_shortExact := fun hS h₂ h₃ => hRes.2.2 _ hS h₂ h₃ }

/-- Bridge `Statement.IsContravariantlyFinite 𝒳` to TauCeti's `𝒳.IsContravariantlyFinite`. -/
theorem isContravariantlyFinite_of_statement
    (hCF : Statement.IsContravariantlyFinite 𝒳) :
    𝒳.IsContravariantlyFinite := by
  rw [ObjectProperty.isContravariantlyFinite_iff]
  intro M
  obtain ⟨U, f, hU, hfac⟩ := hCF M
  exact ⟨U, f, ObjectProperty.isRightApproximation_iff.mpr ⟨hU, fun {U'} hU' g => hfac U' hU' g⟩⟩

variable [IsArtinianRing Λᵐᵒᵖ]

/-- Canonical `HasExt.{u}` instance on `RightMod Λ` from enough projectives. -/
local instance rightModHasExt : HasExt.{u} (RightMod Λ) :=
  hasExt_of_enoughProjectives _

/-- The positive right Ext orthogonal `𝒴 = 𝒳^{⊥_{>0}}` in `RightMod Λ`. -/
abbrev rightOrth : ObjectProperty (RightMod Λ) :=
  𝒳.positiveExtRightOrthogonal.{u}

/-- The object property on `ShortComplex (RightMod Λ)` cutting out `App(𝒳)`:
short exact sequences `0 → K → U → M → 0` with `U ∈ 𝒳` and `K ∈ 𝒴 = 𝒳^{⊥_{>0}}`. -/
def appProp : ObjectProperty (ShortComplex (RightMod Λ)) :=
  fun S => S.ShortExact ∧ 𝒳 S.X₂ ∧ rightOrth 𝒳 S.X₁

/-- The category `App(𝒳)` of special right `𝒳`-approximations. -/
abbrev AppCat : Type (u + 1) :=
  (appProp 𝒳).FullSubcategory

/-- `appProp 𝒳` is closed under extensions in `ShortComplex (RightMod Λ)`. -/
theorem appProp_isExtensionClosed (hRes : Statement.IsResolving 𝒳) :
    (ExactStructure.abelian (ShortComplex (RightMod Λ))).IsExtensionClosed (appProp 𝒳) := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  refine ⟨fun {T} hT h₁ h₃ => ?_⟩
  rw [ExactStructure.abelian_conflation, shortComplex_shortExact_iff] at hT
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (ExactStructure.abelian (RightMod Λ)).Conflation T.X₁ :=
      (ExactStructure.abelian_conflation _).mpr h₁.1
    have h3 : (ExactStructure.abelian (RightMod Λ)).Conflation T.X₃ :=
      (ExactStructure.abelian_conflation _).mpr h₃.1
    have hc1 : (ExactStructure.abelian (RightMod Λ)).Conflation (T.map ShortComplex.π₁) :=
      (ExactStructure.abelian_conflation _).mpr hT.1
    have hc2 : (ExactStructure.abelian (RightMod Λ)).Conflation (T.map ShortComplex.π₂) :=
      (ExactStructure.abelian_conflation _).mpr hT.2.1
    have hc3 : (ExactStructure.abelian (RightMod Λ)).Conflation (T.map ShortComplex.π₃) :=
      (ExactStructure.abelian_conflation _).mpr hT.2.2
    exact (ExactStructure.abelian_conflation _).mp
      ((ExactStructure.abelian (RightMod Λ)).conflation_X₂_of_conflation_X₁_of_conflation_X₃
        hc1 hc2 hc3 h1 h3)
  · exact 𝒳.prop_X₂_of_shortExact (S := T.map ShortComplex.π₂) hT.2.1 h₁.2.1 h₃.2.1
  · exact (rightOrth 𝒳).prop_X₂_of_shortExact (S := T.map ShortComplex.π₁) hT.1 h₁.2.2 h₃.2.2

theorem appProp_containsZero (hRes : Statement.IsResolving 𝒳) :
    (appProp 𝒳).ContainsZero := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  let Z : ShortComplex (RightMod Λ) :=
    ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 : (0 : RightMod Λ) ⟶ 0) (by simp)
  have hZ : IsZero Z :=
    ⟨fun W => ⟨⟨⟨0⟩, fun f => by apply ShortComplex.Hom.ext <;> exact (isZero_zero _).eq_of_src _ _⟩⟩,
     fun W => ⟨⟨⟨0⟩, fun f => by apply ShortComplex.Hom.ext <;> exact (isZero_zero _).eq_of_tgt _ _⟩⟩⟩
  have hZse : Z.ShortExact := by
    have hsp : Z.Splitting :=
      { r := 0, s := 0, f_r := by simp [Z], s_g := by simp [Z], id := by simp [Z] }
    exact hsp.shortExact
  exact ⟨Z, hZ, hZse, 𝒳.prop_of_isZero (isZero_zero _), (rightOrth 𝒳).prop_of_isZero (isZero_zero _)⟩

/-- `appProp 𝒳` is closed under retracts in `ShortComplex (RightMod Λ)`. -/
theorem appProp_isStableUnderRetracts (hRes : Statement.IsResolving 𝒳) :
    (appProp 𝒳).IsStableUnderRetracts := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : (rightOrth 𝒳).IsStableUnderRetracts := inferInstance
  refine ⟨fun {S T} ret hT => ?_⟩
  let hret1 : Retract S.X₁ T.X₁ :=
    { i := ret.i.τ₁, r := ret.r.τ₁, retract := congrArg ShortComplex.Hom.τ₁ ret.retract }
  let hret2 : Retract S.X₂ T.X₂ :=
    { i := ret.i.τ₂, r := ret.r.τ₂, retract := congrArg ShortComplex.Hom.τ₂ ret.retract }
  let hret3 : Retract S.X₃ T.X₃ :=
    { i := ret.i.τ₃, r := ret.r.τ₃, retract := congrArg ShortComplex.Hom.τ₃ ret.retract }
  refine ⟨?_, 𝒳.prop_of_retract hret2 hT.2.1, (rightOrth 𝒳).prop_of_retract hret1 hT.2.2⟩
  have hTse := (shortExact_iff_fg T).mp hT.1
  obtain ⟨hTinj, hTsurj, hTexact⟩ := hTse
  rw [shortExact_iff_fg]
  refine ⟨fun a b hab => ?_, fun c => ?_, fun b hb => ?_⟩
  · have h1 : T.f.hom.hom (ret.i.τ₁.hom.hom a) = T.f.hom.hom (ret.i.τ₁.hom.hom b) := by
      have c1 : T.f.hom.hom (ret.i.τ₁.hom.hom a) = ret.i.τ₂.hom.hom (S.f.hom.hom a) :=
        congrArg (fun φ : S.X₁ ⟶ T.X₂ => φ.hom.hom a) ret.i.comm₁₂
      have c2 : T.f.hom.hom (ret.i.τ₁.hom.hom b) = ret.i.τ₂.hom.hom (S.f.hom.hom b) :=
        congrArg (fun φ : S.X₁ ⟶ T.X₂ => φ.hom.hom b) ret.i.comm₁₂
      rw [c1, c2, hab]
    have h2 := hTinj h1
    have ha : ret.r.τ₁.hom.hom (ret.i.τ₁.hom.hom a) = a := by
      simpa [hret1] using congrArg (fun φ : S.X₁ ⟶ S.X₁ => φ.hom.hom a) hret1.retract
    have hb' : ret.r.τ₁.hom.hom (ret.i.τ₁.hom.hom b) = b := by
      simpa [hret1] using congrArg (fun φ : S.X₁ ⟶ S.X₁ => φ.hom.hom b) hret1.retract
    rw [← ha, ← hb', h2]
  · obtain ⟨y, hy⟩ := hTsurj (ret.i.τ₃.hom.hom c)
    refine ⟨ret.r.τ₂.hom.hom y, ?_⟩
    have c1 : S.g.hom.hom (ret.r.τ₂.hom.hom y) = ret.r.τ₃.hom.hom (T.g.hom.hom y) :=
      congrArg (fun φ : T.X₂ ⟶ S.X₃ => φ.hom.hom y) ret.r.comm₂₃
    have hc : ret.r.τ₃.hom.hom (ret.i.τ₃.hom.hom c) = c := by
      simpa [hret3] using congrArg (fun φ : S.X₃ ⟶ S.X₃ => φ.hom.hom c) hret3.retract
    rw [c1, hy, hc]
  · have hTg : T.g.hom.hom (ret.i.τ₂.hom.hom b) = 0 := by
      have c1 : T.g.hom.hom (ret.i.τ₂.hom.hom b) = ret.i.τ₃.hom.hom (S.g.hom.hom b) :=
        congrArg (fun φ : S.X₂ ⟶ T.X₃ => φ.hom.hom b) ret.i.comm₂₃
      rw [c1, hb, map_zero]
    obtain ⟨a, ha⟩ := hTexact (ret.i.τ₂.hom.hom b) hTg
    refine ⟨ret.r.τ₁.hom.hom a, ?_⟩
    have c1 : S.f.hom.hom (ret.r.τ₁.hom.hom a) = ret.r.τ₂.hom.hom (T.f.hom.hom a) :=
      congrArg (fun φ : T.X₁ ⟶ S.X₂ => φ.hom.hom a) ret.r.comm₁₂
    have hb' : ret.r.τ₂.hom.hom (ret.i.τ₂.hom.hom b) = b := by
      simpa [hret2] using congrArg (fun φ : S.X₂ ⟶ S.X₂ => φ.hom.hom b) hret2.retract
    rw [c1, ha, hb']

/-- **Proposition 3.1**: `AppCat 𝒳` is idempotent-complete (`IsIdempotentComplete`). -/
theorem appCat_isIdempotentComplete (hRes : Statement.IsResolving 𝒳) :
    IsIdempotentComplete (AppCat 𝒳) := by
  have hRet : (appProp 𝒳).IsStableUnderRetracts := appProp_isStableUnderRetracts 𝒳 hRes
  refine ⟨fun X p hp => ?_⟩
  have hpAmb : p.hom ≫ p.hom = p.hom := congrArg (fun φ : X ⟶ X => φ.hom) hp
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom hpAmb
  have hY : appProp 𝒳 Y := hRet.of_retract ⟨i, e, hie⟩ X.property
  refine ⟨⟨Y, hY⟩, ObjectProperty.homMk i, ObjectProperty.homMk e, ?_, ?_⟩
  · apply ObjectProperty.hom_ext; exact hie
  · apply ObjectProperty.hom_ext; exact hei

/-- The inherited Quillen exact structure on `AppCat 𝒳` (Bühler Lemma 10.20). -/
noncomputable def appExactStructure (hRes : Statement.IsResolving 𝒳) :
    letI := appProp_containsZero 𝒳 hRes
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
    TauCeti.ExactStructure (AppCat 𝒳) :=
  letI := appProp_containsZero 𝒳 hRes
  letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  (ExactStructure.abelian (ShortComplex (RightMod Λ))).fullSubcategory (appProp 𝒳)
    (appProp_isExtensionClosed 𝒳 hRes)

/-- Kernel functor `App(𝒳) ⥤ RightMod Λ`, sending `(0 → K → U → M → 0) ↦ K`. -/
abbrev appKer : AppCat 𝒳 ⥤ RightMod Λ :=
  (appProp 𝒳).ι ⋙ ShortComplex.π₁

/-- Source functor `App(𝒳) ⥤ RightMod Λ`, sending `(0 → K → U → M → 0) ↦ U`. -/
abbrev appSrc : AppCat 𝒳 ⥤ RightMod Λ :=
  (appProp 𝒳).ι ⋙ ShortComplex.π₂

/-- Target functor `App(𝒳) ⥤ RightMod Λ`, sending `(0 → K → U → M → 0) ↦ M`. -/
abbrev appTgt : AppCat 𝒳 ⥤ RightMod Λ :=
  (appProp 𝒳).ι ⋙ ShortComplex.π₃

instance appKer_additive : (appKer 𝒳).Additive where
  map_add := rfl

instance appSrc_additive : (appSrc 𝒳).Additive where
  map_add := rfl

instance appTgt_additive : (appTgt 𝒳).Additive where
  map_add := rfl

theorem appTgt_exact (hRes : Statement.IsResolving 𝒳) :
    letI := appProp_containsZero 𝒳 hRes
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
    ∀ S : ShortComplex (AppCat 𝒳),
      (appExactStructure 𝒳 hRes).Conflation S →
      (ExactStructure.abelian (RightMod Λ)).Conflation (S.map (appTgt 𝒳)) := by
  let _ := appProp_containsZero 𝒳 hRes
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  intro S hS
  rw [ExactStructure.abelian_conflation]
  have hAmb : (S.map (appProp 𝒳).ι).ShortExact :=
    (ExactStructure.abelian_conflation _).mp
      ((ExactStructure.fullSubcategory_conflation_iff (appProp_isExtensionClosed 𝒳 hRes) S).mp hS)
  exact ((shortComplex_shortExact_iff _).mp hAmb).2.2

theorem appSrc_exact (hRes : Statement.IsResolving 𝒳) :
    letI := appProp_containsZero 𝒳 hRes
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
    ∀ S : ShortComplex (AppCat 𝒳),
      (appExactStructure 𝒳 hRes).Conflation S →
      (ExactStructure.abelian (RightMod Λ)).Conflation (S.map (appSrc 𝒳)) := by
  let _ := appProp_containsZero 𝒳 hRes
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  intro S hS
  rw [ExactStructure.abelian_conflation]
  have hAmb : (S.map (appProp 𝒳).ι).ShortExact :=
    (ExactStructure.abelian_conflation _).mp
      ((ExactStructure.fullSubcategory_conflation_iff (appProp_isExtensionClosed 𝒳 hRes) S).mp hS)
  exact ((shortComplex_shortExact_iff _).mp hAmb).2.1

theorem appKer_exact (hRes : Statement.IsResolving 𝒳) :
    letI := appProp_containsZero 𝒳 hRes
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
    ∀ S : ShortComplex (AppCat 𝒳),
      (appExactStructure 𝒳 hRes).Conflation S →
      (ExactStructure.abelian (RightMod Λ)).Conflation (S.map (appKer 𝒳)) := by
  let _ := appProp_containsZero 𝒳 hRes
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  intro S hS
  rw [ExactStructure.abelian_conflation]
  have hAmb : (S.map (appProp 𝒳).ι).ShortExact :=
    (ExactStructure.abelian_conflation _).mp
      ((ExactStructure.fullSubcategory_conflation_iff (appProp_isExtensionClosed 𝒳 hRes) S).mp hS)
  exact ((shortComplex_shortExact_iff _).mp hAmb).1

/-- Every special right approximation `A ∈ AppCat 𝒳` gives a right `𝒳`-approximation
`A.obj.g : A.obj.X₂ ⟶ A.obj.X₃`. -/
theorem appObj_factors_of_mem (hRes : Statement.IsResolving 𝒳) :
    ∀ (A : AppCat 𝒳) {U' : RightMod Λ}, 𝒳 U' →
      ∀ (f : U' ⟶ A.obj.X₃), ∃ h : U' ⟶ A.obj.X₂, h ≫ A.obj.g = f := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  intro A U' hU' f
  let e : (ExactStructure.abelian (RightMod Λ)).Extension A.obj.X₃ A.obj.X₁ :=
    ⟨A.obj.X₂, A.obj.f, A.obj.g, A.obj.zero, (ExactStructure.abelian_conflation _).mpr A.property.1⟩
  have hzero : (Ext1.mk e).pullback f = 0 := by
    apply Ext1.toExt_injective
    rw [Ext1.toExt_zero]
    have h1 := ObjectProperty.positiveExtRightOrthogonal_iff.mp A.property.2.2 0
    exact (ObjectProperty.extRightOrthogonal_iff.mp h1) hU' _
  exact (Ext1.mk_pullback_eq_zero_iff e f).mp hzero

/-- **Proposition 3.1 (essential surjectivity)**: every `M : RightMod Λ` admits a special right
`𝒳`-approximation in `AppCat 𝒳` with target `M`. -/
theorem appTgt_exists_obj (hRes : Statement.IsResolving 𝒳)
    (hCF : Statement.IsContravariantlyFinite 𝒳) :
    ∀ M : RightMod Λ, ∃ A : AppCat 𝒳, A.obj.X₃ = M := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  have hCF' : 𝒳.IsContravariantlyFinite := isContravariantlyFinite_of_statement 𝒳 hCF
  intro M
  obtain ⟨U, a, ha, _, hEx, hKer⟩ :=
    FGModuleCat.exists_isRightApproximation_isRightMinimal_positiveExtRightOrthogonal
      (A := Λᵐᵒᵖ) 𝒳 hCF' M
  exact ⟨⟨ShortComplex.kernelSequence a, hEx, ha.prop, hKer⟩, rfl⟩

/-- **Proposition 3.1 (fullness)**: `appTgt : AppCat 𝒳 ⥤ RightMod Λ` is full. -/
theorem appTgt_full (hRes : Statement.IsResolving 𝒳) :
    ∀ (A B : AppCat 𝒳) (f : (appTgt 𝒳).obj A ⟶ (appTgt 𝒳).obj B),
      ∃ φ : A ⟶ B, (appTgt 𝒳).map φ = f := by
  intro A B f
  have : Mono B.obj.f := B.property.1.mono_f
  obtain ⟨u, hu⟩ := appObj_factors_of_mem 𝒳 hRes B A.property.2.1 (A.obj.g ≫ f)
  have h0 : (A.obj.f ≫ u) ≫ B.obj.g = 0 := by
    rw [Category.assoc, hu, A.obj.zero_assoc, Limits.zero_comp]
  let v : A.obj.X₁ ⟶ B.obj.X₁ := B.property.1.exact.lift (A.obj.f ≫ u) h0
  have hv : v ≫ B.obj.f = A.obj.f ≫ u := B.property.1.exact.lift_f (A.obj.f ≫ u) h0
  exact ⟨ObjectProperty.homMk ⟨v, u, f, hv, hu⟩, rfl⟩

/-- **Proposition 3.1 (bijectivity on `Ext¹`)**: for every `A, B : AppCat 𝒳`,
`appTgt` induces a bijection `Ext¹_{App(𝒳)}(A, B) ≃ Ext¹_{mod Λ}(F A, F B)`. -/
theorem appTgt_mapExt1_bijective (hRes : Statement.IsResolving 𝒳) :
    letI := appProp_containsZero 𝒳 hRes
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
    letI := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
    ∀ (A B : AppCat 𝒳),
      Function.Bijective (mapExt1
        (E_A := appExactStructure 𝒳 hRes)
        (E_B := ExactStructure.abelian (RightMod Λ))
        (appTgt 𝒳) (appTgt_exact 𝒳 hRes) (Z := A) (X := B)) := by
  let _ := appProp_containsZero 𝒳 hRes
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let _ := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  intro A B
  have : Mono A.obj.f := A.property.1.mono_f
  have : Mono B.obj.f := B.property.1.mono_f
  -- First prove `pushout B.obj.g : Ext¹(A.X₂, B.X₂) → Ext¹(A.X₂, B.X₃)` is bijective,
  -- since `Ext¹(A.X₂, B.X₁) = 0` and `Ext²(A.X₂, B.X₁) = 0`.
  have hPushBij : Function.Bijective
      (fun ξ : (ExactStructure.abelian (RightMod Λ)).Ext1 A.obj.X₂ B.obj.X₂ => ξ.pushout B.obj.g) := by
    have hK1 : ∀ α : Ext.{u} A.obj.X₂ B.obj.X₁ 1, α = 0 := fun α =>
      (ObjectProperty.extRightOrthogonal_iff.mp
        (ObjectProperty.positiveExtRightOrthogonal_iff.mp B.property.2.2 0)) A.property.2.1 α
    have hK2 : ∀ α : Ext.{u} A.obj.X₂ B.obj.X₁ 2, α = 0 := fun α =>
      (ObjectProperty.extRightOrthogonal_iff.mp
        (ObjectProperty.positiveExtRightOrthogonal_iff.mp B.property.2.2 1)) A.property.2.1 α
    constructor
    · intro ξ₁ ξ₂ hEq
      have hEq' : ξ₁.pushout B.obj.g = ξ₂.pushout B.obj.g := hEq
      have hsub : (ξ₁ - ξ₂).pushout B.obj.g = 0 := by
        rw [sub_eq_add_neg, Ext1.add_pushout, Ext1.neg_pushout, hEq', add_neg_cancel]
      suffices h0 : ξ₁ - ξ₂ = 0 from sub_eq_zero.mp h0
      apply Ext1.toExt_injective
      rw [Ext1.toExt_zero]
      have hcomp : (ξ₁ - ξ₂).toExt.comp (Ext.mk₀ B.obj.g) (add_zero 1) = 0 := by
        rw [← Ext1.toExt_pushout, hsub, Ext1.toExt_zero]
      obtain ⟨α, hα⟩ := Ext.covariant_sequence_exact₂ A.obj.X₂ B.property.1 (ξ₁ - ξ₂).toExt hcomp
      rw [hK1 α, Ext.zero_comp] at hα
      exact hα.symm
    · intro η
      have hcomp : η.toExt.comp B.property.1.extClass (show 1 + 1 = 2 from rfl) = 0 := hK2 _
      obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ A.obj.X₂ B.property.1 η.toExt (show 1 + 1 = 2 from rfl) hcomp
      let ξ : (ExactStructure.abelian (RightMod Λ)).Ext1 A.obj.X₂ B.obj.X₂ :=
        (Ext1.abelianLinearEquiv ℤ A.obj.X₂ B.obj.X₂).symm β
      refine ⟨ξ, Ext1.toExt_injective ?_⟩
      rw [Ext1.toExt_pushout, Ext1.toExt_abelianLinearEquiv_symm]
      exact hβ
  constructor
  · -- Injectivity: it suffices to show `mapExt1 ξ = 0 → ξ = 0`.
    rw [mapExt1_injective_iff]
    intro ξ h0
    induction ξ using Ext1.induction with | h E =>
    rw [mapExt1_mk, Ext1.mk_eq_zero_iff_isSplitEpi] at h0
    obtain ⟨⟨s, hs⟩⟩ := h0
    let s' : A.obj.X₃ ⟶ E.obj.obj.X₃ := s
    have hs' : s' ≫ E.g.hom.τ₃ = 𝟙 A.obj.X₃ := hs
    have hE_amb : (E.shortComplex.map (appProp 𝒳).ι).ShortExact :=
      (ExactStructure.abelian_conflation _).mp
        ((ExactStructure.fullSubcategory_conflation_iff (appProp_isExtensionClosed 𝒳 hRes) _).mp E.conflation)
    have ⟨hRow1, hRow2, hRow3⟩ := (shortComplex_shortExact_iff _).mp hE_amb
    let eTop : (ExactStructure.abelian (RightMod Λ)).Extension A.obj.X₂ B.obj.X₂ :=
      ⟨E.obj.obj.X₂, E.f.hom.τ₂, E.g.hom.τ₂,
        congrArg (fun φ => φ.hom.τ₂) E.zero,
        (ExactStructure.abelian_conflation _).mpr hRow2⟩
    let eBot : (ExactStructure.abelian (RightMod Λ)).Extension A.obj.X₃ B.obj.X₃ :=
      ⟨E.obj.obj.X₃, E.f.hom.τ₃, E.g.hom.τ₃,
        congrArg (fun φ => φ.hom.τ₃) E.zero,
        (ExactStructure.abelian_conflation _).mpr hRow3⟩
    have hPush0 : (Ext1.mk eTop).pushout B.obj.g = 0 := by
      have hEq := Ext1.pushout_mk_eq_pullback_mk (e := eTop) (e' := eBot)
        E.obj.obj.g E.f.hom.comm₂₃ E.g.hom.comm₂₃.symm
      rw [hEq]
      have hBot0 : Ext1.mk eBot = 0 :=
        (Ext1.mk_eq_zero_iff_isSplitEpi eBot).mpr ⟨⟨s', hs'⟩⟩
      rw [hBot0, Ext1.zero_pullback]
    have hTop0 : Ext1.mk eTop = 0 := hPushBij.1 (by dsimp only; rw [hPush0, Ext1.zero_pushout])
    obtain ⟨⟨v, hv⟩⟩ := (Ext1.mk_eq_zero_iff_isSplitEpi eTop).mp hTop0
    have hdiff0 : (v ≫ E.obj.obj.g - A.obj.g ≫ s') ≫ E.g.hom.τ₃ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hs', Category.comp_id,
        ← E.g.hom.comm₂₃, reassoc_of% hv, sub_self]
    have : Mono ((E.shortComplex.map (appProp 𝒳).ι).map ShortComplex.π₃).f := hRow3.mono_f
    let h : A.obj.X₂ ⟶ B.obj.X₃ := hRow3.exact.lift (v ≫ E.obj.obj.g - A.obj.g ≫ s') hdiff0
    have hh : h ≫ E.f.hom.τ₃ = v ≫ E.obj.obj.g - A.obj.g ≫ s' :=
      hRow3.exact.lift_f (v ≫ E.obj.obj.g - A.obj.g ≫ s') hdiff0
    obtain ⟨u, hu⟩ := appObj_factors_of_mem 𝒳 hRes B A.property.2.1 h
    let v' : A.obj.X₂ ⟶ E.obj.obj.X₂ := v - u ≫ E.f.hom.τ₂
    have hv'_sec : v' ≫ E.g.hom.τ₂ = 𝟙 A.obj.X₂ := by
      rw [Preadditive.sub_comp, Category.assoc]
      have hzero : E.f.hom.τ₂ ≫ E.g.hom.τ₂ = 0 :=
        congrArg (fun φ => φ.hom.τ₂) E.zero
      rw [hzero, Limits.comp_zero, sub_zero]
      exact hv
    have hv'_comm : v' ≫ E.obj.obj.g = A.obj.g ≫ s' := by
      rw [Preadditive.sub_comp, Category.assoc, E.f.hom.comm₂₃, reassoc_of% hu, hh]
      abel
    have h0' : (A.obj.f ≫ v') ≫ E.obj.obj.g = 0 := by
      rw [Category.assoc, hv'_comm, A.obj.zero_assoc, Limits.zero_comp]
    have : Mono E.obj.obj.f := E.obj.property.1.mono_f
    let w : A.obj.X₁ ⟶ E.obj.obj.X₁ := E.obj.property.1.exact.lift (A.obj.f ≫ v') h0'
    have hw : w ≫ E.obj.obj.f = A.obj.f ≫ v' := E.obj.property.1.exact.lift_f (A.obj.f ≫ v') h0'
    let sec : A ⟶ E.obj := ObjectProperty.homMk ⟨w, v', s', hw, hv'_comm⟩
    have hsec : sec ≫ E.g = 𝟙 A := by
      apply ObjectProperty.hom_ext
      apply ShortComplex.Hom.ext
      · apply (cancel_mono A.obj.f).mp
        change (w ≫ E.g.hom.τ₁) ≫ A.obj.f = 𝟙 A.obj.X₁ ≫ A.obj.f
        rw [Category.assoc, E.g.hom.comm₁₂, reassoc_of% hw, hv'_sec, Category.comp_id,
          Category.id_comp]
      · exact hv'_sec
      · exact hs'
    exact (Ext1.mk_eq_zero_iff_isSplitEpi E).mpr ⟨⟨sec, hsec⟩⟩
  · -- Surjectivity: given `η : Ext¹(A.X₃, B.X₃)`, construct `E : Extension A B` mapping to `η`.
    intro η
    induction η using Ext1.induction with | h eBot =>
    let eMid := eBot.pullback A.obj.g
    obtain ⟨ξTop, hξTop⟩ := hPushBij.2 (Ext1.mk eMid)
    induction ξTop using Ext1.induction with | h eTop =>
    have hξTop' : Ext1.mk (eTop.pushout B.obj.g) = Ext1.mk eMid :=
      (Ext1.pushout_mk eTop B.obj.g).symm.trans hξTop
    have hrel : (eTop.pushout B.obj.g).Rel eMid := (Ext1.mk_eq_mk_iff _ _).mp hξTop'
    obtain ⟨ψ, hψ₁, hψ₂⟩ := (Extension.rel_def _ _).mp hrel
    let c : eTop.obj ⟶ eBot.obj := eTop.pushoutInl B.obj.g ≫ ψ ≫ eBot.pullbackFst A.obj.g
    have hc₁ : B.obj.g ≫ eBot.f = eTop.f ≫ c := by
      calc B.obj.g ≫ eBot.f
          = B.obj.g ≫ (eMid.f ≫ eBot.pullbackFst A.obj.g) := by
            rw [eBot.pullback_f_pullbackFst A.obj.g]
        _ = (B.obj.g ≫ eMid.f) ≫ eBot.pullbackFst A.obj.g := by rw [Category.assoc]
        _ = (B.obj.g ≫ ((eTop.pushout B.obj.g).f ≫ ψ)) ≫ eBot.pullbackFst A.obj.g := by
            rw [hψ₁]
        _ = ((eTop.f ≫ eTop.pushoutInl B.obj.g) ≫ ψ) ≫ eBot.pullbackFst A.obj.g := by
            rw [← Category.assoc, ← eTop.f_pushoutInl B.obj.g]
        _ = eTop.f ≫ c := by simp only [c, Category.assoc]
    have hc₂ : c ≫ eBot.g = eTop.g ≫ A.obj.g := by
      calc c ≫ eBot.g
          = eTop.pushoutInl B.obj.g ≫ ψ ≫ (eBot.pullbackFst A.obj.g ≫ eBot.g) := by
            simp only [c, Category.assoc]
        _ = eTop.pushoutInl B.obj.g ≫ (ψ ≫ eMid.g) ≫ A.obj.g := by
            rw [eBot.pullbackFst_g A.obj.g, Category.assoc]
        _ = (eTop.pushoutInl B.obj.g ≫ (eTop.pushout B.obj.g).g) ≫ A.obj.g := by
            rw [hψ₂, Category.assoc]
        _ = eTop.g ≫ A.obj.g := by rw [eTop.pushoutInl_pushout_g B.obj.g]
    have hc_epi : Epi c := by
      apply ConcreteCategory.epi_of_surjective c
      have hTopSE : eTop.shortComplex.ShortExact :=
        (ExactStructure.abelian_conflation _).mp eTop.conflation
      have hBotSE : eBot.shortComplex.ShortExact :=
        (ExactStructure.abelian_conflation _).mp eBot.conflation
      have hB_surj := (shortExact_iff_fg B.obj).mp B.property.1 |>.2.1
      have hA_surj := (shortExact_iff_fg A.obj).mp A.property.1 |>.2.1
      have hTop_surj := (shortExact_iff_fg eTop.shortComplex).mp hTopSE |>.2.1
      have hBot_ex := (shortExact_iff_fg eBot.shortComplex).mp hBotSE |>.2.2
      intro h
      obtain ⟨u, hu⟩ := hA_surj (eBot.g.hom.hom h)
      obtain ⟨w₁, hw₁⟩ := hTop_surj u
      have hdiff : eBot.g.hom.hom (h - c.hom.hom w₁) = 0 := by
        rw [map_sub]
        have hcw : eBot.g.hom.hom (c.hom.hom w₁) = A.obj.g.hom.hom (eTop.g.hom.hom w₁) :=
          congrArg (fun φ : eTop.obj ⟶ A.obj.X₃ => φ.hom.hom w₁) hc₂
        rw [hcw, hw₁, hu, sub_self]
      obtain ⟨n, hn⟩ := hBot_ex (h - c.hom.hom w₁) hdiff
      obtain ⟨v, hv⟩ := hB_surj n
      refine ⟨w₁ + eTop.f.hom.hom v, ?_⟩
      change c.hom.hom (w₁ + eTop.f.hom.hom v) = h
      rw [map_add]
      have hcf : c.hom.hom (eTop.f.hom.hom v) = eBot.f.hom.hom (B.obj.g.hom.hom v) :=
        (congrArg (fun φ : B.obj.X₂ ⟶ eBot.obj => φ.hom.hom v) hc₁).symm
      rw [hcf, hv, hn, add_sub_cancel]
    let Csc : ShortComplex (RightMod Λ) := ShortComplex.kernelSequence c
    have hCse : Csc.ShortExact := TauCeti.kernelSequence_shortExact c
    have hCX2 : 𝒳 eTop.obj :=
      𝒳.prop_X₂_of_shortExact ((ExactStructure.abelian_conflation _).mp eTop.conflation)
        B.property.2.1 A.property.2.1
    have hk1_0 : (B.obj.f ≫ eTop.f) ≫ c = 0 := by
      rw [Category.assoc, ← hc₁, B.obj.zero_assoc, Limits.zero_comp]
    let k₁ : B.obj.X₁ ⟶ kernel c := kernel.lift c (B.obj.f ≫ eTop.f) hk1_0
    have hk2_0 : (kernel.ι c ≫ eTop.g) ≫ A.obj.g = 0 := by
      rw [Category.assoc, ← hc₂, kernel.condition_assoc, Limits.zero_comp]
    let k₂ : kernel c ⟶ A.obj.X₁ := A.property.1.exact.lift (kernel.ι c ≫ eTop.g) hk2_0
    have hk1_comm : k₁ ≫ kernel.ι c = B.obj.f ≫ eTop.f := kernel.lift_ι c _ hk1_0
    have hk2_comm : k₂ ≫ A.obj.f = kernel.ι c ≫ eTop.g := A.property.1.exact.lift_f _ hk2_0
    have hk12_0 : k₁ ≫ k₂ = 0 := by
      apply (cancel_mono A.obj.f).mp
      rw [Category.assoc, hk2_comm, ← Category.assoc, hk1_comm, Category.assoc, eTop.zero,
        Limits.comp_zero, Limits.zero_comp]
    let Krow : ShortComplex (RightMod Λ) := ShortComplex.mk k₁ k₂ hk12_0
    have hKrow_se : Krow.ShortExact := by
      let D : ShortComplex (ShortComplex (RightMod Λ)) :=
        { X₁ := Krow
          X₂ := eTop.shortComplex
          X₃ := eBot.shortComplex
          f := ⟨B.obj.f, kernel.ι c, A.obj.f, hk1_comm.symm, hk2_comm.symm⟩
          g := ⟨B.obj.g, c, A.obj.g, hc₁, hc₂⟩
          zero := by
            apply ShortComplex.Hom.ext
            · exact B.obj.zero
            · exact kernel.condition c
            · exact A.obj.zero }
      have hc1 : (ExactStructure.abelian (RightMod Λ)).Conflation (D.map ShortComplex.π₁) :=
        (ExactStructure.abelian_conflation _).mpr B.property.1
      have hc2 : (ExactStructure.abelian (RightMod Λ)).Conflation (D.map ShortComplex.π₂) :=
        (ExactStructure.abelian_conflation _).mpr hCse
      have hc3 : (ExactStructure.abelian (RightMod Λ)).Conflation (D.map ShortComplex.π₃) :=
        (ExactStructure.abelian_conflation _).mpr A.property.1
      exact (ExactStructure.abelian_conflation _).mp
        ((ExactStructure.abelian (RightMod Λ)).conflation_X₁_of_conflation_X₃
          hc1 hc2 hc3 eBot.conflation eTop.conflation)
    have hCK1 : rightOrth 𝒳 (kernel c) :=
      (rightOrth 𝒳).prop_X₂_of_shortExact hKrow_se B.property.2.2 A.property.2.2
    let C : AppCat 𝒳 := ⟨Csc, hCse, hCX2, hCK1⟩
    let iBC : B ⟶ C := ObjectProperty.homMk ⟨k₁, eTop.f, eBot.f, hk1_comm, hc₁.symm⟩
    let pCA : C ⟶ A := ObjectProperty.homMk ⟨k₂, eTop.g, eBot.g, hk2_comm, hc₂.symm⟩
    have hip0 : iBC ≫ pCA = 0 := by
      apply ObjectProperty.hom_ext
      apply ShortComplex.Hom.ext
      · exact hk12_0
      · exact eTop.zero
      · exact eBot.zero
    have hE_conf : (appExactStructure 𝒳 hRes).Conflation (ShortComplex.mk iBC pCA hip0) := by
      unfold appExactStructure
      rw [ExactStructure.fullSubcategory_conflation_iff (appProp_isExtensionClosed 𝒳 hRes),
        ExactStructure.abelian_conflation, shortComplex_shortExact_iff]
      exact ⟨hKrow_se, (ExactStructure.abelian_conflation _).mp eTop.conflation,
        (ExactStructure.abelian_conflation _).mp eBot.conflation⟩
    refine ⟨Ext1.mk ⟨C, iBC, pCA, hip0, hE_conf⟩, ?_⟩
    rw [mapExt1_mk]
    exact (Ext1.mk_eq_mk_iff _ _).mpr ((Extension.rel_def _ _).mpr
      ⟨𝟙 eBot.obj, by dsimp only [mapExtension, iBC, C, Csc, appTgt]; exact Category.comp_id _,
        by dsimp only [mapExtension, pCA, C, Csc, appTgt]; exact Category.id_comp _⟩)

end AppCat

end ExactCategoriesProjectiveInjective.Approximations
