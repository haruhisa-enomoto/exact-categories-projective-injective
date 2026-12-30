module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Trace
public import ExactCategoriesProjectiveInjective.Approximations.AppCategory
public import ExactCategoriesProjectiveInjective.Approximations.RadicalLift
public import ExactCategoriesProjectiveInjective.Modules.DualityAndK0

/-!
# Section 3.3: Exact approximations and the integral projection

This file formalizes Section 3.3 of the paper:
1. `k`-linear structure on `ShortComplex` and `AppCat 𝒳`.
2. **Theorem 3.6** (`exists_exact_approximation`): for a split finite-dimensional `k`-algebra `Λ`
   and a contravariantly finite resolving subcategory `𝒳 ⊆ RightMod Λ`, there exist exact
   `k`-linear endofunctors `XX, YY : RightMod Λ ⥤ RightMod Λ` fitting into a short exact sequence
   `0 → YY →[ι] XX →[α] 𝟭 (RightMod Λ) → 0` with `XX M ∈ 𝒳` and `YY M ∈ 𝒳^{⊥_{>0}}` for all `M`.
3. **Proposition 3.9**: characterization `IsSubcatInjective 𝒳 M ↔ 𝒳 M ∧ rightOrth 𝒳 M`,
   `XX(𝒴) ⊆ ℐ(𝒳)`, splitting of `α_X` for `X ∈ 𝒳` with `YY X ∈ ℐ(𝒳)`, and the injective
   cogenerator `I := XX(DΛ)` satisfying `IsSubcatInjective 𝒳 = InAdd I`.
4. **Proposition 3.10** (`exactK0_free_and_rank_formula`): `SubcatExactK0 𝒳` is a free abelian
   group of finite rank, with
   `rank K₀(𝒳) - |Λ| = tr(YY_* | K₀(mod Λ)) - tr(YY_* | K₀^sp(ℐ(𝒳)))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.ExactStructure
open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules ExactCategoriesProjectiveInjective.Bimodule
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Approximations

universe u

/-! ### 1. `k`-linear structure on `ShortComplex` and `AppCat 𝒳`, and Theorem 3.6 -/

section LinearAppCat

variable {k : Type u} [Field k]

/-- Pointwise `k`-linear structure on `ShortComplex C` for any `k`-linear preadditive category `C`. -/
noncomputable instance shortComplexLinear {C : Type*} [Category* C] [Preadditive C] [Linear k C] :
    Linear k (ShortComplex C) where
  homModule S T :=
    { smul := fun c f =>
        ⟨c • f.τ₁, c • f.τ₂, c • f.τ₃,
          by rw [Linear.smul_comp, Linear.comp_smul, f.comm₁₂],
          by rw [Linear.smul_comp, Linear.comp_smul, f.comm₂₃]⟩
      one_smul := fun f => by ext <;> exact one_smul k _
      mul_smul := fun a b f => by ext <;> exact mul_smul a b _
      smul_zero := fun a => by ext <;> exact smul_zero a
      smul_add := fun a f g => by ext <;> exact smul_add a _ _
      add_smul := fun a b f => by ext <;> exact add_smul a b _
      zero_smul := fun f => by ext <;> exact zero_smul k _ }
  smul_comp := fun _ _ _ c f g => by ext <;> exact Linear.smul_comp _ _ _ c _ _
  comp_smul := fun _ _ _ f c g => by ext <;> exact Linear.comp_smul _ _ _ _ c _

variable {Λ : Type u} [Ring Λ] [Algebra k Λ] [IsArtinianRing Λᵐᵒᵖ]
variable (𝒳 : ObjectProperty (RightMod Λ))

/-- `k`-linear structure on `AppCat 𝒳` inherited from `ShortComplex (RightMod Λ)`. -/
noncomputable instance appCatLinear : Linear k (AppCat 𝒳) where
  homModule A B :=
    { smul := fun c f => ObjectProperty.homMk (c • f.hom)
      one_smul := fun f => by apply ObjectProperty.hom_ext; exact one_smul k f.hom
      mul_smul := fun a b f => by apply ObjectProperty.hom_ext; exact mul_smul a b f.hom
      smul_zero := fun a => by apply ObjectProperty.hom_ext; exact smul_zero a
      smul_add := fun a f g => by apply ObjectProperty.hom_ext; exact smul_add a f.hom g.hom
      add_smul := fun a b f => by apply ObjectProperty.hom_ext; exact add_smul a b f.hom
      zero_smul := fun f => by apply ObjectProperty.hom_ext; exact zero_smul k f.hom }
  smul_comp := fun _ _ _ c f g => by
    apply ObjectProperty.hom_ext; exact Linear.smul_comp _ _ _ c f.hom g.hom
  comp_smul := fun _ _ _ f c g => by
    apply ObjectProperty.hom_ext; exact Linear.comp_smul _ _ _ f.hom c g.hom

instance appKer_linear : (appKer 𝒳).Linear k where
  map_smul _ _ := rfl

instance appSrc_linear : (appSrc 𝒳).Linear k where
  map_smul _ _ := rfl

instance appTgt_linear : (appTgt 𝒳).Linear k where
  map_smul _ _ := rfl

end LinearAppCat

/-- Bundled exact approximation functor package from **Theorem 3.6**:
an exact `k`-linear short exact sequence of endofunctors
`0 → YY →[ι] XX →[α] 𝟭 (RightMod Λ) → 0` with `XX M ∈ 𝒳` and `YY M ∈ rightOrth 𝒳`. -/
structure ExactApproxData (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]
    [IsArtinianRing Λᵐᵒᵖ] (𝒳 : ObjectProperty (RightMod Λ)) where
  XX : RightMod Λ ⥤ RightMod Λ
  XX_add : XX.Additive
  XX_lin : XX.Linear k
  YY : RightMod Λ ⥤ RightMod Λ
  YY_add : YY.Additive
  YY_lin : YY.Linear k
  ι : YY ⟶ XX
  α : XX ⟶ 𝟭 (RightMod Λ)
  ι_α : ∀ M : RightMod Λ, ι.app M ≫ α.app M = 0
  exact_XX : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map XX).ShortExact
  exact_YY : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map YY).ShortExact
  seq_exact : ∀ M : RightMod Λ, (ShortComplex.mk (ι.app M) (α.app M) (ι_α M)).ShortExact
  XX_mem : ∀ M : RightMod Λ, 𝒳 (XX.obj M)
  YY_orth : ∀ M : RightMod Λ, rightOrth 𝒳 (YY.obj M)

attribute [instance] ExactApproxData.XX_add ExactApproxData.XX_lin
  ExactApproxData.YY_add ExactApproxData.YY_lin

/-- **Theorem 3.6**: For a split finite-dimensional `k`-algebra `Λ` and a contravariantly finite
resolving subcategory `𝒳 ⊆ RightMod Λ`, there exists an exact approximation functor package
`0 → YY →[ι] XX →[α] 𝟭 (RightMod Λ) → 0`. -/
theorem exists_exact_approximation
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (hsplit : IsSplitAlgebra k Λ)
    (𝒳 : ObjectProperty (RightMod Λ))
    (hRes : IsResolving 𝒳) (hCF : IsContravariantlyFinite 𝒳) :
    letI : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
    Nonempty (ExactApproxData k Λ 𝒳) := by
  let : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let := appProp_containsZero 𝒳 hRes
  let := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  have hId_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact →
      (ExactStructure.abelian (RightMod Λ)).Conflation (S.map (𝟭 (RightMod Λ))) :=
    fun S hS => (ExactStructure.abelian_conflation _).mpr hS
  have hEss : ∀ M : RightMod Λ, ∃ X : AppCat 𝒳, Nonempty ((appTgt 𝒳).obj X ≅ (𝟭 (RightMod Λ)).obj M) := by
    intro M
    obtain ⟨A, hA⟩ := appTgt_exists_obj 𝒳 hRes hCF M
    exact ⟨A, ⟨eqToIso hA⟩⟩
  obtain ⟨Φ, hΦ_add, hΦ_lin, hΦ_exact, ⟨β⟩⟩ :=
    exists_exact_lift (k := k) (A := Λᵐᵒᵖ) hsplit
      (appExactStructure 𝒳 hRes) (ExactStructure.abelian (RightMod Λ))
      (appTgt 𝒳) (appTgt_exact 𝒳 hRes) (appTgt_full 𝒳 hRes) (appTgt_mapExt1_bijective 𝒳 hRes)
      (𝟭 (RightMod Λ)) hId_exact hEss
  let XX : RightMod Λ ⥤ RightMod Λ := Φ ⋙ appSrc 𝒳
  let YY : RightMod Λ ⥤ RightMod Λ := Φ ⋙ appKer 𝒳
  let ι : YY ⟶ XX :=
    { app := fun M => (Φ.obj M).obj.f
      naturality := fun {M N} f => (Φ.map f).hom.comm₁₂ }
  let α : XX ⟶ 𝟭 (RightMod Λ) :=
    { app := fun M => (Φ.obj M).obj.g ≫ (β.app M).hom
      naturality := fun {M N} f => by
        change (Φ.map f).hom.τ₂ ≫ (Φ.obj N).obj.g ≫ (β.app N).hom =
          ((Φ.obj M).obj.g ≫ (β.app M).hom) ≫ f
        rw [← Category.assoc, (Φ.map f).hom.comm₂₃, Category.assoc]
        exact congrArg ((Φ.obj M).obj.g ≫ ·) (β.hom.naturality f) }
  have hια : ∀ M : RightMod Λ, ι.app M ≫ α.app M = 0 := fun M => by
    change (Φ.obj M).obj.f ≫ (Φ.obj M).obj.g ≫ (β.app M).hom = 0
    rw [← Category.assoc, (Φ.obj M).obj.zero, Limits.zero_comp]
  have hseq : ∀ M : RightMod Λ, (ShortComplex.mk (ι.app M) (α.app M) (hια M)).ShortExact := fun M => by
    let eM : (Φ.obj M).obj ≅ ShortComplex.mk (ι.app M) (α.app M) (hια M) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (β.app M)
        (by simp [ι]) (by simp [α])
    exact ShortComplex.shortExact_of_iso eM (Φ.obj M).property.1
  exact ⟨{
    XX := XX
    XX_add := inferInstance
    XX_lin := inferInstance
    YY := YY
    YY_add := inferInstance
    YY_lin := inferInstance
    ι := ι
    α := α
    ι_α := hια
    exact_XX := fun S hS =>
      (ExactStructure.abelian_conflation _).mp (appSrc_exact 𝒳 hRes (S.map Φ) (hΦ_exact S hS))
    exact_YY := fun S hS =>
      (ExactStructure.abelian_conflation _).mp (appKer_exact 𝒳 hRes (S.map Φ) (hΦ_exact S hS))
    seq_exact := hseq
    XX_mem := fun M => (Φ.obj M).property.2.1
    YY_orth := fun M => (Φ.obj M).property.2.2 }⟩

/-- For any exact approximation package `E`, each component `E.α.app M : E.XX.obj M ⟶ M` is a
right `𝒳`-approximation (in fact a special right `𝒳`-approximation since `ker(α_M) = YY(M) ∈ 𝒳^{⊥_{>0}}`). -/
theorem ExactApproxData.isRightApproximation_alpha
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [IsArtinianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)}
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳) (M : RightMod Λ) :
    Statement.IsRightApproximation 𝒳 (E.α.app M) := by
  refine ⟨E.XX_mem M, fun X hX f => ?_⟩
  let A : AppCat 𝒳 := ⟨ShortComplex.mk (E.ι.app M) (E.α.app M) (E.ι_α M),
    E.seq_exact M, E.XX_mem M, E.YY_orth M⟩
  exact appObj_factors_of_mem 𝒳 hRes A hX f

/-- **Theorem 3.6 (full, with minimality on simples)**: For a split finite-dimensional `k`-algebra
`Λ`, a contravariantly finite resolving subcategory `𝒳 ⊆ RightMod Λ`, and any complete family
`S : ι → RightMod Λ` of pairwise non-isomorphic simple right `Λ`-modules, there exists an exact
approximation functor package `E : ExactApproxData k Λ 𝒳` whose component `E.α.app (S i)` is a
minimal right `𝒳`-approximation for every `i : ι`. -/
theorem exists_exact_approximation_minimal
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (hsplit : IsSplitAlgebra k Λ)
    (𝒳 : ObjectProperty (RightMod Λ))
    (hRes : IsResolving 𝒳) (hCF : IsContravariantlyFinite 𝒳)
    {ι : Type u} (S : ι → RightMod Λ)
    (hS_simp : ∀ i : ι, Simple (S i))
    (hS_neq : ∀ {i j : ι}, i ≠ j → IsEmpty (S i ≅ S j))
    (hS_cover : ∀ M : RightMod Λ, Simple M → ∃ i : ι, Nonempty (M ≅ S i)) :
    letI : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
    ∃ E : ExactApproxData k Λ 𝒳, ∀ i : ι, TauCeti.IsRightMinimal (E.α.app (S i)) := by
  let : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : HasExt.{u} (RightMod Λ) := hasExt_of_enoughProjectives _
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  have hCF' : 𝒳.IsContravariantlyFinite := isContravariantlyFinite_of_statement 𝒳 hCF
  let := appProp_containsZero 𝒳 hRes
  let := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderIsomorphisms
  let := (appProp_isExtensionClosed 𝒳 hRes).isClosedUnderBinaryProducts
  have hMinData : ∀ i : ι, ∃ A : AppCat 𝒳, A.obj.X₃ = S i ∧ TauCeti.IsRightMinimal A.obj.g := by
    intro i
    obtain ⟨U, a, ha, hmin, hEx, hKer⟩ :=
      FGModuleCat.exists_isRightApproximation_isRightMinimal_positiveExtRightOrthogonal
        (A := Λᵐᵒᵖ) 𝒳 hCF' (S i)
    exact ⟨⟨ShortComplex.kernelSequence a, hEx, ha.prop, hKer⟩, rfl, hmin⟩
  choose Stilde hStilde_tgt hStilde_min using hMinData
  let ψ : ∀ i : ι, (appTgt 𝒳).obj (Stilde i) ≅ (𝟭 (RightMod Λ)).obj (S i) :=
    fun i => eqToIso (hStilde_tgt i)
  have hId_exact : ∀ T : ShortComplex (RightMod Λ), T.ShortExact →
      (ExactStructure.abelian (RightMod Λ)).Conflation (T.map (𝟭 (RightMod Λ))) :=
    fun T hT => (ExactStructure.abelian_conflation _).mpr hT
  obtain ⟨Φ, hΦ_add, hΦ_lin, β, hΦ_exact, hΦ_presc⟩ :=
    exists_exact_lift_prescribed (k := k) (A := Λᵐᵒᵖ) hsplit
      (appExactStructure 𝒳 hRes) (ExactStructure.abelian (RightMod Λ))
      (appTgt 𝒳) (appTgt_exact 𝒳 hRes) (appTgt_full 𝒳 hRes) (appTgt_mapExt1_bijective 𝒳 hRes)
      (𝟭 (RightMod Λ)) hId_exact S hS_simp hS_neq hS_cover Stilde ψ
  let XX : RightMod Λ ⥤ RightMod Λ := Φ ⋙ appSrc 𝒳
  let YY : RightMod Λ ⥤ RightMod Λ := Φ ⋙ appKer 𝒳
  let ι_nat : YY ⟶ XX :=
    { app := fun M => (Φ.obj M).obj.f
      naturality := fun {M N} f => (Φ.map f).hom.comm₁₂ }
  let α : XX ⟶ 𝟭 (RightMod Λ) :=
    { app := fun M => (Φ.obj M).obj.g ≫ (β.app M).hom
      naturality := fun {M N} f => by
        change (Φ.map f).hom.τ₂ ≫ (Φ.obj N).obj.g ≫ (β.app N).hom =
          ((Φ.obj M).obj.g ≫ (β.app M).hom) ≫ f
        rw [← Category.assoc, (Φ.map f).hom.comm₂₃, Category.assoc]
        exact congrArg ((Φ.obj M).obj.g ≫ ·) (β.hom.naturality f) }
  have hια : ∀ M : RightMod Λ, ι_nat.app M ≫ α.app M = 0 := fun M => by
    change (Φ.obj M).obj.f ≫ (Φ.obj M).obj.g ≫ (β.app M).hom = 0
    rw [← Category.assoc, (Φ.obj M).obj.zero, Limits.zero_comp]
  have hseq : ∀ M : RightMod Λ, (ShortComplex.mk (ι_nat.app M) (α.app M) (hια M)).ShortExact := fun M => by
    let eM : (Φ.obj M).obj ≅ ShortComplex.mk (ι_nat.app M) (α.app M) (hια M) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (β.app M)
        (by simp [ι_nat]) (by simp [α])
    exact ShortComplex.shortExact_of_iso eM (Φ.obj M).property.1
  let E : ExactApproxData k Λ 𝒳 :=
    { XX := XX
      XX_add := inferInstance
      XX_lin := inferInstance
      YY := YY
      YY_add := inferInstance
      YY_lin := inferInstance
      ι := ι_nat
      α := α
      ι_α := hια
      exact_XX := fun T hT =>
        (ExactStructure.abelian_conflation _).mp (appSrc_exact 𝒳 hRes (T.map Φ) (hΦ_exact T hT))
      exact_YY := fun T hT =>
        (ExactStructure.abelian_conflation _).mp (appKer_exact 𝒳 hRes (T.map Φ) (hΦ_exact T hT))
      seq_exact := hseq
      XX_mem := fun M => (Φ.obj M).property.2.1
      YY_orth := fun M => (Φ.obj M).property.2.2 }
  refine ⟨E, fun i => ?_⟩
  obtain ⟨hEq, hβ_eq⟩ := hΦ_presc i
  let eX : (Φ.obj (S i)).obj.X₂ ≅ (Stilde i).obj.X₂ := (appSrc 𝒳).mapIso (eqToIso hEq)
  have hcomm : eX.inv ≫ (Φ.obj (S i)).obj.g =
      (Stilde i).obj.g ≫ (appTgt 𝒳).map (eqToHom hEq.symm) :=
    (eqToHom hEq.symm : Stilde i ⟶ Φ.obj (S i)).hom.comm₂₃
  have hα_eq : E.α.app (S i) = eX.hom ≫ (Stilde i).obj.g ≫ (ψ i).hom := by
    change (Φ.obj (S i)).obj.g ≫ (β.app (S i)).hom = _
    rw [← Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, hβ_eq]
  rw [hα_eq]
  have hmin1 : TauCeti.IsRightMinimal ((Stilde i).obj.g ≫ (ψ i).hom) := by
    refine TauCeti.IsRightMinimal.mk fun a ha => (hStilde_min i).isIso a ?_
    exact (cancel_mono (ψ i).hom).mp (by simpa [Category.assoc] using ha)
  exact hmin1.iso_comp eX.hom

/-! ### 2. Proposition 3.9: Relative injectives and the injective cogenerator `I = XX(DΛ)` -/

section Proposition39

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
variable {𝒳 : ObjectProperty (RightMod Λ)}

/-- **Proposition 3.9 (preliminary)**: For a resolving subcategory `𝒳 ⊆ mod Λ`, an object `M` is
relatively injective in `𝒳` iff `M ∈ 𝒳 ∩ 𝒳^{⊥_{>0}}`. -/
theorem isSubcatInjective_iff_mem_and_rightOrth [IsArtinianRing Λᵐᵒᵖ]
    (hRes : IsResolving 𝒳) (M : RightMod Λ) :
    IsSubcatInjective 𝒳 M ↔ 𝒳 M ∧ rightOrth 𝒳 M := by
  let : HasExt.{u} (RightMod Λ) := hasExt_of_enoughProjectives _
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  constructor
  · intro ⟨hM, hInj⟩
    refine ⟨hM, ?_⟩
    rw [rightOrth, ← ObjectProperty.extRightOrthogonal_one_eq_positiveExtRightOrthogonal (P := 𝒳)]
    rw [ObjectProperty.extRightOrthogonal_iff]
    intro X hX α
    let ξ : (ExactStructure.abelian (RightMod Λ)).Ext1 X M :=
      (Ext1.abelianLinearEquiv ℤ X M).symm α
    have hξ0 : ξ = 0 := by
      induction ξ using Ext1.induction with | h e =>
      rw [Ext1.mk_eq_zero_iff_isSplitMono]
      have hSE : e.shortComplex.ShortExact :=
        (ExactStructure.abelian_conflation _).mp e.conflation
      have hE : 𝒳 e.obj := 𝒳.prop_X₂_of_shortExact hSE hM hX
      obtain ⟨r, hr⟩ := hInj e.shortComplex hSE hM hE hX (𝟙 M)
      exact ⟨⟨r, hr⟩⟩
    have h1 : α = ξ.toExt := (Ext1.toExt_abelianLinearEquiv_symm ℤ α).symm
    rw [h1, hξ0, Ext1.toExt_zero]
  · intro ⟨hM, hOrth⟩
    refine ⟨hM, fun S hS h₁ _ h₃ f => ?_⟩
    let e : (ExactStructure.abelian (RightMod Λ)).Extension S.X₃ S.X₁ :=
      ⟨S.X₂, S.f, S.g, S.zero, (ExactStructure.abelian_conflation _).mpr hS⟩
    have h0 : (Ext1.mk e).pushout f = 0 := by
      apply Ext1.toExt_injective
      rw [Ext1.toExt_zero]
      have h1 := ObjectProperty.positiveExtRightOrthogonal_iff.mp hOrth 0
      exact (ObjectProperty.extRightOrthogonal_iff.mp h1) h₃ _
    exact (Ext1.mk_pushout_eq_zero_iff e f).mp h0

/-- Closure of `IsSubcatInjective 𝒳` under isomorphisms, zero, biproducts, and retracts. -/
theorem isSubcatInjective_closedUnderIso (hRes : IsResolving 𝒳) :
    (IsSubcatInjective 𝒳).IsClosedUnderIsomorphisms := by
  refine ⟨fun {X Y} e ⟨hX, hInj⟩ => ⟨hRes.1.1.of_iso e hX, fun S hS h₁ h₂ h₃ f => ?_⟩⟩
  obtain ⟨g, hg⟩ := hInj S hS h₁ h₂ h₃ (f ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

theorem isSubcatInjective_zero (hRes : IsResolving 𝒳) :
    IsSubcatInjective 𝒳 0 := by
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  exact ⟨𝒳.prop_of_isZero (isZero_zero _), fun _ _ _ _ _ _ => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩⟩

theorem isSubcatInjective_biprod (hRes : IsResolving 𝒳) {A B : RightMod Λ}
    (hA : IsSubcatInjective 𝒳 A) (hB : IsSubcatInjective 𝒳 B) :
    IsSubcatInjective 𝒳 (A ⊞ B) := by
  let Sbp : ShortComplex (RightMod Λ) :=
    ShortComplex.mk (biprod.inl (X := A) (Y := B)) (biprod.snd (X := A) (Y := B)) biprod.inl_snd
  have hSbp : Sbp.ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
        id := biprod.total }
  have hAB : 𝒳 (A ⊞ B) := hRes.1.2.2.1.prop_X₂_of_shortExact hSbp hA.1 hB.1
  refine ⟨hAB, fun S hS h₁ h₂ h₃ f => ?_⟩
  obtain ⟨g₁, hg₁⟩ := hA.2 S hS h₁ h₂ h₃ (f ≫ biprod.fst)
  obtain ⟨g₂, hg₂⟩ := hB.2 S hS h₁ h₂ h₃ (f ≫ biprod.snd)
  refine ⟨biprod.lift g₁ g₂, ?_⟩
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, hg₁]
  · rw [Category.assoc, biprod.lift_snd, hg₂]

theorem isSubcatInjective_retract (hRes : IsResolving 𝒳) {A B : RightMod Λ}
    (r : Retract A B) (hB : IsSubcatInjective 𝒳 B) :
    IsSubcatInjective 𝒳 A := by
  refine ⟨hRes.1.2.2.2.of_retract r hB.1, fun S hS h₁ h₂ h₃ f => ?_⟩
  obtain ⟨g, hg⟩ := hB.2 S hS h₁ h₂ h₃ (f ≫ r.i)
  exact ⟨g ≫ r.r, by rw [← Category.assoc, hg, Category.assoc, r.retract, Category.comp_id]⟩

variable [IsArtinianRing Λᵐᵒᵖ]

omit [Module.Finite k Λ] in
/-- **Proposition 3.9(1)**: `XX` sends `𝒴 = 𝒳^{⊥_{>0}}` into `ℐ(𝒳)`. -/
theorem ExactApproxData.XX_mem_isSubcatInjective_of_rightOrth
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {Y : RightMod Λ} (hY : rightOrth 𝒳 Y) :
    IsSubcatInjective 𝒳 (E.XX.obj Y) := by
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  rw [isSubcatInjective_iff_mem_and_rightOrth hRes]
  exact ⟨E.XX_mem Y, (rightOrth 𝒳).prop_X₂_of_shortExact (E.seq_exact Y) (E.YY_orth Y) hY⟩

omit [Module.Finite k Λ] in
/-- **Proposition 3.9(2)**: For `X ∈ 𝒳`, `α_X` admits a section, `XX X ≅ X ⊞ YY X`, and
`YY X ∈ ℐ(𝒳)`. -/
theorem ExactApproxData.alpha_splits_of_mem
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {X : RightMod Λ} (hX : 𝒳 X) :
    ∃ (s : X ⟶ E.XX.obj X) (r : E.XX.obj X ⟶ E.YY.obj X),
      s ≫ E.α.app X = 𝟙 X ∧
      E.ι.app X ≫ r = 𝟙 (E.YY.obj X) ∧
      r ≫ E.ι.app X + E.α.app X ≫ s = 𝟙 (E.XX.obj X) ∧
      s ≫ r = 0 := by
  let : HasExt.{u} (RightMod Λ) := hasExt_of_enoughProjectives _
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  let e : (ExactStructure.abelian (RightMod Λ)).Extension X (E.YY.obj X) :=
    ⟨E.XX.obj X, E.ι.app X, E.α.app X, E.ι_α X,
      (ExactStructure.abelian_conflation _).mpr (E.seq_exact X)⟩
  have he0 : Ext1.mk e = 0 := by
    apply Ext1.toExt_injective
    rw [Ext1.toExt_zero]
    have h1 := ObjectProperty.positiveExtRightOrthogonal_iff.mp (E.YY_orth X) 0
    exact (ObjectProperty.extRightOrthogonal_iff.mp h1) hX _
  obtain ⟨⟨s, hs⟩⟩ := (Ext1.mk_eq_zero_iff_isSplitEpi e).mp he0
  have hs' : s ≫ E.α.app X = 𝟙 X := hs
  have hS := E.seq_exact X
  have : Mono (E.ι.app X) := hS.mono_f
  have h0 : (𝟙 (E.XX.obj X) - E.α.app X ≫ s) ≫ E.α.app X = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs']
    erw [Category.comp_id]
    exact sub_self _
  let r : E.XX.obj X ⟶ E.YY.obj X := hS.exact.lift (𝟙 (E.XX.obj X) - E.α.app X ≫ s) h0
  have hr_f : r ≫ E.ι.app X = 𝟙 (E.XX.obj X) - E.α.app X ≫ s :=
    hS.exact.lift_f (𝟙 (E.XX.obj X) - E.α.app X ≫ s) h0
  have hιr : E.ι.app X ≫ r = 𝟙 (E.YY.obj X) := by
    apply (cancel_mono (E.ι.app X)).mp
    rw [Category.assoc, hr_f, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      E.ι_α X, Limits.zero_comp, sub_zero, Category.id_comp]
  have hsr : s ≫ r = 0 := by
    apply (cancel_mono (E.ι.app X)).mp
    rw [Category.assoc, hr_f, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hs', Category.id_comp, sub_self, Limits.zero_comp]
  refine ⟨s, r, hs', hιr, ?_, hsr⟩
  rw [hr_f, sub_add_cancel]

omit [Module.Finite k Λ] in
theorem ExactApproxData.YY_mem_isSubcatInjective_of_mem
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {X : RightMod Λ} (hX : 𝒳 X) :
    IsSubcatInjective 𝒳 (E.YY.obj X) := by
  obtain ⟨_, r, _, hιr, _, _⟩ := E.alpha_splits_of_mem hRes hX
  have hYX : 𝒳 (E.YY.obj X) :=
    hRes.1.2.2.2.of_retract ⟨E.ι.app X, r, hιr⟩ (E.XX_mem X)
  exact (isSubcatInjective_iff_mem_and_rightOrth hRes (E.YY.obj X)).mpr ⟨hYX, E.YY_orth X⟩

/-- The injective cogenerator `I := XX(DΛ)` of `𝒳` from Proposition 3.9(3). -/
noncomputable abbrev ExactApproxData.injCogen (E : ExactApproxData k Λ 𝒳) : RightMod Λ :=
  E.XX.obj (DΛ k Λ)

/-- **Proposition 3.9(3a)**: `I := XX(DΛ)` is relatively injective in `𝒳`. -/
theorem ExactApproxData.injCogen_isSubcatInjective
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳) :
    IsSubcatInjective 𝒳 E.injCogen := by
  let : HasExt.{u} (RightMod Λ) := hasExt_of_enoughProjectives _
  have hOrth : rightOrth 𝒳 (DΛ k Λ) :=
    ObjectProperty.positiveExtRightOrthogonal_of_injective 𝒳 (DΛ k Λ)
  exact E.XX_mem_isSubcatInjective_of_rightOrth hRes hOrth

/-- Any additive functor preserves binary biproducts. -/
noncomputable def additiveMapBiprodIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] (P Q : C) :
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

/-- Any additive functor preserves `finPower`. -/
noncomputable def mapFinPowerIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] (X : C) : ∀ n : ℕ, F.obj (finPower X n) ≅ finPower (F.obj X) n
  | 0 => F.mapZeroObject
  | n + 1 => additiveMapBiprodIso F (finPower X n) X ≪≫
      biprod.mapIso (mapFinPowerIso F X n) (Iso.refl _)

/-- **Proposition 3.9(3b)**: Every `X ∈ 𝒳` embeds via an inflation in `𝒳` (i.e. a short exact
sequence in `𝒳`) into a finite power `finPower (E.injCogen) n`. -/
theorem ExactApproxData.exists_inflation_injCogen
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {X : RightMod Λ} (hX : 𝒳 X) :
    ∃ (n : ℕ) (S : ShortComplex (RightMod Λ)),
      S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = finPower E.injCogen n ∧ 𝒳 S.X₃ := by
  obtain ⟨n, j, hj⟩ := exists_mono_finPower_DΛ k Λ X
  obtain ⟨s, r, hs, hιr, hsum, hsr⟩ := E.alpha_splits_of_mem hRes hX
  let ePow : E.XX.obj (finPower (DΛ k Λ) n) ≅ finPower E.injCogen n :=
    mapFinPowerIso E.XX (DΛ k Λ) n
  let CokJ : ShortComplex (RightMod Λ) := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hCokJ : CokJ.ShortExact :=
    ShortComplex.ShortExact.mk' (CokJ.exact_of_g_is_cokernel (cokernelIsCokernel j)) hj inferInstance
  have hXXJ : (CokJ.map E.XX).ShortExact := E.exact_XX _ hCokJ
  let S₁ : ShortComplex (RightMod Λ) := ShortComplex.mk s r hsr
  have hS₁ : S₁.ShortExact := by
    have hsp : S₁.Splitting :=
      { r := E.α.app X
        s := E.ι.app X
        f_r := hs
        s_g := hιr
        id := by rw [add_comm]; exact hsum }
    exact hsp.shortExact
  let S₂ : ShortComplex (RightMod Λ) :=
    ShortComplex.mk (E.XX.map j ≫ ePow.hom) (ePow.inv ≫ E.XX.map (cokernel.π j)) (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← E.XX.map_comp, cokernel.condition, E.XX.map_zero])
  have hS₂ : S₂.ShortExact := by
    let e2 : CokJ.map E.XX ≅ S₂ :=
      ShortComplex.isoMk (Iso.refl _) ePow (Iso.refl _)
        (by dsimp [CokJ, S₂]; simp) (by dsimp [CokJ, S₂]; simp)
    exact ShortComplex.shortExact_of_iso e2 hXXJ
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have hExtCl : (ExactStructure.abelian (RightMod Λ)).IsExtensionClosed 𝒳 :=
    ⟨fun {S} hS h₁ h₃ =>
      𝒳.prop_X₂_of_shortExact ((ExactStructure.abelian_conflation _).mp hS) h₁ h₃⟩
  let := hExtCl.isClosedUnderBinaryProducts
  let E𝒳 := (ExactStructure.abelian (RightMod Λ)).fullSubcategory 𝒳 hExtCl
  have hX_XX : 𝒳 (E.XX.obj X) := E.XX_mem X
  have hX_YY : 𝒳 (E.YY.obj X) := (E.YY_mem_isSubcatInjective_of_mem hRes hX).1
  have hX_pow : 𝒳 (finPower E.injCogen n) := hRes.1.1.of_iso ePow (E.XX_mem _)
  have hX_cok : 𝒳 (E.XX.obj (cokernel j)) := E.XX_mem _
  let f₁ : (⟨X, hX⟩ : 𝒳.FullSubcategory) ⟶ ⟨E.XX.obj X, hX_XX⟩ := ObjectProperty.homMk s
  let f₂ : (⟨E.XX.obj X, hX_XX⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower E.injCogen n, hX_pow⟩ :=
    ObjectProperty.homMk (E.XX.map j ≫ ePow.hom)
  have hInf₁ : E𝒳.IsInflation f₁ := by
    refine (ConflationClass.isInflation_iff _ f₁).mpr
      ⟨⟨E.YY.obj X, hX_YY⟩, ObjectProperty.homMk r, by apply ObjectProperty.hom_ext; exact hsr, ?_⟩
    rw [ExactStructure.fullSubcategory_conflation_iff hExtCl, ExactStructure.abelian_conflation]
    exact hS₁
  have hInf₂ : E𝒳.IsInflation f₂ := by
    refine (ConflationClass.isInflation_iff _ f₂).mpr
      ⟨⟨E.XX.obj (cokernel j), hX_cok⟩, ObjectProperty.homMk (ePow.inv ≫ E.XX.map (cokernel.π j)),
        by apply ObjectProperty.hom_ext; exact S₂.zero, ?_⟩
    rw [ExactStructure.fullSubcategory_conflation_iff hExtCl, ExactStructure.abelian_conflation]
    exact hS₂
  have hInfComp : E𝒳.IsInflation (f₁ ≫ f₂) := E𝒳.isInflation_comp f₁ f₂ hInf₁ hInf₂
  obtain ⟨Q, q, hzero, hConf⟩ := (ConflationClass.isInflation_iff _ (f₁ ≫ f₂)).mp hInfComp
  rw [ExactStructure.fullSubcategory_conflation_iff hExtCl, ExactStructure.abelian_conflation] at hConf
  exact ⟨n, (ShortComplex.mk (f₁ ≫ f₂) q hzero).map 𝒳.ι, hConf, rfl, rfl, Q.property⟩

/-- **Proposition 3.9(3c)**: `IsSubcatInjective 𝒳 = InAdd E.injCogen`. -/
theorem ExactApproxData.isSubcatInjective_eq_inAdd_injCogen
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳) :
    IsSubcatInjective 𝒳 = InAdd E.injCogen := by
  funext J
  apply propext
  constructor
  · intro hJ
    obtain ⟨n, S, hS, h1, h2, h3⟩ := E.exists_inflation_injCogen hRes hJ.1
    have hX₁ : 𝒳 S.X₁ := h1.symm ▸ hJ.1
    have hX₂ : 𝒳 S.X₂ := hRes.1.2.2.1.prop_X₂_of_shortExact hS hX₁ h3
    obtain ⟨g, hg⟩ := hJ.2 S hS hX₁ hX₂ h3 (eqToHom h1)
    let r : Retract J (finPower E.injCogen n) :=
      { i := eqToHom h1.symm ≫ S.f ≫ eqToHom h2
        r := eqToHom h2.symm ≫ g
        retract := by
          rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, hg, eqToHom_trans, eqToHom_refl] }
    exact ⟨n, ⟨r⟩⟩
  · rintro ⟨n, ⟨r⟩⟩
    have hPow : ∀ m : ℕ, IsSubcatInjective 𝒳 (finPower E.injCogen m) := by
      intro m
      induction m with
      | zero => exact isSubcatInjective_zero hRes
      | succ m ih => exact isSubcatInjective_biprod hRes ih (E.injCogen_isSubcatInjective hRes)
    exact isSubcatInjective_retract hRes r (hPow n)

end Proposition39

/-! ### 3. Proposition 3.10: `K₀(𝒳)` is free abelian of finite rank and the trace formula -/

section Proposition310

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
variable [IsArtinianRing Λᵐᵒᵖ]
variable {𝒳 : ObjectProperty (RightMod Λ)}

/-- Cast `PropSplitK0` along an equality of object properties. -/
noncomputable def propSplitK0Cast {C : Type*} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P Q : ObjectProperty C} (h : P = Q) :
    PropSplitK0 P ≃+ PropSplitK0 Q := by
  subst h; exact AddEquiv.refl _

/-- Induced homomorphism `i : K₀(𝒳) →+ K₀(mod Λ)` from the inclusion `𝒳 ⊆ mod Λ`. -/
noncomputable def exactK0Incl (𝒳 : ObjectProperty (RightMod Λ)) :
    SubcatExactK0 𝒳 →+ SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) :=
  SubcatExactK0.lift
    (fun X _ => SubcatExactK0.of X trivial)
    (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr trivial trivial e)
    (fun _ hS _ _ _ => SubcatExactK0.of_shortExact hS trivial trivial trivial)

omit [IsArtinianRing Λᵐᵒᵖ] in
@[simp]
theorem exactK0Incl_of (X : RightMod Λ) (hX : 𝒳 X) :
    exactK0Incl 𝒳 (SubcatExactK0.of X hX) = SubcatExactK0.of X trivial := by
  unfold exactK0Incl
  exact SubcatExactK0.lift_of _ (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr trivial trivial e) _ X hX

/-- Induced homomorphism `j : K₀^sp(ℐ(𝒳)) →+ K₀(𝒳)` from the inclusion `ℐ(𝒳) ⊆ 𝒳`. -/
noncomputable def injSplitK0ToExactK0 (𝒳 : ObjectProperty (RightMod Λ)) :
    PropSplitK0 (IsSubcatInjective 𝒳) →+ SubcatExactK0 𝒳 :=
  PropSplitK0.lift
    (fun J hJ => SubcatExactK0.of J hJ.1)
    (fun hA hB ⟨e⟩ => SubcatExactK0.of_congr hA.1 hB.1 e)
    (fun _ _ hA hB hAB => SubcatExactK0.of_biprod hA.1 hB.1 hAB.1)

omit [IsArtinianRing Λᵐᵒᵖ] in
@[simp]
theorem injSplitK0ToExactK0_of (J : RightMod Λ) (hJ : IsSubcatInjective 𝒳 J) :
    injSplitK0ToExactK0 𝒳 (PropSplitK0.of J hJ) = SubcatExactK0.of J hJ.1 := by
  unfold injSplitK0ToExactK0
  exact PropSplitK0.lift_of _ (fun hA hB ⟨e⟩ => SubcatExactK0.of_congr hA.1 hB.1 e) _ J hJ

/-- Induced homomorphism `XX_* : K₀(mod Λ) →+ K₀(𝒳)`. -/
noncomputable def ExactApproxData.XX_K0 (E : ExactApproxData k Λ 𝒳) :
    SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) →+ SubcatExactK0 𝒳 :=
  SubcatExactK0.lift
    (fun M _ => SubcatExactK0.of (E.XX.obj M) (E.XX_mem M))
    (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr (E.XX_mem _) (E.XX_mem _) (E.XX.mapIso e))
    (fun S hS _ _ _ => SubcatExactK0.of_shortExact (E.exact_XX S hS) (E.XX_mem _) (E.XX_mem _) (E.XX_mem _))

omit [Module.Finite k Λ] in
@[simp]
theorem ExactApproxData.XX_K0_of (E : ExactApproxData k Λ 𝒳) (M : RightMod Λ) :
    E.XX_K0 (SubcatExactK0.of M trivial) = SubcatExactK0.of (E.XX.obj M) (E.XX_mem M) := by
  unfold ExactApproxData.XX_K0
  exact SubcatExactK0.lift_of _
    (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr (E.XX_mem _) (E.XX_mem _) (E.XX.mapIso e)) _ M trivial

/-- Induced homomorphism `(YY|_𝒳)_* : K₀(𝒳) →+ K₀^sp(ℐ(𝒳))`.
Well-defined because `YY` sends every short exact sequence in `𝒳` to a split short exact sequence
in `ℐ(𝒳)`. -/
noncomputable def ExactApproxData.YY_X_K0 (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳) :
    SubcatExactK0 𝒳 →+ PropSplitK0 (IsSubcatInjective 𝒳) :=
  SubcatExactK0.lift
    (fun X hX => PropSplitK0.of (E.YY.obj X) (E.YY_mem_isSubcatInjective_of_mem hRes hX))
    (fun hX hY ⟨e⟩ => PropSplitK0.of_congr
      (E.YY_mem_isSubcatInjective_of_mem hRes hX)
      (E.YY_mem_isSubcatInjective_of_mem hRes hY)
      (E.YY.mapIso e))
    (fun S hS h₁ h₂ h₃ => by
      have hYYS : (S.map E.YY).ShortExact := E.exact_YY S hS
      have hI₁ : IsSubcatInjective 𝒳 (E.YY.obj S.X₁) := E.YY_mem_isSubcatInjective_of_mem hRes h₁
      have hI₂ : IsSubcatInjective 𝒳 (E.YY.obj S.X₂) := E.YY_mem_isSubcatInjective_of_mem hRes h₂
      have hI₃ : IsSubcatInjective 𝒳 (E.YY.obj S.X₃) := E.YY_mem_isSubcatInjective_of_mem hRes h₃
      obtain ⟨r, hr⟩ := hI₁.2 (S.map E.YY) hYYS hI₁.1 hI₂.1 hI₃.1 (𝟙 (E.YY.obj S.X₁))
      have hsp : (S.map E.YY).Splitting :=
        ShortComplex.Splitting.ofExactOfRetraction (S.map E.YY) hYYS.exact r hr hYYS.epi_g
      let eSplit : E.YY.obj S.X₂ ≅ E.YY.obj S.X₁ ⊞ E.YY.obj S.X₃ :=
        { hom := biprod.lift hsp.r (S.map E.YY).g
          inv := biprod.desc (S.map E.YY).f hsp.s
          hom_inv_id := by rw [biprod.lift_desc]; exact hsp.id
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hsp.f_r,
                  Category.comp_id, biprod.inl_fst]; rfl
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, (S.map E.YY).zero,
                  Category.comp_id, biprod.inl_snd]
            · apply biprod.hom_ext
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, hsp.s_r,
                  Category.comp_id, biprod.inr_fst]
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hsp.s_g,
                  Category.comp_id, biprod.inr_snd]; rfl }
      have hBip : IsSubcatInjective 𝒳 (E.YY.obj S.X₁ ⊞ E.YY.obj S.X₃) :=
        isSubcatInjective_biprod hRes hI₁ hI₃
      rw [PropSplitK0.of_congr hI₂ hBip eSplit, PropSplitK0.of_biprod hI₁ hI₃ hBip])

omit [Module.Finite k Λ] in
@[simp]
theorem ExactApproxData.YY_X_K0_of (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    (X : RightMod Λ) (hX : 𝒳 X) :
    E.YY_X_K0 hRes (SubcatExactK0.of X hX) =
      PropSplitK0.of (E.YY.obj X) (E.YY_mem_isSubcatInjective_of_mem hRes hX) := by
  unfold ExactApproxData.YY_X_K0
  exact SubcatExactK0.lift_of _
    (fun hX hY ⟨e⟩ => PropSplitK0.of_congr
      (E.YY_mem_isSubcatInjective_of_mem hRes hX)
      (E.YY_mem_isSubcatInjective_of_mem hRes hY)
      (E.YY.mapIso e)) _ X hX

/-- Endomorphism `YY_*` of `K₀(mod Λ)`. -/
noncomputable def ExactApproxData.YY_modK0 (E : ExactApproxData k Λ 𝒳) :
    SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) →+
      SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) :=
  SubcatExactK0.lift
    (fun M _ => SubcatExactK0.of (E.YY.obj M) trivial)
    (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr trivial trivial (E.YY.mapIso e))
    (fun S hS _ _ _ => SubcatExactK0.of_shortExact (E.exact_YY S hS) trivial trivial trivial)

omit [Module.Finite k Λ] in
@[simp]
theorem ExactApproxData.YY_modK0_of (E : ExactApproxData k Λ 𝒳) (M : RightMod Λ) :
    E.YY_modK0 (SubcatExactK0.of M trivial) = SubcatExactK0.of (E.YY.obj M) trivial := by
  unfold ExactApproxData.YY_modK0
  exact SubcatExactK0.lift_of (fun M _ => SubcatExactK0.of (E.YY.obj M) trivial)
    (fun _ _ ⟨e⟩ => SubcatExactK0.of_congr trivial trivial (E.YY.mapIso e))
    (fun S hS _ _ _ => SubcatExactK0.of_shortExact (E.exact_YY S hS) trivial trivial trivial)
    M trivial

/-- Endomorphism `YY_*` of `K₀^sp(ℐ(𝒳))`. -/
noncomputable def ExactApproxData.YY_injSplitK0 (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳) :
    PropSplitK0 (IsSubcatInjective 𝒳) →+ PropSplitK0 (IsSubcatInjective 𝒳) :=
  PropSplitK0.lift
    (fun J hJ => PropSplitK0.of (E.YY.obj J) (E.YY_mem_isSubcatInjective_of_mem hRes hJ.1))
    (fun hA hB ⟨e⟩ => PropSplitK0.of_congr
      (E.YY_mem_isSubcatInjective_of_mem hRes hA.1)
      (E.YY_mem_isSubcatInjective_of_mem hRes hB.1)
      (E.YY.mapIso e))
    (fun A B hA hB hAB => by
      have hYA := E.YY_mem_isSubcatInjective_of_mem hRes hA.1
      have hYB := E.YY_mem_isSubcatInjective_of_mem hRes hB.1
      have hYAB := E.YY_mem_isSubcatInjective_of_mem hRes hAB.1
      have hBip := isSubcatInjective_biprod hRes hYA hYB
      rw [PropSplitK0.of_congr hYAB hBip (additiveMapBiprodIso E.YY A B),
        PropSplitK0.of_biprod hYA hYB hBip])

omit [Module.Finite k Λ] in
@[simp]
theorem ExactApproxData.YY_injSplitK0_of (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    (J : RightMod Λ) (hJ : IsSubcatInjective 𝒳 J) :
    E.YY_injSplitK0 hRes (PropSplitK0.of J hJ) =
      PropSplitK0.of (E.YY.obj J) (E.YY_mem_isSubcatInjective_of_mem hRes hJ.1) := by
  unfold ExactApproxData.YY_injSplitK0
  exact PropSplitK0.lift_of
    (fun J hJ => PropSplitK0.of (E.YY.obj J) (E.YY_mem_isSubcatInjective_of_mem hRes hJ.1))
    (fun hA hB ⟨e⟩ => PropSplitK0.of_congr
      (E.YY_mem_isSubcatInjective_of_mem hRes hA.1)
      (E.YY_mem_isSubcatInjective_of_mem hRes hB.1)
      (E.YY.mapIso e)) _ J hJ

/-- Coordinate `ℤ`-linear endomorphism of `Fin D.m → ℤ` representing `YY_*` on `K₀(mod Λ)`. -/
noncomputable def ExactApproxData.YY_modEnd (E : ExactApproxData k Λ 𝒳) (D : SplitData k Λ) :
    (Fin D.m → ℤ) →ₗ[ℤ] (Fin D.m → ℤ) :=
  (((modK0Equiv D).toAddMonoidHom.comp E.YY_modK0).comp
    (modK0Equiv D).symm.toAddMonoidHom).toIntLinearMap

/-- Coordinate `ℤ`-linear endomorphism of `Fin Idata.rank → ℤ` representing `YY_*` on
`K₀^sp(ℐ(𝒳))` via the Krull–Schmidt basis `Idata : InAddSplitK0Data E.injCogen`. -/
noncomputable def ExactApproxData.YY_injEnd (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    (Idata : InAddSplitK0Data E.injCogen) :
    (Fin Idata.rank → ℤ) →ₗ[ℤ] (Fin Idata.rank → ℤ) :=
  let eEq : PropSplitK0 (IsSubcatInjective 𝒳) ≃+ PropSplitK0 (InAdd E.injCogen) :=
    propSplitK0Cast (E.isSubcatInjective_eq_inAdd_injCogen hRes)
  let eqv : PropSplitK0 (IsSubcatInjective 𝒳) ≃+ (Fin Idata.rank → ℤ) := eEq.trans Idata.equiv
  ((eqv.toAddMonoidHom.comp (E.YY_injSplitK0 hRes)).comp
    eqv.symm.toAddMonoidHom).toIntLinearMap

/-- Explicit entry formula for `LinearMap.trace` of a `ℤ`-linear endomorphism of `Fin n → ℤ`. -/
theorem trace_fin_pi_eq_sum {n : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    LinearMap.trace ℤ (Fin n → ℤ) f = ∑ i : Fin n, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℤ (Pi.basisFun ℤ (Fin n)) f, Matrix.trace]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

/-- Trace of a block endomorphism on a product of finite free modules splits as the sum of the
two diagonal block traces. -/
theorem trace_prod_eq_add {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] (e : (M × N) →ₗ[R] (M × N)) :
    LinearMap.trace R (M × N) e =
      LinearMap.trace R M ((LinearMap.fst R M N).comp (e.comp (LinearMap.inl R M N))) +
      LinearMap.trace R N ((LinearMap.snd R M N).comp (e.comp (LinearMap.inr R M N))) := by
  have hdecomp : e =
      (e.comp (LinearMap.inl R M N)).comp (LinearMap.fst R M N) +
      (e.comp (LinearMap.inr R M N)).comp (LinearMap.snd R M N) := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    change e (x, y) = e (x, 0) + e (0, y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  conv_lhs => rw [hdecomp]
  rw [map_add, LinearMap.trace_comp_comm' (e.comp (LinearMap.inl R M N)) (LinearMap.fst R M N),
    LinearMap.trace_comp_comm' (e.comp (LinearMap.inr R M N)) (LinearMap.snd R M N)]

/-- **Proposition 3.10**: `K₀(𝒳)` is a free abelian group of finite rank `r_𝒳 := finrank ℤ K₀(𝒳)`,
so `K₀(𝒳) ≃+ (Fin r_𝒳 → ℤ)`, and its rank satisfies
`(r_𝒳 : ℤ) - (D.m : ℤ) = tr(YY_* | K₀(mod Λ)) - tr(YY_* | K₀^sp(ℐ(𝒳)))`. -/
theorem ExactApproxData.exactK0_free_and_rank_formula
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    (D : SplitData k Λ) (Idata : InAddSplitK0Data E.injCogen) :
    Nonempty (SubcatExactK0 𝒳 ≃+ (Fin (Module.finrank ℤ (SubcatExactK0 𝒳)) → ℤ)) ∧
    (Module.finrank ℤ (SubcatExactK0 𝒳) : ℤ) - (D.m : ℤ) =
      LinearMap.trace ℤ (Fin D.m → ℤ) (E.YY_modEnd D) -
      LinearMap.trace ℤ (Fin Idata.rank → ℤ) (E.YY_injEnd hRes Idata) := by
  let eEq : PropSplitK0 (IsSubcatInjective 𝒳) ≃+ PropSplitK0 (InAdd E.injCogen) :=
    propSplitK0Cast (E.isSubcatInjective_eq_inAdd_injCogen hRes)
  let eqvI : PropSplitK0 (IsSubcatInjective 𝒳) ≃+ (Fin Idata.rank → ℤ) := eEq.trans Idata.equiv
  let eqvM : SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) ≃+ (Fin D.m → ℤ) := modK0Equiv D
  let G := (Fin D.m → ℤ) × (Fin Idata.rank → ℤ)
  -- `s : K₀(𝒳) →ₗ[ℤ] G` and `r : G →ₗ[ℤ] K₀(𝒳)` with `r ∘ s = id`.
  let sAdd : SubcatExactK0 𝒳 →+ G :=
    (eqvM.toAddMonoidHom.comp (exactK0Incl 𝒳)).prod (eqvI.toAddMonoidHom.comp (E.YY_X_K0 hRes))
  let rAdd : G →+ SubcatExactK0 𝒳 :=
    ((E.XX_K0.comp eqvM.symm.toAddMonoidHom).comp (AddMonoidHom.fst _ _)) -
    (((injSplitK0ToExactK0 𝒳).comp eqvI.symm.toAddMonoidHom).comp (AddMonoidHom.snd _ _))
  let s : SubcatExactK0 𝒳 →ₗ[ℤ] G := sAdd.toIntLinearMap
  let r : G →ₗ[ℤ] SubcatExactK0 𝒳 := rAdd.toIntLinearMap
  have hrs : r.comp s = LinearMap.id := by
    suffices h : rAdd.comp sAdd = AddMonoidHom.id (SubcatExactK0 𝒳) by
      ext x; exact DFunLike.congr_fun h x
    apply SubcatExactK0.hom_ext
    intro X hX
    change E.XX_K0 (eqvM.symm (eqvM (exactK0Incl 𝒳 (SubcatExactK0.of X hX)))) -
      injSplitK0ToExactK0 𝒳 (eqvI.symm (eqvI (E.YY_X_K0 hRes (SubcatExactK0.of X hX)))) =
      SubcatExactK0.of X hX
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      exactK0Incl_of, E.XX_K0_of, E.YY_X_K0_of hRes, injSplitK0ToExactK0_of]
    have hSE := SubcatExactK0.of_shortExact (E.seq_exact X)
      (E.YY_mem_isSubcatInjective_of_mem hRes hX).1 (E.XX_mem X) hX
    change SubcatExactK0.of (E.XX.obj X) (E.XX_mem X) =
      SubcatExactK0.of (E.YY.obj X) (E.YY_mem_isSubcatInjective_of_mem hRes hX).1 +
      SubcatExactK0.of X hX at hSE
    rw [hSE]; abel
  let e : G →ₗ[ℤ] G := s.comp r
  have he_idem : IsIdempotentElem e := by
    change e.comp e = e
    dsimp only [e]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r s r, hrs, LinearMap.id_comp]
  -- `K₀(𝒳) ≃ₗ[ℤ] range e`, and submodules of finite free `ℤ`-modules are finite free.
  have hs_inj : Function.Injective s :=
    Function.LeftInverse.injective (g := r) (fun x => LinearMap.congr_fun hrs x)
  have hrange_eq : LinearMap.range e = LinearMap.range s := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range r s
    · rintro y ⟨x, rfl⟩
      refine ⟨s x, ?_⟩
      change s (r (s x)) = s x
      have hx : r (s x) = x := LinearMap.congr_fun hrs x
      rw [hx]
  let eRange : SubcatExactK0 𝒳 ≃ₗ[ℤ] LinearMap.range e :=
    (LinearEquiv.ofInjective s hs_inj).trans (LinearEquiv.ofEq _ _ hrange_eq.symm)
  have : Module.Finite ℤ (LinearMap.range e) := inferInstance
  have : Module.Free ℤ (LinearMap.range e) := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ (LinearMap.ker e) := inferInstance
  have : Module.Free ℤ (LinearMap.ker e) := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ (SubcatExactK0 𝒳) := Module.Finite.equiv eRange.symm
  have : Module.Free ℤ (SubcatExactK0 𝒳) := Module.Free.of_equiv eRange.symm
  have hFreeIso : Nonempty (SubcatExactK0 𝒳 ≃+ (Fin (Module.finrank ℤ (SubcatExactK0 𝒳)) → ℤ)) := by
    let b := Module.Free.chooseBasis ℤ (SubcatExactK0 𝒳)
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (SubcatExactK0 𝒳)) =
        Module.finrank ℤ (SubcatExactK0 𝒳) := (Module.finrank_eq_card_basis b).symm
    let bFin : Module.Basis (Fin (Module.finrank ℤ (SubcatExactK0 𝒳))) ℤ (SubcatExactK0 𝒳) :=
      b.reindex (Fintype.equivFinOfCardEq hcard)
    exact ⟨bFin.equivFun.toAddEquiv⟩
  refine ⟨hFreeIso, ?_⟩
  -- Compute `finrank ℤ (SubcatExactK0 𝒳) = finrank ℤ (range e) = trace ℤ G e`.
  have he_proj : LinearMap.IsProj (LinearMap.range e) e :=
    ⟨fun x => ⟨x, rfl⟩, fun x hx => by rcases hx with ⟨y, rfl⟩; exact LinearMap.congr_fun he_idem y⟩
  have hrank_eq : (Module.finrank ℤ (SubcatExactK0 𝒳) : ℤ) = LinearMap.trace ℤ G e := by
    rw [eRange.finrank_eq, ← he_proj.trace]
  rw [hrank_eq, trace_prod_eq_add e]
  -- Identify the two diagonal blocks of `e`:
  -- Top-left block `fst ∘ e ∘ inl = id + YY_modEnd D`.
  have hTL : (LinearMap.fst ℤ (Fin D.m → ℤ) (Fin Idata.rank → ℤ)).comp
      (e.comp (LinearMap.inl ℤ (Fin D.m → ℤ) (Fin Idata.rank → ℤ))) =
      LinearMap.id + E.YY_modEnd D := by
    apply LinearMap.ext; intro v
    have hEq : (exactK0Incl 𝒳).comp E.XX_K0 =
        AddMonoidHom.id (SubcatExactK0 ⊤) + E.YY_modK0 := by
      apply SubcatExactK0.hom_ext
      intro M _
      change exactK0Incl 𝒳 (E.XX_K0 (SubcatExactK0.of M trivial)) =
        SubcatExactK0.of M trivial + E.YY_modK0 (SubcatExactK0.of M trivial)
      rw [E.XX_K0_of, exactK0Incl_of, E.YY_modK0_of]
      have hSE := SubcatExactK0.of_shortExact (𝒞 := ⊤) (E.seq_exact M) trivial trivial trivial
      change SubcatExactK0.of (E.XX.obj M) trivial =
        SubcatExactK0.of (E.YY.obj M) trivial + SubcatExactK0.of M trivial at hSE
      rw [hSE, add_comm]
    change eqvM (exactK0Incl 𝒳 (E.XX_K0 (eqvM.symm v) -
        injSplitK0ToExactK0 𝒳 (eqvI.symm 0))) = v + eqvM (E.YY_modK0 (eqvM.symm v))
    rw [map_zero, map_zero, sub_zero]
    have hM := DFunLike.congr_fun hEq (eqvM.symm v)
    change exactK0Incl 𝒳 (E.XX_K0 (eqvM.symm v)) = eqvM.symm v + E.YY_modK0 (eqvM.symm v) at hM
    rw [hM, map_add, AddEquiv.apply_symm_apply]
  -- Bottom-right block `snd ∘ e ∘ inr = - YY_injEnd hRes Idata`.
  have hBR : (LinearMap.snd ℤ (Fin D.m → ℤ) (Fin Idata.rank → ℤ)).comp
      (e.comp (LinearMap.inr ℤ (Fin D.m → ℤ) (Fin Idata.rank → ℤ))) =
      -(E.YY_injEnd hRes Idata) := by
    apply LinearMap.ext; intro w
    have hEq : (E.YY_X_K0 hRes).comp (injSplitK0ToExactK0 𝒳) = E.YY_injSplitK0 hRes := by
      apply PropSplitK0.hom_ext
      intro J hJ
      change E.YY_X_K0 hRes (injSplitK0ToExactK0 𝒳 (PropSplitK0.of J hJ)) =
        E.YY_injSplitK0 hRes (PropSplitK0.of J hJ)
      rw [injSplitK0ToExactK0_of, E.YY_X_K0_of hRes, E.YY_injSplitK0_of hRes]
    change eqvI (E.YY_X_K0 hRes (E.XX_K0 (eqvM.symm 0) -
        injSplitK0ToExactK0 𝒳 (eqvI.symm w))) = -(eqvI (E.YY_injSplitK0 hRes (eqvI.symm w)))
    rw [map_zero, map_zero, zero_sub, map_neg, map_neg]
    congr 1
    exact congrArg eqvI (DFunLike.congr_fun hEq (eqvI.symm w))
  rw [hTL, hBR, map_add, map_neg, LinearMap.trace_id, Module.finrank_fin_fun]
  omega

end Proposition310

end ExactCategoriesProjectiveInjective.Approximations
