module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.HopkinsLevitzki
public import ExactCategoriesProjectiveInjective.Modules.RadicalAndCover
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.Biproduct
public import TauCeti.CategoryTheory.Exact.Split

/-!
# Lemmas 3.3 and 3.4: Radical exactness criterion and extension from `add(𝒟 ∪ proj A)`

This file proves:
1. **Lemma 3.3** (`isConflationExact_of_radical_sequences`): An additive functor
   `G : FGModuleCat A ⥤ 𝒜` into an exact category sends every short exact sequence to a conflation
   if it sends every radical sequence `0 → rad M → M → top M → 0` to a conflation.
2. **Additive generator extension** (`extendFromAdditiveGenerators`): Extending a `k`-linear
   functor defined on a family of additive generators (with natural comparison `β_S : F H_S ≅ Ψ`)
   to a full subcategory whose objects decompose into finite biproducts of generators.
3. **Lemma 3.4** (`extend_from_add_D_proj`, `exists_unique_natTrans_of_restrict_addDProj`):
   Extending an exact-on-`𝒟`, radical-conflation-preserving `k`-linear functor on
   `𝒞 = add(𝒟 ∪ proj A)` to an exact `k`-linear functor on all of `FGModuleCat A`, and proving
   that restriction `Nat(Φ, Φ') → Nat(Φ|_𝒞, Φ'|_𝒞)` is bijective for exact additive functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure ExactCategoriesProjectiveInjective.Modules
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Approximations

universe u v w

/-! ### 1. Submodule-quotient normal form and Lemma 3.3 -/

section Lemma33

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]

/-- The canonical short complex `0 → X → M → M ⧸ X → 0` associated to a submodule `X ≤ M`. -/
noncomputable def subQuotShortComplex [IsArtinianRing A]
    (M : FGModuleCat.{u} A) (X : Submodule A M.obj) : ShortComplex (FGModuleCat.{u} A) :=
  haveI : Module.Finite A X := finite_submodule X
  ShortComplex.mk
    (FGModuleCat.ofHom X.subtype : FGModuleCat.of A X ⟶ M)
    (FGModuleCat.ofHom X.mkQ : M ⟶ FGModuleCat.of A (M.obj ⧸ X))
    (by ext x; exact (Submodule.Quotient.mk_eq_zero X).mpr x.2)

/-- Every short exact sequence in `FGModuleCat A` is isomorphic to a canonical submodule-quotient
short complex `0 → range f → X₂ → X₂ ⧸ range f → 0`. -/
noncomputable def shortComplex_iso_subQuot [IsArtinianRing A]
    (S : ShortComplex (FGModuleCat.{u} A)) (hS : S.ShortExact) :
    S ≅ subQuotShortComplex S.X₂ (LinearMap.range S.f.hom.hom) := by
  have hEx := (shortExact_iff_fg S).mp hS
  have : Module.Finite A (LinearMap.range S.f.hom.hom) := finite_submodule _
  let e₁ : S.X₁.obj ≃ₗ[A] LinearMap.range S.f.hom.hom :=
    LinearEquiv.ofInjective S.f.hom.hom hEx.1
  have hker : LinearMap.ker S.g.hom.hom = LinearMap.range S.f.hom.hom := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hEx.2.2 x hx
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact congrArg (fun φ : S.X₁ ⟶ S.X₃ => φ.hom.hom y) S.zero
  let e₃ : (S.X₂.obj ⧸ LinearMap.range S.f.hom.hom) ≃ₗ[A] S.X₃.obj :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (S.g.hom.hom.quotKerEquivOfSurjective hEx.2.1)
  refine ShortComplex.isoMk e₁.toFGModuleCatIso (Iso.refl S.X₂) e₃.symm.toFGModuleCatIso ?_ ?_
  · ext x; rfl
  · ext x
    dsimp [subQuotShortComplex, e₃]
    have h1 : e₃.symm (S.g.hom.hom x) = (LinearMap.range S.f.hom.hom).mkQ x := by
      apply e₃.injective
      rw [e₃.apply_symm_apply]
      rfl
    exact h1.symm

/-- Helper: `Module.finrank k` of an `FGModuleCat A` object via `algebraMap k A`. -/
noncomputable def fgFinrank (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M : FGModuleCat.{u} A) : ℕ :=
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k A)
  Module.finrank k M.obj

theorem fgFinrank_radObj_lt {M : FGModuleCat.{u} A} [IsArtinianRing A] (hM : ¬ IsZero M) :
    fgFinrank k (radObj M) < fgFinrank k M :=
  finrank_radObj_lt hM

theorem fgFinrank_submodule_lt [IsArtinianRing A] {M : FGModuleCat.{u} A}
    {X : Submodule A M.obj} (hX : X < ⊤) :
    haveI : Module.Finite A X := finite_submodule X
    fgFinrank k (FGModuleCat.of A X) < fgFinrank k M := by
  have : Module.Finite A X := finite_submodule X
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k A)
  have : IsScalarTower k A M.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k A c) • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k M.obj := Module.Finite.trans A M.obj
  let Xk : Submodule k M.obj := X.restrictScalars k
  have hne : Xk ≠ ⊤ := fun htop =>
    hX.ne (top_le_iff.mp fun x _ => by
      have : x ∈ Xk := by rw [htop]; trivial
      exact this)
  exact Submodule.finrank_lt hne

/-- **Lemma 3.3**: An additive functor `G : FGModuleCat A ⥤ 𝒜` into an exact category sends every
short exact sequence to a conflation if it sends every radical sequence
`0 → rad M → M → top M → 0` to a conflation. -/
theorem isConflationExact_of_radical_sequences
    (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    (G : FGModuleCat.{u} A ⥤ 𝒜) [G.Additive]
    (hrad : ∀ M : FGModuleCat.{u} A, E.Conflation ((radShortComplex M).map G)) :
    ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map G) := by
  suffices hsub : ∀ n : ℕ, ∀ (M : FGModuleCat.{u} A), fgFinrank k M = n →
      ∀ (X : Submodule A M.obj), E.Conflation ((subQuotShortComplex M X).map G) by
    intro S hS
    have e := shortComplex_iso_subQuot S hS
    exact E.conflation_of_iso (S := (subQuotShortComplex S.X₂ (LinearMap.range S.f.hom.hom)).map G)
      (G.mapShortComplex.mapIso e).symm (hsub _ S.X₂ rfl _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro M hMn X
  have : Module.Finite A X := finite_submodule X
  by_cases hXbot : X = ⊥
  · have hsp : (subQuotShortComplex M X).Splitting := by
      have hbij : Function.Bijective X.mkQ := by
        refine ⟨?_, X.mkQ_surjective⟩
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hXbot]
      let eQ : M.obj ≃ₗ[A] (M.obj ⧸ X) := LinearEquiv.ofBijective X.mkQ hbij
      refine ⟨0, FGModuleCat.ofHom eQ.symm.toLinearMap, ?_, ?_, ?_⟩
      · ext ⟨x, hx⟩
        have hx0 : x = 0 := by rw [hXbot] at hx; exact hx
        exact Subtype.ext hx0.symm
      · ext y; exact eQ.apply_symm_apply y
      · rw [Limits.zero_comp, zero_add]
        ext m
        exact eQ.symm_apply_apply m
    exact E.conflation_of_splitting (hsp.map G)
  by_cases hXtop : X = ⊤
  · have hsp : (subQuotShortComplex M X).Splitting := by
      let r : M.obj →ₗ[A] X :=
        { toFun := fun m => ⟨m, by rw [hXtop]; trivial⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨FGModuleCat.ofHom r, 0, ?_, ?_, ?_⟩
      · ext ⟨x, hx⟩; rfl
      · rw [Limits.zero_comp]
        ext y
        induction y using Submodule.Quotient.induction_on with | H m =>
        have h0 : X.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero X).mpr (by rw [hXtop]; trivial)
        exact h0.symm
      · rw [Limits.comp_zero, add_zero]
        ext m; rfl
    exact E.conflation_of_splitting (hsp.map G)
  have hMne : ¬ IsZero M := by
    intro hM0
    apply hXbot
    rw [eq_bot_iff]
    intro x _
    have h0 : 𝟙 M = 0 := Limits.IsZero.eq_of_src hM0 _ _
    exact congrArg (fun φ : M ⟶ M => φ.hom.hom x) h0
  have hle_rad : ∀ U : Submodule A M.obj, U ≤ moduleRad M →
      E.Conflation ((subQuotShortComplex M U).map G) := by
    intro U hU
    have : Module.Finite A U := finite_submodule U
    let M' : FGModuleCat.{u} A := FGModuleCat.of A (M.obj ⧸ U)
    let q : M ⟶ M' := FGModuleCat.ofHom U.mkQ
    let incU : FGModuleCat.of A U ⟶ radObj M := FGModuleCat.ofHom (Submodule.inclusion hU)
    have hRadSeq : (ShortComplex.mk incU (radMap q) (by
        ext x; apply Subtype.ext
        exact (Submodule.Quotient.mk_eq_zero U).mpr x.2)).ShortExact :=
      rad_quotient_shortExact_of_le_rad M hU
    have hRadIso := shortComplex_iso_subQuot _ hRadSeq
    have hRadConf : E.Conflation
        ((ShortComplex.mk incU (radMap q) (by
          ext x; apply Subtype.ext
          exact (Submodule.Quotient.mk_eq_zero U).mpr x.2)).map G) :=
      E.conflation_of_iso (G.mapShortComplex.mapIso hRadIso).symm
        (ih (fgFinrank k (radObj M)) (hMn ▸ fgFinrank_radObj_lt hMne) (radObj M) rfl _)
    have hTopIso : IsIso (topMap q) := isIso_topMap_mkQ_of_le_rad M hU
    let φ : radShortComplex M ⟶ radShortComplex M' :=
      ⟨radMap q, q, topMap q, (radMap_comp_radIncl q).symm, (topProj_comp_topMap q).symm⟩
    have hGφ_iso3 : IsIso ((G.mapShortComplex.map φ).τ₃) := by
      change IsIso (G.map (topMap q))
      infer_instance
    have hsq : IsPushout (G.map (radIncl M)) (G.map (radMap q)) (G.map q) (G.map (radIncl M')) :=
      E.isPushout_of_conflation_of_isIso₃ (G.mapShortComplex.map φ) (hrad M) (hrad M')
    have hcomp := E.conflation_comp_of_isPushout hRadConf (hrad M) hsq
    have hcomp_eq : G.map incU ≫ G.map (radIncl M) =
        G.map (FGModuleCat.ofHom U.subtype : FGModuleCat.of A U ⟶ M) := by
      rw [← G.map_comp]
      rfl
    exact E.conflation_mk_of_eq hcomp hcomp_eq rfl
  let U : Submodule A M.obj := X ⊓ moduleRad M
  have : Module.Finite A U := finite_submodule U
  have hUM : E.Conflation ((subQuotShortComplex M U).map G) := hle_rad U inf_le_right
  let M' : FGModuleCat.{u} A := FGModuleCat.of A (M.obj ⧸ U)
  let qU : M ⟶ M' := FGModuleCat.ofHom U.mkQ
  let Xbar : Submodule A M'.obj := Submodule.map U.mkQ X
  have : Module.Finite A Xbar := finite_submodule Xbar
  have hdisj : Xbar ⊓ moduleRad M' = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨x, hxX, rfl⟩, hyrad⟩
    rw [← map_moduleRad_eq_of_surjective qU U.mkQ_surjective] at hyrad
    obtain ⟨r, hrRad, hrx⟩ := hyrad
    have hdiff : x - r ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (by
      rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hrx.symm)
    have hxRad : x ∈ moduleRad M := by
      have := (moduleRad M).add_mem hdiff.2 hrRad
      rwa [sub_add_cancel] at this
    exact (Submodule.Quotient.mk_eq_zero U).mpr ⟨hxX, hxRad⟩
  have hSplitMono : IsSplitMono (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M') :=
    isSplitMono_of_disjoint_rad M' hdisj
  let qMX : M ⟶ FGModuleCat.of A (M.obj ⧸ X) := FGModuleCat.ofHom X.mkQ
  have hUX : U ≤ X := inf_le_left
  let pUX : M' ⟶ FGModuleCat.of A (M.obj ⧸ X) :=
    FGModuleCat.ofHom (Submodule.liftQ U X.mkQ (by rw [Submodule.ker_mkQ]; exact hUX))
  have hqU_pUX : qU ≫ pUX = qMX := by ext m; rfl
  have hker_pUX : LinearMap.ker pUX.hom.hom = Xbar := by
    ext y
    induction y using Submodule.Quotient.induction_on with | H m =>
    constructor
    · intro hm
      have hmX : m ∈ X := (Submodule.Quotient.mk_eq_zero X).mp hm
      exact ⟨m, hmX, rfl⟩
    · rintro ⟨x, hxX, hxm⟩
      have hdiff : m - x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (by
        rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hxm.symm)
      have hmX : m ∈ X := by
        have := X.add_mem hdiff.1 hxX
        rwa [sub_add_cancel] at this
      exact (Submodule.Quotient.mk_eq_zero X).mpr hmX
  have hXbar_zero : (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M') ≫ pUX = 0 := by
    ext ⟨y, hy⟩
    have hy' : y ∈ LinearMap.ker pUX.hom.hom := by rw [hker_pUX]; exact hy
    exact LinearMap.mem_ker.mp hy'
  have hXbarSeq : (ShortComplex.mk (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M')
      pUX hXbar_zero).ShortExact := by
    rw [shortExact_iff_fg]
    refine ⟨Subtype.val_injective, fun y => ?_, fun y hy => ?_⟩
    · induction y using Submodule.Quotient.induction_on with | H m =>
      exact ⟨U.mkQ m, rfl⟩
    · exact ⟨⟨y, (SetLike.ext_iff.mp hker_pUX y).mp hy⟩, rfl⟩
  have hSplitXbar : (ShortComplex.mk (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M')
      pUX hXbar_zero).Splitting :=
    ShortComplex.Splitting.ofExactOfRetraction _ hXbarSeq.exact (retraction _) (IsSplitMono.id _)
      hXbarSeq.epi_g
  have hBotConf : E.Conflation
      ((ShortComplex.mk (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M')
        pUX hXbar_zero).map G) :=
    E.conflation_of_splitting (hSplitXbar.map G)
  let iUX : FGModuleCat.of A U ⟶ FGModuleCat.of A X := FGModuleCat.ofHom (Submodule.inclusion hUX)
  let pXXbar : FGModuleCat.of A X ⟶ FGModuleCat.of A Xbar :=
    FGModuleCat.ofHom ((U.mkQ.comp X.subtype).codRestrict Xbar fun x => ⟨x.1, x.2, rfl⟩)
  have hiUX_pXXbar : iUX ≫ pXXbar = 0 := by
    ext ⟨u, hu⟩
    exact (Submodule.Quotient.mk_eq_zero U).mpr hu
  have hUXbarSeq : (ShortComplex.mk iUX pXXbar hiUX_pXXbar).ShortExact := by
    rw [shortExact_iff_fg]
    refine ⟨fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun z : (FGModuleCat.of A X).obj => z.1) h),
      fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩, fun ⟨x, hx⟩ h0 => ?_⟩
    have hxU : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val h0)
    exact ⟨⟨x, hxU⟩, rfl⟩
  have hXlt : X < ⊤ := lt_top_iff_ne_top.mpr hXtop
  have hUXbarConf : E.Conflation ((ShortComplex.mk iUX pXXbar hiUX_pXXbar).map G) :=
    E.conflation_of_iso (G.mapShortComplex.mapIso (shortComplex_iso_subQuot _ hUXbarSeq)).symm
      (ih (fgFinrank k (FGModuleCat.of A X)) (hMn ▸ fgFinrank_submodule_lt hXlt)
        (FGModuleCat.of A X) rfl _)
  have hdef_qU : E.IsDeflation ((subQuotShortComplex M U).map G).g := E.isDeflation_g hUM
  let gXbar : G.obj (FGModuleCat.of A Xbar) ⟶ ((subQuotShortComplex M U).map G).X₃ :=
    G.map (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M')
  have : HasPullback ((subQuotShortComplex M U).map G).g gXbar :=
    E.hasPullbacks_deflations.hasPullback gXbar hdef_qU
  let W : 𝒜 := pullback ((subQuotShortComplex M U).map G).g gXbar
  let wM : W ⟶ ((subQuotShortComplex M U).map G).X₂ := pullback.fst ((subQuotShortComplex M U).map G).g gXbar
  let wX : W ⟶ G.obj (FGModuleCat.of A Xbar) := pullback.snd ((subQuotShortComplex M U).map G).g gXbar
  have hpb : IsPullback wM wX ((subQuotShortComplex M U).map G).g gXbar :=
    IsPullback.of_hasPullback ((subQuotShortComplex M U).map G).g gXbar
  have hW_vert : E.Conflation (baseChange ((subQuotShortComplex M U).map G) hpb) :=
    E.conflation_baseChange hUM hpb
  rw [baseChange_def ((subQuotShortComplex M U).map G) hpb] at hW_vert
  have hwM_0 : wM ≫ G.map qU ≫ G.map pUX = 0 := by
    rw [← Category.assoc]
    change (wM ≫ ((subQuotShortComplex M U).map G).g) ≫ G.map pUX = 0
    rw [hpb.w, Category.assoc]
    change wX ≫ G.map (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M') ≫ G.map pUX = 0
    rw [← G.map_comp, hXbar_zero, G.map_zero, Limits.comp_zero]
  have hW_row : E.Conflation (ShortComplex.mk wM (G.map qU ≫ G.map pUX) hwM_0) :=
    E.conflation_comp_of_isPullback hBotConf hUM hpb
  have hsqX : G.map (FGModuleCat.ofHom X.subtype : FGModuleCat.of A X ⟶ M) ≫
      ((subQuotShortComplex M U).map G).g = G.map pXXbar ≫ gXbar := by
    change G.map (FGModuleCat.ofHom X.subtype : FGModuleCat.of A X ⟶ M) ≫ G.map qU =
      G.map pXXbar ≫ G.map (FGModuleCat.ofHom Xbar.subtype : FGModuleCat.of A Xbar ⟶ M')
    rw [← G.map_comp, ← G.map_comp]; congr 1
  let φ : G.obj (FGModuleCat.of A X) ⟶ W := hpb.lift (G.map (FGModuleCat.ofHom X.subtype)) (G.map pXXbar) hsqX
  have hφ₁ : φ ≫ wM = G.map (FGModuleCat.ofHom X.subtype) := hpb.lift_fst _ _ _
  have hφ₂ : φ ≫ wX = G.map pXXbar := hpb.lift_snd _ _ _
  have hφ₀ : G.map iUX ≫ φ = baseChangeι ((subQuotShortComplex M U).map G) hpb := by
    apply hpb.hom_ext
    · have h1 := baseChangeι_fst ((subQuotShortComplex M U).map G) hpb
      have h2 : (G.map iUX ≫ φ) ≫ wM = G.map (FGModuleCat.ofHom U.subtype) :=
        (Category.assoc _ _ _).trans ((congrArg (G.map iUX ≫ ·) hφ₁).trans
          ((G.map_comp _ _).symm.trans (congrArg G.map (by ext x; rfl))))
      exact h2.trans h1.symm
    · have h1 := baseChangeι_snd ((subQuotShortComplex M U).map G) hpb
      have h2 : (G.map iUX ≫ φ) ≫ wX = 0 := by
        rw [Category.assoc, hφ₂, ← G.map_comp, hiUX_pXXbar, G.map_zero]
      exact h2.trans h1.symm
  let ψ : (ShortComplex.mk iUX pXXbar hiUX_pXXbar).map G ⟶
      ShortComplex.mk (baseChangeι ((subQuotShortComplex M U).map G) hpb) wX
        (baseChangeι_snd ((subQuotShortComplex M U).map G) hpb) :=
    ⟨𝟙 _, φ, 𝟙 _,
      by change 𝟙 _ ≫ baseChangeι _ hpb = G.map iUX ≫ φ; rw [Category.id_comp]; exact hφ₀.symm,
      by change φ ≫ wX = G.map pXXbar ≫ 𝟙 _; rw [Category.comp_id]; exact hφ₂⟩
  have : IsIso ψ.τ₁ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ψ.τ₃ := inferInstanceAs (IsIso (𝟙 _))
  have hφ_iso : IsIso φ := E.isIso₂_of_conflation_of_isIso₁₃ ψ hUXbarConf hW_vert
  let eW : ShortComplex.mk wM (G.map qU ≫ G.map pUX) hwM_0 ≅ (subQuotShortComplex M X).map G :=
    ShortComplex.isoMk (@asIso _ _ _ _ φ hφ_iso).symm (Iso.refl _) (Iso.refl _)
      (by
        change (@asIso _ _ _ _ φ hφ_iso).inv ≫ G.map (FGModuleCat.ofHom X.subtype) = wM ≫ 𝟙 _
        rw [Category.comp_id, ← hφ₁]
        exact Iso.inv_hom_id_assoc (@asIso _ _ _ _ φ hφ_iso) wM)
      (by
        change 𝟙 _ ≫ G.map qMX = (G.map qU ≫ G.map pUX) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, ← G.map_comp, hqU_pUX])
  exact E.conflation_of_iso eW hW_row

end Lemma33

/-! ### 2. Extending a `k`-linear functor from a family of additive generators -/

section GeneratorExtension

/-- Explicit isomorphism `F(⨁ f) ≅ ⨁ (F ∘ f)` for any additive functor `F`. -/
noncomputable def additiveMapBiproductIso
    {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {n : ℕ} (f : Fin n → C) :
    F.obj (⨁ f) ≅ ⨁ (fun i => F.obj (f i)) where
  hom := biproduct.lift fun i => F.map (biproduct.π f i)
  inv := biproduct.desc fun i => F.map (biproduct.ι f i)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    calc ∑ i : Fin n, F.map (biproduct.π f i) ≫ F.map (biproduct.ι f i)
        = ∑ i : Fin n, F.map (biproduct.π f i ≫ biproduct.ι f i) := by
          refine Finset.sum_congr rfl fun i _ => (F.map_comp _ _).symm
      _ = F.map (∑ i : Fin n, biproduct.π f i ≫ biproduct.ι f i) := (F.map_sum _ _).symm
      _ = F.map (𝟙 (⨁ f)) := by rw [biproduct.total]
      _ = 𝟙 (F.obj (⨁ f)) := F.map_id _
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, ← F.map_comp,
      Category.comp_id, biproduct.ι_π, biproduct.ι_π]
    by_cases h : i = j
    · subst h; simp [F.map_id]
    · simp [h, F.map_zero]

/-- Given a `k`-linear additive functor `H_S` on a family of generators `val : S → C` together with
natural isomorphisms `β_S s : F (H_obj s) ≅ Ψ (val s)`, extend `H_S` and `β_S` to any full
subcategory `P.FullSubcategory` whose objects decompose into finite biproducts of `val s`. -/
theorem extendFromAdditiveGenerators
    {k : Type u} [Field k]
    {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [Linear k C]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasFiniteBiproducts 𝒜] [Linear k 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasFiniteBiproducts ℬ] [Linear k ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [F.Linear k]
    (Ψ : C ⥤ ℬ) [Ψ.Additive] [Ψ.Linear k]
    {S : Type*} (val : S → C) (H_obj : S → 𝒜)
    (H_map : ∀ s t : S, (val s ⟶ val t) →ₗ[k] (H_obj s ⟶ H_obj t))
    (H_id : ∀ s : S, H_map s s (𝟙 (val s)) = 𝟙 (H_obj s))
    (H_comp : ∀ (s t r : S) (f : val s ⟶ val t) (g : val t ⟶ val r),
      H_map s r (f ≫ g) = H_map s t f ≫ H_map t r g)
    (β_S : ∀ s : S, F.obj (H_obj s) ≅ Ψ.obj (val s))
    (β_nat : ∀ (s t : S) (f : val s ⟶ val t),
      F.map (H_map s t f) ≫ (β_S t).hom = (β_S s).hom ≫ Ψ.map f)
    (P : ObjectProperty C)
    (hdecomp : ∀ M : P.FullSubcategory,
      ∃ (n : ℕ) (L : Fin n → S), Nonempty (M.obj ≅ ⨁ fun i => val (L i))) :
    ∃ (H : P.FullSubcategory ⥤ 𝒜) (_ : H.Additive) (_ : H.Linear k)
      (β : H ⋙ F ≅ P.ι ⋙ Ψ)
      (e : ∀ (s : S) (hs : P (val s)), H.obj ⟨val s, hs⟩ ≅ H_obj s),
      (∀ (s t : S) (hs : P (val s)) (ht : P (val t)) (f : val s ⟶ val t),
        H.map (ObjectProperty.homMk f : (⟨val s, hs⟩ : P.FullSubcategory) ⟶ ⟨val t, ht⟩) ≫
          (e t ht).hom = (e s hs).hom ≫ H_map s t f) ∧
      (∀ (s : S) (hs : P (val s)),
        F.map (e s hs).hom ≫ (β_S s).hom = β.hom.app ⟨val s, hs⟩) := by
  classical
  choose n L hθ using hdecomp
  let θ : ∀ M : P.FullSubcategory, M.obj ≅ ⨁ fun i => val (L M i) := fun M => Classical.choice (hθ M)
  let mat {M N : P.FullSubcategory} (f : M ⟶ N) (i : Fin (n M)) (j : Fin (n N)) :
      val (L M i) ⟶ val (L N j) :=
    biproduct.ι (fun a => val (L M a)) i ≫ (θ M).inv ≫ f.hom ≫ (θ N).hom ≫
      biproduct.π (fun b => val (L N b)) j
  let H : P.FullSubcategory ⥤ 𝒜 :=
    { obj := fun M => ⨁ fun i => H_obj (L M i)
      map := fun {M N} f => biproduct.matrix fun i j => H_map (L M i) (L N j) (mat f i j)
      map_id := fun M => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        rw [Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π, Category.comp_id]
        dsimp only [mat]
        rw [show (𝟙 M : M ⟶ M).hom = 𝟙 M.obj from rfl, Category.id_comp, (θ M).inv_hom_id_assoc,
          biproduct.ι_π, biproduct.ι_π]
        by_cases h : i = j
        · subst h; simp [H_id]
        · simp [h]
      map_comp := fun {M N K} f g => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro r
        rw [Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π, Category.assoc,
          Category.assoc, biproduct.ι_matrix_assoc]
        -- Expand via `biproduct.total` on the middle biproduct.
        have hmid : (biproduct.lift fun j => H_map (L M i) (L N j) (mat f i j)) ≫
            (biproduct.matrix fun j l => H_map (L N j) (L K l) (mat g j l)) ≫
            biproduct.π (fun l => H_obj (L K l)) r =
            ∑ j : Fin (n N), H_map (L M i) (L N j) (mat f i j) ≫
              H_map (L N j) (L K r) (mat g j r) := by
          rw [← Category.id_comp (biproduct.matrix _ ≫ _), ← biproduct.total,
            Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Category.assoc, biproduct.lift_π_assoc, biproduct.ι_matrix_assoc, biproduct.lift_π]
        rw [hmid]
        have hcomp_sum : (∑ j : Fin (n N), H_map (L M i) (L N j) (mat f i j) ≫
            H_map (L N j) (L K r) (mat g j r)) =
            H_map (L M i) (L K r) (∑ j : Fin (n N), mat f i j ≫ mat g j r) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (H_comp _ _ _ _ _).symm
        rw [hcomp_sum]
        congr 1
        dsimp only [mat]
        let fM : Fin (n M) → C := fun a => val (L M a)
        let fN : Fin (n N) → C := fun a => val (L N a)
        let fK : Fin (n K) → C := fun a => val (L K a)
        symm
        calc ∑ j : Fin (n N),
              (biproduct.ι fM i ≫ (θ M).inv ≫ f.hom ≫ (θ N).hom ≫ biproduct.π fN j) ≫
              (biproduct.ι fN j ≫ (θ N).inv ≫ g.hom ≫ (θ K).hom ≫ biproduct.π fK r)
            = biproduct.ι fM i ≫ (θ M).inv ≫ f.hom ≫ (θ N).hom ≫
                (∑ j : Fin (n N), biproduct.π fN j ≫ biproduct.ι fN j) ≫
                (θ N).inv ≫ g.hom ≫ (θ K).hom ≫ biproduct.π fK r := by
              simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          _ = biproduct.ι fM i ≫ (θ M).inv ≫ (f ≫ g).hom ≫ (θ K).hom ≫ biproduct.π fK r := by
              rw [biproduct.total, Category.id_comp, (θ N).hom_inv_id_assoc]
              change biproduct.ι fM i ≫ (θ M).inv ≫ f.hom ≫ g.hom ≫ (θ K).hom ≫ biproduct.π fK r =
                biproduct.ι fM i ≫ (θ M).inv ≫ (f.hom ≫ g.hom) ≫ (θ K).hom ≫ biproduct.π fK r
              simp only [Category.assoc] }
  have hH_add : H.Additive :=
    { map_add := fun {M N} {f g} => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        rw [Category.assoc, Category.assoc]
        dsimp only [H]
        rw [Preadditive.add_comp, Preadditive.comp_add, biproduct.ι_matrix_assoc, biproduct.lift_π,
          biproduct.ι_matrix_assoc, biproduct.lift_π, biproduct.ι_matrix_assoc, biproduct.lift_π,
          ← map_add]
        congr 1
        change biproduct.ι _ i ≫ (θ M).inv ≫ (f.hom + g.hom) ≫ (θ N).hom ≫ biproduct.π _ j =
          biproduct.ι _ i ≫ (θ M).inv ≫ f.hom ≫ (θ N).hom ≫ biproduct.π _ j +
          biproduct.ι _ i ≫ (θ M).inv ≫ g.hom ≫ (θ N).hom ≫ biproduct.π _ j
        simp only [Preadditive.add_comp, Preadditive.comp_add] }
  have hH_lin : H.Linear k :=
    { map_smul := fun {M N} f c => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        rw [Category.assoc, Category.assoc]
        dsimp only [H]
        rw [Linear.smul_comp, Linear.comp_smul, biproduct.ι_matrix_assoc, biproduct.lift_π,
          biproduct.ι_matrix_assoc, biproduct.lift_π, ← map_smul]
        congr 1
        change biproduct.ι _ i ≫ (θ M).inv ≫ (c • f.hom) ≫ (θ N).hom ≫ biproduct.π _ j =
          c • (biproduct.ι _ i ≫ (θ M).inv ≫ f.hom ≫ (θ N).hom ≫ biproduct.π _ j)
        simp only [Linear.smul_comp, Linear.comp_smul] }
  -- Natural isomorphism `β : H ⋙ F ≅ P.ι ⋙ Ψ`.
  let β_app (M : P.FullSubcategory) : F.obj (H.obj M) ≅ Ψ.obj M.obj :=
    (additiveMapBiproductIso F (fun i => H_obj (L M i))) ≪≫
    (biproduct.mapIso fun i => β_S (L M i)) ≪≫
    (additiveMapBiproductIso Ψ (fun i => val (L M i))).symm ≪≫
    (Ψ.mapIso (θ M)).symm
  have hβ_nat : ∀ {M N : P.FullSubcategory} (f : M ⟶ N),
      F.map (H.map f) ≫ (β_app N).hom = (β_app M).hom ≫ Ψ.map f.hom := by
    intro M N f
    rw [← Iso.cancel_iso_hom_left (additiveMapBiproductIso F (fun i => H_obj (L M i))).symm,
      ← Iso.cancel_iso_hom_right _ _ (Ψ.mapIso (θ N) ≪≫ additiveMapBiproductIso Ψ (fun j => val (L N j)))]
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    have hLHS : biproduct.ι _ i ≫
        (additiveMapBiproductIso F (fun a => H_obj (L M a))).inv ≫
        F.map (H.map f) ≫ (β_app N).hom ≫
        (Ψ.mapIso (θ N)).hom ≫
        (additiveMapBiproductIso Ψ (fun b => val (L N b))).hom ≫
        biproduct.π _ j =
        F.map (H_map (L M i) (L N j) (mat f i j)) ≫ (β_S (L N j)).hom := by
      dsimp only [β_app, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv]
      simp only [Category.assoc]
      rw [← Ψ.map_comp_assoc, (θ N).inv_hom_id, Ψ.map_id, Category.id_comp,
        (additiveMapBiproductIso Ψ _).inv_hom_id_assoc]
      dsimp only [additiveMapBiproductIso]
      rw [biproduct.ι_desc_assoc, biproduct.mapIso_hom, biproduct.map_π, biproduct.lift_π_assoc,
        ← F.map_comp_assoc, ← F.map_comp_assoc]
      have hHentry : biproduct.ι (fun a => H_obj (L M a)) i ≫ H.map f ≫
          biproduct.π (fun b => H_obj (L N b)) j = H_map (L M i) (L N j) (mat f i j) := by
        dsimp only [H]
        rw [biproduct.ι_matrix_assoc, biproduct.lift_π]
      rw [Category.assoc, hHentry]
    have hRHS : biproduct.ι _ i ≫
        (additiveMapBiproductIso F (fun a => H_obj (L M a))).inv ≫
        (β_app M).hom ≫ Ψ.map f.hom ≫
        (Ψ.mapIso (θ N)).hom ≫
        (additiveMapBiproductIso Ψ (fun b => val (L N b))).hom ≫
        biproduct.π _ j =
        (β_S (L M i)).hom ≫ Ψ.map (mat f i j) := by
      dsimp only [β_app, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv]
      simp only [Category.assoc]
      rw [(additiveMapBiproductIso F _).inv_hom_id_assoc]
      dsimp only [additiveMapBiproductIso]
      rw [biproduct.mapIso_hom, biproduct.ι_map_assoc, biproduct.ι_desc_assoc, biproduct.lift_π,
        ← Ψ.map_comp, ← Ψ.map_comp, ← Ψ.map_comp, ← Ψ.map_comp]
    simpa only [Category.assoc, Iso.trans_hom, Iso.symm_hom] using
      (hLHS.trans (β_nat _ _ _)).trans hRHS.symm
  let β : H ⋙ F ≅ P.ι ⋙ Ψ := NatIso.ofComponents β_app fun f => hβ_nat f
  let e (s : S) (hs : P (val s)) : H.obj ⟨val s, hs⟩ ≅ H_obj s :=
    { hom := biproduct.desc fun i =>
        H_map (L ⟨val s, hs⟩ i) s (biproduct.ι (fun a => val (L ⟨val s, hs⟩ a)) i ≫ (θ ⟨val s, hs⟩).inv)
      inv := biproduct.lift fun i =>
        H_map s (L ⟨val s, hs⟩ i) ((θ ⟨val s, hs⟩).hom ≫ biproduct.π (fun a => val (L ⟨val s, hs⟩ a)) i)
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, ← H_comp,
          Category.assoc, (θ ⟨val s, hs⟩).inv_hom_id_assoc, biproduct.ι_π, Category.comp_id,
          biproduct.ι_π]
        by_cases h : i = j
        · subst h; simp [H_id]
        · simp [h]
      inv_hom_id := by
        rw [biproduct.lift_desc]
        let fV : Fin (n ⟨val s, hs⟩) → C := fun a => val (L ⟨val s, hs⟩ a)
        calc ∑ i : Fin (n ⟨val s, hs⟩),
              H_map s (L ⟨val s, hs⟩ i) ((θ ⟨val s, hs⟩).hom ≫ biproduct.π fV i) ≫
              H_map (L ⟨val s, hs⟩ i) s (biproduct.ι fV i ≫ (θ ⟨val s, hs⟩).inv)
            = H_map s s (∑ i : Fin (n ⟨val s, hs⟩),
                ((θ ⟨val s, hs⟩).hom ≫ biproduct.π fV i) ≫ (biproduct.ι fV i ≫ (θ ⟨val s, hs⟩).inv)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => (H_comp _ _ _ _ _).symm
          _ = H_map s s ((θ ⟨val s, hs⟩).hom ≫
                (∑ i : Fin (n ⟨val s, hs⟩), biproduct.π fV i ≫ biproduct.ι fV i) ≫
                (θ ⟨val s, hs⟩).inv) := by
              congr 1; simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          _ = H_map s s (𝟙 (val s)) := by
              rw [biproduct.total, Category.id_comp, (θ ⟨val s, hs⟩).hom_inv_id]
          _ = 𝟙 (H_obj s) := H_id s }
  have he_map : ∀ (s t : S) (hs : P (val s)) (ht : P (val t)) (f : val s ⟶ val t),
      H.map (ObjectProperty.homMk f : (⟨val s, hs⟩ : P.FullSubcategory) ⟶ ⟨val t, ht⟩) ≫
        (e t ht).hom = (e s hs).hom ≫ H_map s t f := by
    intro s t hs ht f
    apply biproduct.hom_ext'
    intro i
    dsimp only [e, H]
    rw [biproduct.ι_desc_assoc, biproduct.ι_matrix_assoc, biproduct.lift_desc]
    let fS : Fin (n ⟨val s, hs⟩) → C := fun a => val (L ⟨val s, hs⟩ a)
    let fT : Fin (n ⟨val t, ht⟩) → C := fun a => val (L ⟨val t, ht⟩ a)
    calc ∑ j : Fin (n ⟨val t, ht⟩),
          H_map (L ⟨val s, hs⟩ i) (L ⟨val t, ht⟩ j) (mat (ObjectProperty.homMk f) i j) ≫
          H_map (L ⟨val t, ht⟩ j) t (biproduct.ι fT j ≫ (θ ⟨val t, ht⟩).inv)
        = H_map (L ⟨val s, hs⟩ i) t (∑ j : Fin (n ⟨val t, ht⟩),
            mat (ObjectProperty.homMk f) i j ≫ biproduct.ι fT j ≫ (θ ⟨val t, ht⟩).inv) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => (H_comp _ _ _ _ _).symm
      _ = H_map (L ⟨val s, hs⟩ i) t
            ((biproduct.ι fS i ≫ (θ ⟨val s, hs⟩).inv) ≫ f) := by
          congr 1
          dsimp only [mat]
          calc ∑ j : Fin (n ⟨val t, ht⟩),
                (biproduct.ι fS i ≫ (θ ⟨val s, hs⟩).inv ≫ f ≫ (θ ⟨val t, ht⟩).hom ≫ biproduct.π fT j) ≫
                biproduct.ι fT j ≫ (θ ⟨val t, ht⟩).inv
              = biproduct.ι fS i ≫ (θ ⟨val s, hs⟩).inv ≫ f ≫ (θ ⟨val t, ht⟩).hom ≫
                  (∑ j : Fin (n ⟨val t, ht⟩), biproduct.π fT j ≫ biproduct.ι fT j) ≫
                  (θ ⟨val t, ht⟩).inv := by
                simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
            _ = (biproduct.ι fS i ≫ (θ ⟨val s, hs⟩).inv) ≫ f := by
                rw [biproduct.total, Category.id_comp, (θ ⟨val t, ht⟩).hom_inv_id, Category.comp_id,
                  Category.assoc]
      _ = H_map (L ⟨val s, hs⟩ i) s (biproduct.ι fS i ≫ (θ ⟨val s, hs⟩).inv) ≫ H_map s t f :=
          H_comp _ _ _ _ _
  have he_β : ∀ (s : S) (hs : P (val s)),
      F.map (e s hs).hom ≫ (β_S s).hom = β.hom.app ⟨val s, hs⟩ := by
    intro s hs
    rw [← Iso.cancel_iso_hom_left (additiveMapBiproductIso F (fun i => H_obj (L ⟨val s, hs⟩ i))).symm]
    apply biproduct.hom_ext'
    intro i
    dsimp only [β, NatIso.ofComponents_hom_app, β_app, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, e]
    rw [(additiveMapBiproductIso F _).inv_hom_id_assoc]
    dsimp only [additiveMapBiproductIso]
    rw [biproduct.ι_desc_assoc, ← F.map_comp_assoc, biproduct.ι_desc, β_nat,
      biproduct.mapIso_hom, biproduct.ι_map_assoc, biproduct.ι_desc_assoc, ← Ψ.map_comp]
  exact ⟨H, hH_add, hH_lin, β, e, he_map, he_β⟩

end GeneratorExtension

/-! ### 3. Lemma 3.4: Extension from `add(𝒟 ∪ proj A)` to `FGModuleCat A` -/

section Lemma34

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]

/-- The additive subcategory `𝒞 = add(𝒟 ∪ proj A)` of `FGModuleCat A`, consisting of modules
isomorphic to `D ⊞ P` with `D ∈ annPowRadProp A r` and `Projective P`. -/
def addDProjProp (A : Type u) [Ring A] (r : ℕ) : ObjectProperty (FGModuleCat.{u} A) :=
  fun M => ∃ (D P : FGModuleCat.{u} A), annPowRadProp A r D ∧ Projective P ∧ Nonempty (M ≅ D ⊞ P)

theorem pow_jacobson_le_jacobson (A : Type u) [Ring A] {r : ℕ} (hr : 1 ≤ r) :
    (Ring.jacobson A) ^ r ≤ Ring.jacobson A := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction r' with
  | zero => rw [zero_add, Submodule.pow_one]
  | succ r' ih =>
    rw [show r' + 1 + 1 = (r' + 1) + 1 from rfl, Submodule.pow_succ]
    exact Ideal.mul_le_right

theorem topObj_mem_annPowRad {A : Type u} [Ring A] [IsArtinianRing A] {r : ℕ} (hr : 1 ≤ r)
    (X : FGModuleCat.{u} A) : annPowRadProp A r (topObj X) := fun a ha y => by
  induction y using Submodule.Quotient.induction_on with | H x =>
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul (pow_jacobson_le_jacobson A hr ha) trivial)

theorem annPowRad_le_addDProj (r : ℕ) : annPowRadProp A r ≤ addDProjProp A r := fun M hM =>
  ⟨M, 0, hM, inferInstance, ⟨{
    hom := biprod.inl
    inv := biprod.fst
    hom_inv_id := biprod.inl_fst
    inv_hom_id := by
      apply biprod.hom_ext
      · simp
      · exact (Limits.isZero_zero _).eq_of_tgt _ _ }⟩⟩

theorem projective_mem_addDProj (r : ℕ) (P : FGModuleCat.{u} A) [Projective P] :
    addDProjProp A r P :=
  ⟨0, P, annPowRadProp_zero A r, inferInstance, ⟨{
    hom := biprod.inr
    inv := biprod.snd
    hom_inv_id := biprod.inr_snd
    inv_hom_id := by
      apply biprod.hom_ext
      · exact (Limits.isZero_zero _).eq_of_tgt _ _
      · simp }⟩⟩

theorem addDProj_isClosedUnderIsomorphisms (r : ℕ) :
    (addDProjProp A r).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨D, P, hD, hP, ⟨iso⟩⟩ => ⟨D, P, hD, hP, ⟨e.symm ≪≫ iso⟩⟩

/-- Every direct summand of a projective module is projective. -/
theorem projective_of_retract {C : Type*} [Category* C] {X Y : C} [Projective Y]
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) : Projective X :=
  ⟨fun {E Z} f e he =>
    ⟨i ≫ Projective.factorThru (r ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hir, Category.id_comp]⟩⟩

/-- A functor on `addDProjProp A (m - 1)` which is exact on `𝒟` and sends radical sequences of
indecomposable projectives to conflations sends the radical sequence of EVERY object of
`addDProjProp A (m - 1)` to a conflation. -/
theorem addDProj_radShortComplex_conflation
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (H : (addDProjProp A (m - 1)).FullSubcategory ⥤ 𝒜) [H.Additive]
    (hD : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
      (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
      (h3 : annPowRadProp A (m - 1) S.X₃) →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, annPowRad_le_addDProj (m - 1) _ h1⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₃, annPowRad_le_addDProj (m - 1) _ h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map H))
    (hQ : ∀ (Q : FGModuleCat.{u} A) [Projective Q], Indecomposable Q →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk (radIncl Q) :
          (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
        (ObjectProperty.homMk (topProj Q) :
          (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad (by omega) Q)⟩)
        (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map H))
    (M : (addDProjProp A (m - 1)).FullSubcategory) :
    E.Conflation ((ShortComplex.mk
      (ObjectProperty.homMk (radIncl M.obj) :
        (⟨radObj M.obj, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow M.obj)⟩ :
          (addDProjProp A (m - 1)).FullSubcategory) ⟶ M)
      (ObjectProperty.homMk (topProj M.obj) :
        M ⟶ ⟨topObj M.obj, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad (by omega) M.obj)⟩)
      (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj M.obj)).map H) := by
  have : HasFiniteProducts 𝒜 := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts 𝒜 := HasFiniteBiproducts.of_hasFiniteProducts
  have htop_mem : ∀ X : FGModuleCat.{u} A, annPowRadProp A (m - 1) (topObj X) :=
    fun X => topObj_mem_annPowRad (by omega) X
  let radC (X : (addDProjProp A (m - 1)).FullSubcategory) :
      ShortComplex (addDProjProp A (m - 1)).FullSubcategory :=
    ShortComplex.mk
      (ObjectProperty.homMk (radIncl X.obj) :
        (⟨radObj X.obj, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow X.obj)⟩ :
          (addDProjProp A (m - 1)).FullSubcategory) ⟶ X)
      (ObjectProperty.homMk (topProj X.obj) :
        X ⟶ ⟨topObj X.obj, annPowRad_le_addDProj (m - 1) _ (htop_mem X.obj)⟩)
      (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj X.obj)
  have hradC_iso : ∀ {X Y : (addDProjProp A (m - 1)).FullSubcategory} (e : X.obj ≅ Y.obj),
      radC X ≅ radC Y := fun {X Y} e => by
    let eR : (⟨radObj X.obj, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow X.obj)⟩ :
        (addDProjProp A (m - 1)).FullSubcategory) ≅
        ⟨radObj Y.obj, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Y.obj)⟩ :=
      { hom := ObjectProperty.homMk (radMap e.hom)
        inv := ObjectProperty.homMk (radMap e.inv)
        hom_inv_id := by apply ObjectProperty.hom_ext; change radMap e.hom ≫ radMap e.inv = 𝟙 _; rw [← radMap_comp, e.hom_inv_id, radMap_id]
        inv_hom_id := by apply ObjectProperty.hom_ext; change radMap e.inv ≫ radMap e.hom = 𝟙 _; rw [← radMap_comp, e.inv_hom_id, radMap_id] }
    let eT : (⟨topObj X.obj, annPowRad_le_addDProj (m - 1) _ (htop_mem X.obj)⟩ :
        (addDProjProp A (m - 1)).FullSubcategory) ≅
        ⟨topObj Y.obj, annPowRad_le_addDProj (m - 1) _ (htop_mem Y.obj)⟩ :=
      { hom := ObjectProperty.homMk (topMap e.hom)
        inv := ObjectProperty.homMk (topMap e.inv)
        hom_inv_id := by apply ObjectProperty.hom_ext; change topMap e.hom ≫ topMap e.inv = 𝟙 _; rw [← topMap_comp, e.hom_inv_id, topMap_id]
        inv_hom_id := by apply ObjectProperty.hom_ext; change topMap e.inv ≫ topMap e.hom = 𝟙 _; rw [← topMap_comp, e.inv_hom_id, topMap_id] }
    let eM : X ≅ Y :=
      { hom := ObjectProperty.homMk e.hom
        inv := ObjectProperty.homMk e.inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact e.hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact e.inv_hom_id }
    exact ShortComplex.isoMk eR eM eT
      (by apply ObjectProperty.hom_ext; exact (radMap_comp_radIncl e.hom).symm)
      (by apply ObjectProperty.hom_ext; exact (topProj_comp_topMap e.hom).symm)
  -- Closure under binary biproducts: if `radC X` and `radC Y` go to conflations, so does `radC (X ⊞ Y)`.
  have hradC_biprod : ∀ (X Y : (addDProjProp A (m - 1)).FullSubcategory)
      (hXY : addDProjProp A (m - 1) (X.obj ⊞ Y.obj)),
      E.Conflation ((radC X).map H) → E.Conflation ((radC Y).map H) →
      E.Conflation ((radC ⟨X.obj ⊞ Y.obj, hXY⟩).map H) := by
    intro X Y hXY hCX hCY
    -- Build an iso `(radC ⟨X ⊞ Y⟩).map H ≅ (radC X).map H ⊞ (radC Y).map H`.
    let eRad : radObj (X.obj ⊞ Y.obj) ≅ radObj X.obj ⊞ radObj Y.obj :=
      { hom := biprod.lift (radMap biprod.fst) (radMap biprod.snd)
        inv := biprod.desc (radMap biprod.inl) (radMap biprod.inr)
        hom_inv_id := by
          apply (cancel_mono (radIncl (X.obj ⊞ Y.obj))).mp
          rw [biprod.lift_desc, Preadditive.add_comp, Category.assoc, Category.assoc,
            radMap_comp_radIncl, radMap_comp_radIncl, ← Category.assoc, ← Category.assoc,
            radMap_comp_radIncl, radMap_comp_radIncl, Category.assoc, Category.assoc,
            ← Preadditive.comp_add, biprod.total, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← radMap_comp,
                biprod.inl_fst, radMap_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← radMap_comp,
                biprod.inl_snd, Category.comp_id, biprod.inl_snd]
              ext x; apply Subtype.ext; rfl
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← radMap_comp,
                biprod.inr_fst, Category.comp_id, biprod.inr_fst]
              ext x; apply Subtype.ext; rfl
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← radMap_comp,
                biprod.inr_snd, radMap_id, Category.comp_id, biprod.inr_snd] }
    let eTop : topObj (X.obj ⊞ Y.obj) ≅ topObj X.obj ⊞ topObj Y.obj :=
      { hom := biprod.lift (topMap biprod.fst) (topMap biprod.snd)
        inv := biprod.desc (topMap biprod.inl) (topMap biprod.inr)
        hom_inv_id := by
          apply (cancel_epi (topProj (X.obj ⊞ Y.obj))).mp
          rw [biprod.lift_desc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
            topProj_comp_topMap, topProj_comp_topMap, Category.assoc, Category.assoc,
            topProj_comp_topMap, topProj_comp_topMap, ← Category.assoc, ← Category.assoc,
            ← Preadditive.add_comp, biprod.total, Category.id_comp, Category.comp_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← topMap_comp,
                biprod.inl_fst, topMap_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← topMap_comp,
                biprod.inl_snd, Category.comp_id, biprod.inl_snd]
              ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← topMap_comp,
                biprod.inr_fst, Category.comp_id, biprod.inr_fst]
              ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← topMap_comp,
                biprod.inr_snd, topMap_id, Category.comp_id, biprod.inr_snd] }
    -- Construct the iso in `𝒜` directly using `H.map` on projections and inclusions.
    let cRad (Z : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
      ⟨radObj Z, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Z)⟩
    let cTop (Z : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
      ⟨topObj Z, annPowRad_le_addDProj (m - 1) _ (htop_mem Z)⟩
    let mkBiprodIso {W U V : (addDProjProp A (m - 1)).FullSubcategory}
        (p₁ : W ⟶ U) (p₂ : W ⟶ V) (i₁ : U ⟶ W) (i₂ : V ⟶ W)
        (h11 : i₁ ≫ p₁ = 𝟙 U) (h12 : i₁ ≫ p₂ = 0)
        (h21 : i₂ ≫ p₁ = 0) (h22 : i₂ ≫ p₂ = 𝟙 V)
        (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 W) :
        H.obj W ≅ H.obj U ⊞ H.obj V :=
      { hom := biprod.lift (H.map p₁) (H.map p₂)
        inv := biprod.desc (H.map i₁) (H.map i₂)
        hom_inv_id := by
          rw [biprod.lift_desc, ← H.map_comp, ← H.map_comp, ← H.map_add, htot, H.map_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← H.map_comp, h11,
                H.map_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← H.map_comp, h12,
                H.map_zero, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← H.map_comp, h21,
                H.map_zero, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← H.map_comp, h22,
                H.map_id, Category.comp_id, biprod.inr_snd] }
    let iso1 : H.obj (cRad (X.obj ⊞ Y.obj)) ≅ H.obj (cRad X.obj) ⊞ H.obj (cRad Y.obj) :=
      mkBiprodIso
        (ObjectProperty.homMk (radMap biprod.fst)) (ObjectProperty.homMk (radMap biprod.snd))
        (ObjectProperty.homMk (radMap biprod.inl)) (ObjectProperty.homMk (radMap biprod.inr))
        (by apply ObjectProperty.hom_ext; change radMap biprod.inl ≫ radMap biprod.fst = 𝟙 _; rw [← radMap_comp, biprod.inl_fst, radMap_id])
        (by apply ObjectProperty.hom_ext; change radMap biprod.inl ≫ radMap biprod.snd = 0; rw [← radMap_comp, biprod.inl_snd]; ext x; apply Subtype.ext; rfl)
        (by apply ObjectProperty.hom_ext; change radMap biprod.inr ≫ radMap biprod.fst = 0; rw [← radMap_comp, biprod.inr_fst]; ext x; apply Subtype.ext; rfl)
        (by apply ObjectProperty.hom_ext; change radMap biprod.inr ≫ radMap biprod.snd = 𝟙 _; rw [← radMap_comp, biprod.inr_snd, radMap_id])
        (by apply ObjectProperty.hom_ext; exact biprod.lift_desc.symm.trans eRad.hom_inv_id)
    let iso2 : H.obj ⟨X.obj ⊞ Y.obj, hXY⟩ ≅ H.obj X ⊞ H.obj Y :=
      mkBiprodIso
        (ObjectProperty.homMk biprod.fst) (ObjectProperty.homMk biprod.snd)
        (ObjectProperty.homMk biprod.inl) (ObjectProperty.homMk biprod.inr)
        (by apply ObjectProperty.hom_ext; exact biprod.inl_fst)
        (by apply ObjectProperty.hom_ext; exact biprod.inl_snd)
        (by apply ObjectProperty.hom_ext; exact biprod.inr_fst)
        (by apply ObjectProperty.hom_ext; exact biprod.inr_snd)
        (by apply ObjectProperty.hom_ext; exact biprod.total)
    let iso3 : H.obj (cTop (X.obj ⊞ Y.obj)) ≅ H.obj (cTop X.obj) ⊞ H.obj (cTop Y.obj) :=
      mkBiprodIso
        (ObjectProperty.homMk (topMap biprod.fst)) (ObjectProperty.homMk (topMap biprod.snd))
        (ObjectProperty.homMk (topMap biprod.inl)) (ObjectProperty.homMk (topMap biprod.inr))
        (by apply ObjectProperty.hom_ext; change topMap biprod.inl ≫ topMap biprod.fst = 𝟙 _; rw [← topMap_comp, biprod.inl_fst, topMap_id])
        (by apply ObjectProperty.hom_ext; change topMap biprod.inl ≫ topMap biprod.snd = 0; rw [← topMap_comp, biprod.inl_snd]; ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl)
        (by apply ObjectProperty.hom_ext; change topMap biprod.inr ≫ topMap biprod.fst = 0; rw [← topMap_comp, biprod.inr_fst]; ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl)
        (by apply ObjectProperty.hom_ext; change topMap biprod.inr ≫ topMap biprod.snd = 𝟙 _; rw [← topMap_comp, biprod.inr_snd, topMap_id])
        (by apply ObjectProperty.hom_ext; exact biprod.lift_desc.symm.trans eTop.hom_inv_id)
    let isoSC : (radC ⟨X.obj ⊞ Y.obj, hXY⟩).map H ≅ ((radC X).map H).biprod ((radC Y).map H) :=
      ShortComplex.isoMk iso1 iso2 iso3
        (by
          change iso1.hom ≫ biprod.map (H.map (ObjectProperty.homMk (radIncl X.obj)))
              (H.map (ObjectProperty.homMk (radIncl Y.obj))) =
            H.map (ObjectProperty.homMk (radIncl (X.obj ⊞ Y.obj))) ≫ iso2.hom
          apply biprod.hom_ext
          · dsimp only [iso1, iso2, mkBiprodIso]
            rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
              Category.assoc, biprod.lift_fst, ← H.map_comp, ← H.map_comp]
            congr 1
          · dsimp only [iso1, iso2, mkBiprodIso]
            rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
              Category.assoc, biprod.lift_snd, ← H.map_comp, ← H.map_comp]
            congr 1)
        (by
          change iso2.hom ≫ biprod.map (H.map (ObjectProperty.homMk (topProj X.obj)))
              (H.map (ObjectProperty.homMk (topProj Y.obj))) =
            H.map (ObjectProperty.homMk (topProj (X.obj ⊞ Y.obj))) ≫ iso3.hom
          apply biprod.hom_ext
          · dsimp only [iso2, iso3, mkBiprodIso]
            rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
              Category.assoc, biprod.lift_fst, ← H.map_comp, ← H.map_comp]
            congr 1
          · dsimp only [iso2, iso3, mkBiprodIso]
            rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
              Category.assoc, biprod.lift_snd, ← H.map_comp, ← H.map_comp]
            congr 1)
    exact E.conflation_of_iso isoSC.symm (E.conflation_biprod hCX hCY)
  have hradC_zero : E.Conflation ((radC ⟨0, annPowRad_le_addDProj (m - 1) _ (annPowRadProp_zero A (m - 1))⟩).map H) := by
    exact hD (radShortComplex 0) (radShortComplex_shortExact 0)
      (radObj_mem_annPowRad A hm hpow 0) (annPowRadProp_zero A (m - 1)) (htop_mem 0)
  obtain ⟨D, P, hDmem, hP, ⟨eM⟩⟩ := M.property
  have hDconf : E.Conflation ((radC ⟨D, annPowRad_le_addDProj (m - 1) _ hDmem⟩).map H) :=
    hD (radShortComplex D) (radShortComplex_shortExact D)
      (radObj_mem_annPowRad A hm hpow D) hDmem (htop_mem D)
  obtain ⟨n, Qs, hQs_ind, ⟨eP⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct P
  have hQs_proj : ∀ i : Fin n, Projective (Qs i) := fun i =>
    projective_of_retract (biproduct.ι Qs i ≫ eP.inv) (eP.hom ≫ biproduct.π Qs i) (by
      rw [Category.assoc, eP.inv_hom_id_assoc, biproduct.ι_π_self])
  have hQs_ind' : ∀ i : Fin n, Indecomposable (Qs i) := fun i =>
    (FGModuleCat.indecomposable_obj_iff (Qs i)).mp (hQs_ind i)
  have hProjBiprod : ∀ {r : ℕ} (Fs : Fin r → FGModuleCat.{u} A),
      (∀ i, Projective (Fs i)) → Projective (⨁ Fs) := fun {r} Fs hFp =>
    ⟨fun {E' Z'} f e he =>
      ⟨biproduct.desc fun i =>
        have := hFp i; Projective.factorThru (biproduct.ι Fs i ≫ f) e, by
        apply biproduct.hom_ext'; intro i
        rw [biproduct.ι_desc_assoc]
        have := hFp i
        exact Projective.factorThru_comp _ _⟩⟩
  have hFinBiprod : ∀ (r : ℕ) (Fs : Fin r → FGModuleCat.{u} A)
      (hFp : ∀ i, Projective (Fs i)) (_ : ∀ i, Indecomposable (Fs i)),
      E.Conflation ((radC ⟨⨁ Fs, @projective_mem_addDProj A _ (m - 1) (⨁ Fs) (hProjBiprod Fs hFp)⟩).map H) := by
    intro r
    induction r with
    | zero =>
      intro Fs _ _
      have h0 : IsZero (⨁ Fs) := by
        rw [Limits.IsZero.iff_id_eq_zero]
        apply biproduct.hom_ext
        intro i; exact Fin.elim0 i
      exact E.conflation_of_iso (H.mapShortComplex.mapIso (hradC_iso (h0.iso (Limits.isZero_zero _)).symm)) hradC_zero
    | succ r ih =>
      intro Fs hFp hFi
      let tail : Fin r → FGModuleCat.{u} A := fun i => Fs i.succ
      have htailP : Projective (⨁ tail) := hProjBiprod tail (fun i => hFp i.succ)
      have hheadP : Projective (Fs 0) := hFp 0
      let isoSplit : (⨁ Fs) ≅ Fs 0 ⊞ (⨁ tail) :=
        { hom := biprod.lift (biproduct.π Fs 0) (biproduct.lift fun i : Fin r => biproduct.π Fs i.succ)
          inv := biprod.desc (biproduct.ι Fs 0) (biproduct.desc fun i : Fin r => biproduct.ι Fs i.succ)
          hom_inv_id := by
            apply biproduct.hom_ext'
            intro j
            refine Fin.cases ?_ (fun i => ?_) j
            · have h1 : biproduct.ι Fs 0 ≫
                  biprod.lift (biproduct.π Fs 0) (biproduct.lift fun i : Fin r => biproduct.π Fs i.succ) =
                  biprod.inl := by
                apply biprod.hom_ext
                · simp
                · apply biproduct.hom_ext; intro i; simp [(Fin.succ_ne_zero i).symm]
              rw [Category.comp_id, ← Category.assoc, h1, biprod.inl_desc]
            · have h1 : biproduct.ι Fs i.succ ≫
                  biprod.lift (biproduct.π Fs 0) (biproduct.lift fun j : Fin r => biproduct.π Fs j.succ) =
                  biproduct.ι tail i ≫ biprod.inr := by
                apply biprod.hom_ext
                · rw [Category.assoc, biprod.lift_fst, biproduct.ι_π_ne _ (Fin.succ_ne_zero i),
                    Category.assoc, biprod.inr_fst, Limits.comp_zero]
                · apply biproduct.hom_ext; intro j
                  dsimp only [tail]
                  simp only [Category.assoc, biprod.lift_snd_assoc, biproduct.lift_π,
                    biprod.inr_snd_assoc]
                  by_cases hij : i = j
                  · subst hij; simp
                  · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
                    rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]
              rw [Category.comp_id, ← Category.assoc, h1, Category.assoc, biprod.inr_desc,
                biproduct.ι_desc]
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · simp
              · apply biproduct.hom_ext; intro i; simp [(Fin.succ_ne_zero i).symm]
            · apply biprod.hom_ext
              · apply biproduct.hom_ext'; intro i
                dsimp only [tail]
                simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
                  biprod.lift_fst, Category.id_comp, biprod.inr_fst, Limits.comp_zero]
                exact biproduct.ι_π_ne _ (Fin.succ_ne_zero i)
              · apply biproduct.hom_ext'; intro i
                apply biproduct.hom_ext; intro j
                dsimp only [tail]
                simp only [Category.assoc, biprod.inr_desc_assoc, biproduct.ι_desc_assoc,
                  biprod.lift_snd_assoc, biproduct.lift_π, Category.id_comp, biprod.inr_snd_assoc]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
                  rw [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij] }
      have hhead : E.Conflation ((radC ⟨Fs 0, projective_mem_addDProj (m - 1) (Fs 0)⟩).map H) :=
        hQ (Fs 0) (hFi 0)
      have htail : E.Conflation ((radC ⟨⨁ tail, projective_mem_addDProj (m - 1) (⨁ tail)⟩).map H) :=
        ih tail (fun i => hFp i.succ) (fun i => hFi i.succ)
      have hsum := hradC_biprod
        ⟨Fs 0, projective_mem_addDProj (m - 1) (Fs 0)⟩
        ⟨⨁ tail, projective_mem_addDProj (m - 1) (⨁ tail)⟩
        (projective_mem_addDProj (m - 1) (Fs 0 ⊞ ⨁ tail)) hhead htail
      exact E.conflation_of_iso (H.mapShortComplex.mapIso (hradC_iso isoSplit)).symm hsum
  have hPconf : E.Conflation ((radC ⟨P, projective_mem_addDProj (m - 1) P⟩).map H) :=
    E.conflation_of_iso (H.mapShortComplex.mapIso (hradC_iso eP)).symm
      (hFinBiprod n Qs hQs_proj hQs_ind')
  have hDPconf : E.Conflation ((radC ⟨D ⊞ P, ⟨D, P, hDmem, hP, ⟨Iso.refl _⟩⟩⟩).map H) :=
    hradC_biprod ⟨D, annPowRad_le_addDProj (m - 1) _ hDmem⟩
      ⟨P, projective_mem_addDProj (m - 1) P⟩ ⟨D, P, hDmem, hP, ⟨Iso.refl _⟩⟩ hDconf hPconf
  exact E.conflation_of_iso (H.mapShortComplex.mapIso (hradC_iso eM)).symm hDPconf

/-- Helper: `0 → ker p → rad Q → rad M → 0` is short exact for any projective cover `p : Q ⟶ M`. -/
theorem rad_projectiveCover_shortExact [IsArtinianRing A]
    {Q M : FGModuleCat.{u} A} (p : Q ⟶ M) [Epi p]
    (hker : LinearMap.ker p.hom.hom ≤ moduleRad Q) :
    have : Module.Finite A (LinearMap.ker p.hom.hom) := finite_submodule _
    let incK : FGModuleCat.of A (LinearMap.ker p.hom.hom) ⟶ radObj Q :=
      FGModuleCat.ofHom (Submodule.inclusion hker)
    (ShortComplex.mk incK (radMap p) (by
      ext ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.mem_ker.mp hx)).ShortExact := by
  have : Module.Finite A (LinearMap.ker p.hom.hom) := finite_submodule _
  have hsurj : Function.Surjective p.hom.hom := surjective_of_epi_fg p
  rw [shortExact_iff_fg]
  refine ⟨fun a b h => Subtype.ext (congrArg (fun z : (radObj Q).obj => z.1) h), fun ⟨y, hy⟩ => ?_, fun ⟨x, hx⟩ h0 => ?_⟩
  · rw [← map_moduleRad_eq_of_surjective p hsurj] at hy
    obtain ⟨q, hq, hqy⟩ := hy
    exact ⟨⟨q, hq⟩, Subtype.ext hqy⟩
  · exact ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h0)⟩, rfl⟩

/-- **Lemma 3.4 (additive existence of extension)**: Under Loewy length `m ≥ 2` with `J(A)^m = 0`,
any **additive** functor `H : (addDProjProp A (m - 1)).FullSubcategory ⥤ 𝒜` into an exact category
`(𝒜, E)` (without requiring `k`-linearity) which is exact on `𝒟 = annPowRadProp A (m - 1)` and
sends radical sequences of indecomposable projectives to conflations extends (up to natural
isomorphism on `addDProjProp`) to an exact additive functor `Φ : FGModuleCat A ⥤ 𝒜`. -/
theorem extend_from_add_D_proj_additive
    (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (H : (addDProjProp A (m - 1)).FullSubcategory ⥤ 𝒜) [H.Additive]
    (hD : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
      (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
      (h3 : annPowRadProp A (m - 1) S.X₃) →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, annPowRad_le_addDProj (m - 1) _ h1⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₃, annPowRad_le_addDProj (m - 1) _ h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map H))
    (hQ : ∀ (Q : FGModuleCat.{u} A) [Projective Q], Indecomposable Q →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk (radIncl Q) :
          (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
        (ObjectProperty.homMk (topProj Q) :
          (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad (by omega) Q)⟩)
        (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map H)) :
    ∃ (Φ : FGModuleCat.{u} A ⥤ 𝒜) (_ : Φ.Additive),
      (∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ)) ∧
      Nonempty ((addDProjProp A (m - 1)).ι ⋙ Φ ≅ H) := by
  have htop_mem : ∀ X : FGModuleCat.{u} A, annPowRadProp A (m - 1) (topObj X) :=
    fun X => topObj_mem_annPowRad (by omega) X
  choose QM pM hQM_proj hQM_epi hQM_ker hQM_topIso using fun M : FGModuleCat.{u} A =>
    exists_projectiveCover_fg M
  let KM (M : FGModuleCat.{u} A) : FGModuleCat.{u} A :=
    haveI : Module.Finite A (LinearMap.ker (pM M).hom.hom) := finite_submodule _
    FGModuleCat.of A (LinearMap.ker (pM M).hom.hom)
  let uM (M : FGModuleCat.{u} A) : KM M ⟶ QM M :=
    FGModuleCat.ofHom (LinearMap.ker (pM M).hom.hom).subtype
  let u'M (M : FGModuleCat.{u} A) : KM M ⟶ radObj (QM M) :=
    FGModuleCat.ofHom (Submodule.inclusion (hQM_ker M))
  have huM_factor : ∀ M, u'M M ≫ radIncl (QM M) = uM M := fun M => by ext x; rfl
  have huM_pM : ∀ M, uM M ≫ pM M = 0 := fun M => by
    ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx
  have hKM_mem : ∀ M, annPowRadProp A (m - 1) (KM M) := fun M =>
    haveI : Mono (u'M M) := ConcreteCategory.mono_of_injective _ fun a b h =>
      Subtype.ext (show a.1 = b.1 from congrArg Subtype.val h)
    annPowRadProp_of_mono A (m - 1) (u'M M) (radObj_mem_annPowRad A hm hpow (QM M))
  let cKM (M : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
    ⟨KM M, annPowRad_le_addDProj (m - 1) _ (hKM_mem M)⟩
  let cQM (M : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
    ⟨QM M, @projective_mem_addDProj A _ (m - 1) (QM M) (hQM_proj M)⟩
  let cRad (M : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
    ⟨radObj M, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow M)⟩
  let cTop (M : FGModuleCat.{u} A) : (addDProjProp A (m - 1)).FullSubcategory :=
    ⟨topObj M, annPowRad_le_addDProj (m - 1) _ (htop_mem M)⟩
  have hRadK_conf : ∀ M, E.Conflation ((ShortComplex.mk
      (ObjectProperty.homMk (u'M M) : cKM M ⟶ cRad (QM M))
      (ObjectProperty.homMk (radMap (pM M)) : cRad (QM M) ⟶ cRad M)
      (by apply ObjectProperty.hom_ext; ext ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.mem_ker.mp hx)).map H) := fun M =>
    haveI : Epi (pM M) := hQM_epi M
    hD _ (rad_projectiveCover_shortExact (pM M) (hQM_ker M))
      (hKM_mem M) (radObj_mem_annPowRad A hm hpow (QM M)) (radObj_mem_annPowRad A hm hpow M)
  have hRadC_conf : ∀ M : (addDProjProp A (m - 1)).FullSubcategory,
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk (radIncl M.obj) : cRad M.obj ⟶ M)
        (ObjectProperty.homMk (topProj M.obj) : M ⟶ cTop M.obj)
        (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj M.obj)).map H) :=
    addDProj_radShortComplex_conflation E hm hpow H hD hQ
  have hHuM_inf : ∀ M, E.IsInflation (H.map (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M)) := fun M => by
    have h1 : E.IsInflation (H.map (ObjectProperty.homMk (u'M M) : cKM M ⟶ cRad (QM M))) :=
      E.isInflation_f (hRadK_conf M)
    have h2 : E.IsInflation (H.map (ObjectProperty.homMk (radIncl (QM M)) : cRad (QM M) ⟶ cQM M)) :=
      E.isInflation_f (hRadC_conf (cQM M))
    have heq : (ObjectProperty.homMk (u'M M) : cKM M ⟶ cRad (QM M)) ≫
        (ObjectProperty.homMk (radIncl (QM M)) : cRad (QM M) ⟶ cQM M) =
        ObjectProperty.homMk (uM M) := by
      apply ObjectProperty.hom_ext; exact huM_factor M
    rw [← heq, H.map_comp]
    exact E.isInflation_comp _ _ h1 h2
  choose Φ_obj dM hdM_zero hdM_conf using fun M => (E.isInflation_iff _).mp (hHuM_inf M)
  have hdM_pair : ∀ M, IsKernelCokernelPair (ShortComplex.mk
      (H.map (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M)) (dM M) (hdM_zero M)) := fun M =>
    E.isKernelCokernelPair _ (hdM_conf M)
  have hdM_epi : ∀ M, Epi (dM M) := fun M => (hdM_pair M).epi_g
  -- Helper: any morphism `r : QM M ⟶ QM N` with `r ≫ pM N = 0` satisfies `H(r) ≫ dM N = 0`.
  have hHr_dM_zero : ∀ {M N : FGModuleCat.{u} A} (r : QM M ⟶ QM N),
      r ≫ pM N = 0 → H.map (ObjectProperty.homMk r : cQM M ⟶ cQM N) ≫ dM N = 0 := by
    intro M N r hr0
    let r' : QM M ⟶ KM N := FGModuleCat.ofHom (r.hom.hom.codRestrict (LinearMap.ker (pM N).hom.hom) fun x =>
      LinearMap.mem_ker.mpr (congrArg (fun φ : QM M ⟶ N => φ.hom.hom x) hr0))
    have hfac : (ObjectProperty.homMk r' : cQM M ⟶ cKM N) ≫
        (ObjectProperty.homMk (uM N) : cKM N ⟶ cQM N) = ObjectProperty.homMk r := by
      apply ObjectProperty.hom_ext; ext x; rfl
    rw [← hfac, H.map_comp, Category.assoc, hdM_zero N, Limits.comp_zero]
  -- Step 3: Lift morphisms `h : M ⟶ N` to `QM M ⟶ QM N` and descend to `Φ_map h : Φ_obj M ⟶ Φ_obj N`.
  have hLift : ∀ {M N : FGModuleCat.{u} A} (h : M ⟶ N),
      ∃ t : QM M ⟶ QM N, t ≫ pM N = pM M ≫ h := fun {M N} h => by
    have : Projective (QM M) := hQM_proj M
    have : Epi (pM N) := hQM_epi N
    exact ⟨Projective.factorThru (pM M ≫ h) (pM N), Projective.factorThru_comp _ _⟩
  have hDesc : ∀ {M N : FGModuleCat.{u} A} (h : M ⟶ N) (t : QM M ⟶ QM N),
      t ≫ pM N = pM M ≫ h →
      H.map (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M) ≫
        (H.map (ObjectProperty.homMk t : cQM M ⟶ cQM N) ≫ dM N) = 0 := by
    intro M N h t ht
    rw [← Category.assoc, ← H.map_comp]
    have h0 : (uM M ≫ t) ≫ pM N = 0 := by
      rw [Category.assoc, ht, ← Category.assoc, huM_pM M, Limits.zero_comp]
    let t' : KM M ⟶ KM N := FGModuleCat.ofHom
      ((uM M ≫ t).hom.hom.codRestrict (LinearMap.ker (pM N).hom.hom) fun x =>
        LinearMap.mem_ker.mpr (congrArg (fun φ : KM M ⟶ N => φ.hom.hom x) h0))
    have hfac : (ObjectProperty.homMk t' : cKM M ⟶ cKM N) ≫
        (ObjectProperty.homMk (uM N) : cKM N ⟶ cQM N) =
        (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M) ≫
        (ObjectProperty.homMk t : cQM M ⟶ cQM N) := by
      apply ObjectProperty.hom_ext; ext x; rfl
    rw [← hfac, H.map_comp, Category.assoc, hdM_zero N, Limits.comp_zero]
  let Φ_map {M N : FGModuleCat.{u} A} (h : M ⟶ N) : Φ_obj M ⟶ Φ_obj N :=
    let t := (hLift h).choose
    let ht := (hLift h).choose_spec
    (hdM_pair M).desc (H.map (ObjectProperty.homMk t : cQM M ⟶ cQM N) ≫ dM N) (hDesc h t ht)
  have hΦ_map_spec : ∀ {M N : FGModuleCat.{u} A} (h : M ⟶ N) (t : QM M ⟶ QM N),
      t ≫ pM N = pM M ≫ h →
      dM M ≫ Φ_map h = H.map (ObjectProperty.homMk t : cQM M ⟶ cQM N) ≫ dM N := by
    intro M N h t ht
    dsimp only [Φ_map]
    rw [(hdM_pair M).g_desc]
    have hdiff0 : ((hLift h).choose - t) ≫ pM N = 0 := by
      rw [Preadditive.sub_comp, (hLift h).choose_spec, ht, sub_self]
    have hHdiff : H.map (ObjectProperty.homMk ((hLift h).choose - t) : cQM M ⟶ cQM N) ≫ dM N = 0 :=
      hHr_dM_zero _ hdiff0
    have hsub : (ObjectProperty.homMk ((hLift h).choose - t) : cQM M ⟶ cQM N) =
        ObjectProperty.homMk (hLift h).choose - ObjectProperty.homMk t := rfl
    rw [hsub, H.map_sub, Preadditive.sub_comp] at hHdiff
    exact sub_eq_zero.mp hHdiff
  let Φ : FGModuleCat.{u} A ⥤ 𝒜 :=
    { obj := Φ_obj
      map := fun h => Φ_map h
      map_id := fun M => by
        have := hdM_epi M
        apply (cancel_epi (dM M)).mp
        rw [hΦ_map_spec (𝟙 M) (𝟙 (QM M)) (by simp), Category.comp_id]
        change H.map (𝟙 (cQM M)) ≫ dM M = dM M
        rw [H.map_id, Category.id_comp]
      map_comp := fun {L M N} f g => by
        have := hdM_epi L
        obtain ⟨t₁, ht₁⟩ := hLift f
        obtain ⟨t₂, ht₂⟩ := hLift g
        apply (cancel_epi (dM L)).mp
        rw [hΦ_map_spec (f ≫ g) (t₁ ≫ t₂) (by rw [Category.assoc, ht₂, reassoc_of% ht₁]),
          ← Category.assoc, hΦ_map_spec f t₁ ht₁, Category.assoc, hΦ_map_spec g t₂ ht₂,
          ← Category.assoc, ← H.map_comp]
        rfl }
  have hΦ_add : Φ.Additive :=
    { map_add := fun {M N} {f g} => by
        have := hdM_epi M
        obtain ⟨t₁, ht₁⟩ := hLift f
        obtain ⟨t₂, ht₂⟩ := hLift g
        apply (cancel_epi (dM M)).mp
        rw [Preadditive.comp_add]
        change dM M ≫ Φ_map (f + g) = dM M ≫ Φ_map f + dM M ≫ Φ_map g
        rw [hΦ_map_spec (f + g) (t₁ + t₂) (by rw [Preadditive.add_comp, Preadditive.comp_add, ht₁, ht₂]),
          hΦ_map_spec f t₁ ht₁, hΦ_map_spec g t₂ ht₂, ← Preadditive.add_comp, ← H.map_add]
        rfl }
  have hHuM_pM : ∀ M : (addDProjProp A (m - 1)).FullSubcategory,
      H.map (ObjectProperty.homMk (uM M.obj) : cKM M.obj ⟶ cQM M.obj) ≫
      H.map (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M) = 0 := fun M => by
    have h0 : (ObjectProperty.homMk (uM M.obj) : cKM M.obj ⟶ cQM M.obj) ≫
        (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M) = 0 := by
      apply ObjectProperty.hom_ext; exact huM_pM M.obj
    rw [← H.map_comp, h0, H.map_zero]
  have hC_conf : ∀ M : (addDProjProp A (m - 1)).FullSubcategory,
      E.Conflation (ShortComplex.mk
        (H.map (ObjectProperty.homMk (uM M.obj) : cKM M.obj ⟶ cQM M.obj))
        (H.map (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M))
        (hHuM_pM M)) := by
    intro M
    let φ : ShortComplex.mk (ObjectProperty.homMk (radIncl (QM M.obj)) : cRad (QM M.obj) ⟶ cQM M.obj)
          (ObjectProperty.homMk (topProj (QM M.obj)) : cQM M.obj ⟶ cTop (QM M.obj))
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj _) ⟶
        ShortComplex.mk (ObjectProperty.homMk (radIncl M.obj) : cRad M.obj ⟶ M)
          (ObjectProperty.homMk (topProj M.obj) : M ⟶ cTop M.obj)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj _) :=
      ⟨ObjectProperty.homMk (radMap (pM M.obj)), ObjectProperty.homMk (pM M.obj),
        ObjectProperty.homMk (topMap (pM M.obj)),
        by apply ObjectProperty.hom_ext; exact (radMap_comp_radIncl _).symm,
        by apply ObjectProperty.hom_ext; exact (topProj_comp_topMap _).symm⟩
    have : IsIso (topMap (pM M.obj)) := hQM_topIso M.obj
    have : IsIso (ObjectProperty.homMk (topMap (pM M.obj)) : cTop (QM M.obj) ⟶ cTop M.obj) :=
      ⟨⟨ObjectProperty.homMk (inv (topMap (pM M.obj))),
        by apply ObjectProperty.hom_ext; exact IsIso.hom_inv_id (topMap (pM M.obj)),
        by apply ObjectProperty.hom_ext; exact IsIso.inv_hom_id (topMap (pM M.obj))⟩⟩
    have : IsIso ((H.mapShortComplex.map φ).τ₃) := by
      change IsIso (H.map (ObjectProperty.homMk (topMap (pM M.obj)) : cTop (QM M.obj) ⟶ cTop M.obj))
      infer_instance
    have hsq := E.isPushout_of_conflation_of_isIso₃ (H.mapShortComplex.map φ)
      (hRadC_conf (cQM M.obj)) (hRadC_conf M)
    have hcomp := E.conflation_comp_of_isPushout (hRadK_conf M.obj) (hRadC_conf (cQM M.obj)) hsq
    have hcomp_f : H.map (ObjectProperty.homMk (u'M M.obj) : cKM M.obj ⟶ cRad (QM M.obj)) ≫
        H.map (ObjectProperty.homMk (radIncl (QM M.obj)) : cRad (QM M.obj) ⟶ cQM M.obj) =
        H.map (ObjectProperty.homMk (uM M.obj) : cKM M.obj ⟶ cQM M.obj) := by
      rw [← H.map_comp]; rfl
    exact E.conflation_mk_of_eq hcomp hcomp_f rfl
  let γ_app (M : (addDProjProp A (m - 1)).FullSubcategory) : Φ.obj M.obj ≅ H.obj M :=
    let hp₁ := hdM_pair M.obj
    let hp₂ := E.isKernelCokernelPair _ (hC_conf M)
    { hom := hp₁.desc (H.map (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M)) (hHuM_pM M)
      inv := hp₂.desc (dM M.obj) (hdM_zero M.obj)
      hom_inv_id := by
        have := hp₁.epi_g
        apply (cancel_epi (dM M.obj)).mp
        rw [← Category.assoc, hp₁.g_desc, hp₂.g_desc, Category.comp_id]
      inv_hom_id := by
        have := hp₂.epi_g
        apply (cancel_epi (H.map (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M))).mp
        rw [← Category.assoc, hp₂.g_desc, hp₁.g_desc, Category.comp_id] }
  have hγ_app : ∀ M : (addDProjProp A (m - 1)).FullSubcategory,
      dM M.obj ≫ (γ_app M).hom = H.map (ObjectProperty.homMk (pM M.obj) : cQM M.obj ⟶ M) := fun M =>
    (hdM_pair M.obj).g_desc _ _
  let γ : (addDProjProp A (m - 1)).ι ⋙ Φ ≅ H :=
    NatIso.ofComponents γ_app fun {M N} h => by
      have := hdM_epi M.obj
      obtain ⟨t, ht⟩ := hLift h.hom
      apply (cancel_epi (dM M.obj)).mp
      change dM M.obj ≫ Φ_map h.hom ≫ (γ_app N).hom = dM M.obj ≫ (γ_app M).hom ≫ H.map h
      rw [← Category.assoc, hΦ_map_spec h.hom t ht, Category.assoc, hγ_app N,
        ← Category.assoc, hγ_app M, ← H.map_comp, ← H.map_comp]
      congr 1; apply ObjectProperty.hom_ext; exact ht
  -- Step 5: `Φ` is exact by Lemma 3.3 (`isConflationExact_of_radical_sequences`)!
  have hΦ_pM : ∀ M : FGModuleCat.{u} A, Φ.map (pM M) = (γ_app (cQM M)).hom ≫ dM M := fun M => by
    have := hdM_epi (QM M)
    apply (cancel_epi (dM (QM M))).mp
    have hlift_p : pM (QM M) ≫ pM M = pM (QM M) ≫ pM M := rfl
    change dM (QM M) ≫ Φ_map (pM M) = dM (QM M) ≫ (γ_app (cQM M)).hom ≫ dM M
    rw [hΦ_map_spec (pM M) (pM (QM M)) hlift_p, ← Category.assoc, hγ_app (cQM M)]
  have hΦ_exact : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ) := by
    apply isConflationExact_of_radical_sequences k E Φ
    intro M
    have hΦ_radK : E.Conflation ((ShortComplex.mk (u'M M) (radMap (pM M)) (by
        ext ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.mem_ker.mp hx)).map Φ) := by
      let S_C := ShortComplex.mk
        (ObjectProperty.homMk (u'M M) : cKM M ⟶ cRad (QM M))
        (ObjectProperty.homMk (radMap (pM M)) : cRad (QM M) ⟶ cRad M)
        (by apply ObjectProperty.hom_ext; ext ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.mem_ker.mp hx)
      let isoK : S_C.map ((addDProjProp A (m - 1)).ι ⋙ Φ) ≅ S_C.map H :=
        ShortComplex.mapNatIso S_C γ
      exact E.conflation_of_iso isoK.symm (hRadK_conf M)
    have hΦ_radQ : E.Conflation ((radShortComplex (QM M)).map Φ) := by
      let S_C := ShortComplex.mk
        (ObjectProperty.homMk (radIncl (QM M)) : cRad (QM M) ⟶ cQM M)
        (ObjectProperty.homMk (topProj (QM M)) : cQM M ⟶ cTop (QM M))
        (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj _)
      let isoQ : S_C.map ((addDProjProp A (m - 1)).ι ⋙ Φ) ≅ S_C.map H :=
        ShortComplex.mapNatIso S_C γ
      exact E.conflation_of_iso isoQ.symm (hRadC_conf (cQM M))
    have hΦ_cover : E.Conflation (ShortComplex.mk (Φ.map (uM M)) (Φ.map (pM M))
        (by rw [← Φ.map_comp, huM_pM M, Φ.map_zero])) := by
      let isoCov : ShortComplex.mk (Φ.map (uM M)) (Φ.map (pM M))
            (by rw [← Φ.map_comp, huM_pM M, Φ.map_zero]) ≅
          ShortComplex.mk (H.map (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M))
            (dM M) (hdM_zero M) :=
        ShortComplex.isoMk (γ_app (cKM M)) (γ_app (cQM M)) (Iso.refl _)
          (γ.hom.naturality (ObjectProperty.homMk (uM M) : cKM M ⟶ cQM M)).symm
          (by simp [hΦ_pM M])
      exact E.conflation_of_iso isoCov.symm (hdM_conf M)
    -- Push out `hΦ_radQ` along `Φ(radMap (pM M))`.
    have hInf_radQ : E.IsInflation ((radShortComplex (QM M)).map Φ).f := E.isInflation_f hΦ_radQ
    let gRad : ((radShortComplex (QM M)).map Φ).X₁ ⟶ Φ.obj (radObj M) := Φ.map (radMap (pM M))
    have : HasPushout ((radShortComplex (QM M)).map Φ).f gRad :=
      E.hasPushouts_inflations.hasPushout gRad hInf_radQ
    let W := pushout ((radShortComplex (QM M)).map Φ).f gRad
    let v : ((radShortComplex (QM M)).map Φ).X₂ ⟶ W := pushout.inl ((radShortComplex (QM M)).map Φ).f gRad
    let w : Φ.obj (radObj M) ⟶ W := pushout.inr ((radShortComplex (QM M)).map Φ).f gRad
    have hpo : IsPushout ((radShortComplex (QM M)).map Φ).f gRad v w :=
      IsPushout.of_hasPushout ((radShortComplex (QM M)).map Φ).f gRad
    have hW_cobase : E.Conflation (cobaseChange ((radShortComplex (QM M)).map Φ) hpo) :=
      E.conflation_cobaseChange hΦ_radQ hpo
    rw [cobaseChange_def ((radShortComplex (QM M)).map Φ) hpo] at hW_cobase
    have hW_u'v : (Φ.map (u'M M) ≫ Φ.map (radIncl (QM M))) ≫ v = 0 := by
      have hw' : Φ.map (radIncl (QM M)) ≫ v = Φ.map (radMap (pM M)) ≫ w := hpo.w
      have h0 : u'M M ≫ radMap (pM M) = 0 := by
        ext ⟨x, hx⟩; apply Subtype.ext; exact LinearMap.mem_ker.mp hx
      have hΦ0 : Φ.map (u'M M) ≫ Φ.map (radMap (pM M)) = 0 :=
        (Φ.map_comp _ _).symm.trans (by rw [h0, Φ.map_zero])
      exact (Category.assoc _ _ _).trans ((congrArg (Φ.map (u'M M) ≫ ·) hw').trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hΦ0).trans Limits.zero_comp)))
    have hW_comp : E.Conflation (ShortComplex.mk (Φ.map (u'M M) ≫ Φ.map (radIncl (QM M))) v hW_u'v) :=
      E.conflation_comp_of_isPushout hΦ_radK hΦ_radQ hpo
    have hW_uM_v : Φ.map (uM M) ≫ v = 0 := by
      have hfac : Φ.map (uM M) = Φ.map (u'M M) ≫ Φ.map (radIncl (QM M)) := by
        rw [← Φ.map_comp, huM_factor M]
      exact (congrArg (· ≫ v) hfac).trans hW_u'v
    have hW_comp' : E.Conflation (ShortComplex.mk (Φ.map (uM M)) v hW_uM_v) :=
      E.conflation_mk_of_eq hW_comp (by rw [← Φ.map_comp, huM_factor M]) rfl
    let hpW := E.isKernelCokernelPair _ hW_comp'
    let hpM := E.isKernelCokernelPair _ hΦ_cover
    have hv_epi : Epi v := hpW.epi_g
    have hpM_epi : Epi (Φ.map (pM M)) := hpM.epi_g
    let eW_hom : W ⟶ Φ.obj M := hpW.desc (Φ.map (pM M)) (by
      change Φ.map (uM M) ≫ Φ.map (pM M) = 0
      rw [← Φ.map_comp, huM_pM M, Φ.map_zero])
    let eW_inv : Φ.obj M ⟶ W := hpM.desc v hW_uM_v
    have heW_hom : v ≫ eW_hom = Φ.map (pM M) := hpW.g_desc _ _
    have heW_inv : Φ.map (pM M) ≫ eW_inv = v := hpM.g_desc _ _
    let eW : W ≅ Φ.obj M :=
      { hom := eW_hom
        inv := eW_inv
        hom_inv_id := by
          apply (cancel_epi v).mp
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eW_inv) heW_hom)).trans
            (heW_inv.trans (Category.comp_id _).symm)
        inv_hom_id := by
          apply (cancel_epi (Φ.map (pM M))).mp
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eW_hom) heW_inv)).trans
            (heW_hom.trans (Category.comp_id _).symm) }
    have hv_eW : v ≫ eW.hom = Φ.map (pM M) := heW_hom
    have hw_eW : w ≫ eW.hom = Φ.map (radIncl M) := by
      have : Epi gRad := (E.isKernelCokernelPair _ hΦ_radK).epi_g
      apply (cancel_epi gRad).mp
      rw [← Category.assoc, ← hpo.w, Category.assoc, hv_eW]
      change Φ.map (radIncl (QM M)) ≫ Φ.map (pM M) = Φ.map (radMap (pM M)) ≫ Φ.map (radIncl M)
      rw [← Φ.map_comp, ← Φ.map_comp, radMap_comp_radIncl]
    have hπ_eW : cobaseChangeπ ((radShortComplex (QM M)).map Φ) hpo ≫ Φ.map (topMap (pM M)) =
        eW.hom ≫ Φ.map (topProj M) := by
      apply (cancel_epi v).mp
      rw [← Category.assoc, inl_cobaseChangeπ ((radShortComplex (QM M)).map Φ) hpo,
        ← Category.assoc, hv_eW]
      change Φ.map (topProj (QM M)) ≫ Φ.map (topMap (pM M)) = Φ.map (pM M) ≫ Φ.map (topProj M)
      rw [← Φ.map_comp, ← Φ.map_comp, topProj_comp_topMap]
    let isoRad : ShortComplex.mk w (cobaseChangeπ ((radShortComplex (QM M)).map Φ) hpo)
          (inr_cobaseChangeπ ((radShortComplex (QM M)).map Φ) hpo) ≅
        (radShortComplex M).map Φ :=
      ShortComplex.isoMk (Iso.refl _) eW (Φ.mapIso (@asIso _ _ _ _ (topMap (pM M)) (hQM_topIso M)))
        (by change 𝟙 _ ≫ Φ.map (radIncl M) = w ≫ eW.hom; rw [Category.id_comp]; exact hw_eW.symm)
        (by change eW.hom ≫ Φ.map (topProj M) = cobaseChangeπ _ hpo ≫ Φ.map (topMap (pM M)); exact hπ_eW.symm)
    exact E.conflation_of_iso isoRad hW_cobase
  exact ⟨Φ, hΦ_add, hΦ_exact, ⟨γ⟩⟩

/-- **Lemma 3.4 (`k`-linear existence of extension)**: if in addition `𝒜` and `H` are `k`-linear,
then the exact additive extension `Φ : FGModuleCat A ⥤ 𝒜` from `extend_from_add_D_proj_additive`
is automatically `k`-linear. -/
theorem extend_from_add_D_proj
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] [Linear k 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (H : (addDProjProp A (m - 1)).FullSubcategory ⥤ 𝒜) [H.Additive] [H.Linear k]
    (hD : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
      (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
      (h3 : annPowRadProp A (m - 1) S.X₃) →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, annPowRad_le_addDProj (m - 1) _ h1⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₃, annPowRad_le_addDProj (m - 1) _ h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map H))
    (hQ : ∀ (Q : FGModuleCat.{u} A) [Projective Q], Indecomposable Q →
      E.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk (radIncl Q) :
          (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
        (ObjectProperty.homMk (topProj Q) :
          (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad (by omega) Q)⟩)
        (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map H)) :
    ∃ (Φ : FGModuleCat.{u} A ⥤ 𝒜) (_ : Φ.Additive) (_ : Φ.Linear k),
      (∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ)) ∧
      Nonempty ((addDProjProp A (m - 1)).ι ⋙ Φ ≅ H) := by
  obtain ⟨Φ, hΦ_add, hΦ_exact, ⟨γ⟩⟩ := extend_from_add_D_proj_additive k E hm hpow H hD hQ
  have hΦ_lin : Φ.Linear k :=
    { map_smul := fun {M N} f c => by
        obtain ⟨Q_M, p_M, hQM_proj, hQM_epi, _, _⟩ := exists_projectiveCover_fg M
        obtain ⟨Q_N, p_N, hQN_proj, hQN_epi, _, _⟩ := exists_projectiveCover_fg N
        have : Projective Q_M := hQM_proj
        have : Epi p_M := hQM_epi
        have : Epi p_N := hQN_epi
        let cQM : (addDProjProp A (m - 1)).FullSubcategory := ⟨Q_M, projective_mem_addDProj (m - 1) Q_M⟩
        let cQN : (addDProjProp A (m - 1)).FullSubcategory := ⟨Q_N, projective_mem_addDProj (m - 1) Q_N⟩
        have : Module.Finite A (LinearMap.ker p_M.hom.hom) := finite_submodule _
        let K_M : FGModuleCat.{u} A := FGModuleCat.of A (LinearMap.ker p_M.hom.hom)
        let u_M : K_M ⟶ Q_M := FGModuleCat.ofHom (LinearMap.ker p_M.hom.hom).subtype
        have hu_p : u_M ≫ p_M = 0 := by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx
        have hSE_M : (ShortComplex.mk u_M p_M hu_p).ShortExact := by
          rw [shortExact_iff_fg]
          exact ⟨fun a b h => Subtype.ext h, surjective_of_epi_fg p_M,
            fun x hx => ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩⟩
        have : Epi (Φ.map p_M) := (E.isKernelCokernelPair _ (hΦ_exact _ hSE_M)).epi_g
        let t : Q_M ⟶ Q_N := Projective.factorThru (p_M ≫ f) p_N
        have ht : t ≫ p_N = p_M ≫ f := Projective.factorThru_comp (p_M ≫ f) p_N
        have hΦ_t_smul : Φ.map (c • t) = c • Φ.map t := by
          have h1 : Φ.map (c • t) ≫ γ.hom.app cQN =
              γ.hom.app cQM ≫ H.map (ObjectProperty.homMk (c • t) : cQM ⟶ cQN) :=
            γ.hom.naturality (ObjectProperty.homMk (c • t) : cQM ⟶ cQN)
          have h2 : Φ.map t ≫ γ.hom.app cQN =
              γ.hom.app cQM ≫ H.map (ObjectProperty.homMk t : cQM ⟶ cQN) :=
            γ.hom.naturality (ObjectProperty.homMk t : cQM ⟶ cQN)
          have h3 : (ObjectProperty.homMk (c • t) : cQM ⟶ cQN) =
              c • (ObjectProperty.homMk t : cQM ⟶ cQN) := by
            apply ObjectProperty.hom_ext; rfl
          rw [h3, H.map_smul, Linear.comp_smul, ← h2, ← Linear.smul_comp] at h1
          exact (cancel_mono (γ.hom.app cQN)).mp h1
        apply (cancel_epi (Φ.map p_M)).mp
        calc Φ.map p_M ≫ Φ.map (c • f)
            = Φ.map (p_M ≫ (c • f)) := (Φ.map_comp _ _).symm
          _ = Φ.map ((c • t) ≫ p_N) := by
              rw [Linear.comp_smul (R := k), ← ht, Linear.smul_comp (R := k)]
          _ = Φ.map (c • t) ≫ Φ.map p_N := Φ.map_comp _ _
          _ = (c • Φ.map t) ≫ Φ.map p_N := by rw [hΦ_t_smul]
          _ = c • (Φ.map t ≫ Φ.map p_N) := Linear.smul_comp _ _ _ _ _ _
          _ = c • Φ.map (t ≫ p_N) := by rw [Φ.map_comp]
          _ = c • Φ.map (p_M ≫ f) := by rw [ht]
          _ = c • (Φ.map p_M ≫ Φ.map f) := by rw [Φ.map_comp]
          _ = Φ.map p_M ≫ (c • Φ.map f) := (Linear.comp_smul _ _ _ _ _ _).symm }
  exact ⟨Φ, hΦ_add, hΦ_lin, hΦ_exact, ⟨γ⟩⟩

/-- **Lemma 3.4 (bijection on natural transformations)**: For exact additive functors
`Φ, Φ' : FGModuleCat A ⥤ 𝒜`, every natural transformation `η₀ : Φ|_𝒞 ⟶ Φ'|_𝒞` on
`𝒞 = addDProjProp A (m - 1)` extends uniquely to a natural transformation `η : Φ ⟶ Φ'`. -/
theorem exists_unique_natTrans_of_restrict_addDProj
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (Φ Φ' : FGModuleCat.{u} A ⥤ 𝒜) [Φ.Additive] [Φ'.Additive]
    (hΦ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ))
    (_hΦ' : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ'))
    (η₀ : (addDProjProp A (m - 1)).ι ⋙ Φ ⟶ (addDProjProp A (m - 1)).ι ⋙ Φ') :
    ∃! η : Φ ⟶ Φ', Functor.whiskerLeft (addDProjProp A (m - 1)).ι η = η₀ := by
  choose QM pM hQM_proj hQM_epi hQM_ker _ using fun M : FGModuleCat.{u} A =>
    exists_projectiveCover_fg M
  let KM (M : FGModuleCat.{u} A) : FGModuleCat.{u} A :=
    haveI : Module.Finite A (LinearMap.ker (pM M).hom.hom) := finite_submodule _
    FGModuleCat.of A (LinearMap.ker (pM M).hom.hom)
  let uM (M : FGModuleCat.{u} A) : KM M ⟶ QM M :=
    FGModuleCat.ofHom (LinearMap.ker (pM M).hom.hom).subtype
  have hcov_se : ∀ M, (ShortComplex.mk (uM M) (pM M)
      (by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx)).ShortExact := fun M => by
    have : Epi (pM M) := hQM_epi M
    rw [shortExact_iff_fg]
    exact ⟨Subtype.val_injective, surjective_of_epi_fg (pM M),
      fun x hx => ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩⟩
  have hKM_mem : ∀ M, addDProjProp A (m - 1) (KM M) := fun M => by
    apply annPowRad_le_addDProj (m - 1)
    let u' : KM M ⟶ radObj (QM M) := FGModuleCat.ofHom (Submodule.inclusion (hQM_ker M))
    have : Mono u' := ConcreteCategory.mono_of_injective _ fun a b h =>
      Subtype.ext (show a.1 = b.1 from congrArg Subtype.val h)
    exact annPowRadProp_of_mono A (m - 1) u' (radObj_mem_annPowRad A hm hpow (QM M))
  have hQM_mem : ∀ M, addDProjProp A (m - 1) (QM M) := fun M =>
    @projective_mem_addDProj A _ (m - 1) (QM M) (hQM_proj M)
  have hpairΦ : ∀ M, IsKernelCokernelPair ((ShortComplex.mk (uM M) (pM M)
      (by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx)).map Φ) := fun M =>
    E.isKernelCokernelPair _ (hΦ _ (hcov_se M))
  let η_app (M : FGModuleCat.{u} A) : Φ.obj M ⟶ Φ'.obj M :=
    (hpairΦ M).desc (η₀.app ⟨QM M, hQM_mem M⟩ ≫ Φ'.map (pM M)) (by
      change Φ.map (uM M) ≫ η₀.app ⟨QM M, hQM_mem M⟩ ≫ Φ'.map (pM M) = 0
      rw [← Category.assoc]
      have hnat := η₀.naturality (ObjectProperty.homMk (uM M) :
        (⟨KM M, hKM_mem M⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶ ⟨QM M, hQM_mem M⟩)
      change Φ.map (uM M) ≫ η₀.app ⟨QM M, hQM_mem M⟩ =
        η₀.app ⟨KM M, hKM_mem M⟩ ≫ Φ'.map (uM M) at hnat
      rw [hnat, Category.assoc, ← Φ'.map_comp]
      have h0 : uM M ≫ pM M = 0 := by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx
      rw [h0, Φ'.map_zero, Limits.comp_zero])
  have hη_app : ∀ M, Φ.map (pM M) ≫ η_app M = η₀.app ⟨QM M, hQM_mem M⟩ ≫ Φ'.map (pM M) := fun M =>
    (hpairΦ M).g_desc _ _
  let η : Φ ⟶ Φ' :=
    { app := η_app
      naturality := fun {M N} h => by
        have : Projective (QM M) := hQM_proj M
        have : Epi (pM N) := hQM_epi N
        have : Epi (Φ.map (pM M)) := (hpairΦ M).epi_g
        let t : QM M ⟶ QM N := Projective.factorThru (pM M ≫ h) (pM N)
        have ht : t ≫ pM N = pM M ≫ h := Projective.factorThru_comp _ _
        apply (cancel_epi (Φ.map (pM M))).mp
        rw [← Category.assoc, ← Φ.map_comp, ← ht, Φ.map_comp, Category.assoc, hη_app N,
          ← Category.assoc]
        have hnat := η₀.naturality (ObjectProperty.homMk t :
          (⟨QM M, hQM_mem M⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶ ⟨QM N, hQM_mem N⟩)
        change Φ.map t ≫ η₀.app ⟨QM N, hQM_mem N⟩ =
          η₀.app ⟨QM M, hQM_mem M⟩ ≫ Φ'.map t at hnat
        rw [hnat, Category.assoc, ← Φ'.map_comp, ht, Φ'.map_comp, ← Category.assoc, ← hη_app M,
          Category.assoc] }
  refine ⟨η, ?_, fun η' hη' => ?_⟩
  · ext M
    have : Epi (Φ.map (pM M.obj)) := (hpairΦ M.obj).epi_g
    apply (cancel_epi (Φ.map (pM M.obj))).mp
    change Φ.map (pM M.obj) ≫ η_app M.obj = Φ.map (pM M.obj) ≫ η₀.app M
    rw [hη_app M.obj]
    exact (η₀.naturality (ObjectProperty.homMk (pM M.obj) :
      (⟨QM M.obj, hQM_mem M.obj⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶ M)).symm
  · ext M
    have : Epi (Φ.map (pM M)) := (hpairΦ M).epi_g
    apply (cancel_epi (Φ.map (pM M))).mp
    rw [η'.naturality (pM M)]
    have hQeq : η'.app (QM M) = η₀.app ⟨QM M, hQM_mem M⟩ :=
      congrArg (fun τ => τ.app ⟨QM M, hQM_mem M⟩) hη'
    rw [hQeq, ← hη_app M]

/-- Corollary of Lemma 3.4: a natural isomorphism on `addDProjProp A (m - 1)` between exact
additive functors on `FGModuleCat A` extends to a natural isomorphism on all of `FGModuleCat A`. -/
theorem exists_natIso_of_restrict_addDProj
    [IsArtinianRing A]
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    (E : TauCeti.ExactStructure 𝒜)
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (Φ Φ' : FGModuleCat.{u} A ⥤ 𝒜) [Φ.Additive] [Φ'.Additive]
    (hΦ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ))
    (hΦ' : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E.Conflation (S.map Φ'))
    (η₀ : (addDProjProp A (m - 1)).ι ⋙ Φ ≅ (addDProjProp A (m - 1)).ι ⋙ Φ') :
    ∃ β : Φ ≅ Φ', Functor.whiskerLeft (addDProjProp A (m - 1)).ι β.hom = η₀.hom := by
  obtain ⟨η, hη, _⟩ :=
    exists_unique_natTrans_of_restrict_addDProj E hm hpow Φ Φ' hΦ hΦ' η₀.hom
  obtain ⟨ζ, hζ, _⟩ :=
    exists_unique_natTrans_of_restrict_addDProj E hm hpow Φ' Φ hΦ' hΦ η₀.inv
  obtain ⟨_, _, hid₁⟩ :=
    exists_unique_natTrans_of_restrict_addDProj E hm hpow Φ Φ hΦ hΦ (𝟙 _)
  obtain ⟨_, _, hid₂⟩ :=
    exists_unique_natTrans_of_restrict_addDProj E hm hpow Φ' Φ' hΦ' hΦ' (𝟙 _)
  have h1 : η ≫ ζ = 𝟙 Φ := by
    have hA := hid₁ (η ≫ ζ) (by dsimp only; rw [Functor.whiskerLeft_comp, hη, hζ, Iso.hom_inv_id])
    have hB := hid₁ (𝟙 Φ) (Functor.whiskerLeft_id _)
    exact hA.trans hB.symm
  have h2 : ζ ≫ η = 𝟙 Φ' := by
    have hA := hid₂ (ζ ≫ η) (by dsimp only; rw [Functor.whiskerLeft_comp, hζ, hη, Iso.inv_hom_id])
    have hB := hid₂ (𝟙 Φ') (Functor.whiskerLeft_id _)
    exact hA.trans hB.symm
  exact ⟨⟨η, ζ, h1, h2⟩, hη⟩

end Lemma34

end ExactCategoriesProjectiveInjective.Approximations
