module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import ExactCategoriesProjectiveInjective.Bimodule.SplitAlgebra
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
public import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Radical sequences, Loewy truncation, and projective covers over finite-dimensional algebras

This file provides the module-theoretic infrastructure over a left Artinian ring `A` (in
particular, any finite-dimensional `k`-algebra) used in the radical-sequence lifting theorem
(Section 3.2):

* The radical `rad M = J(A) • M` and top `top M = M / rad M` as functorial constructions in
  `FGModuleCat A`, together with the short exact radical sequence `0 → rad M → M → top M → 0`
  and quotient/splitting lemmas for Lemma 3.3.
* The Loewy length `loewyLength A`, semisimplicity when `loewyLength A ≤ 1`, and truncation
  to `A₀ = A / J(A)^(m - 1)` when `m ≥ 2` (preserving splitness and reducing Loewy length).
* Projective covers in `FGModuleCat A` (via `TauCeti.exists_isProjectiveCover_of_isSemiperfectRing`)
  and the split decomposition `End_A(Q) = k · 1_Q ⊕ {f | im f ≤ rad Q}` for indecomposable
  projective modules `Q`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Modules

universe u

section Helpers

/-- Over a left Noetherian ring, every submodule of a finitely generated module is finitely
generated as a module. -/
theorem finite_submodule {A : Type u} [Ring A] [IsNoetherianRing A]
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M] (X : Submodule A M) :
    Module.Finite A X :=
  Module.Finite.iff_fg.mpr (IsNoetherian.noetherian X)

/-- Over any ring, an injective linear map into a semisimple module admits a linear retraction. -/
theorem exists_leftInverse_of_injective_semisimple {A M N : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [IsSemisimpleModule A N]
    (f : M →ₗ[A] N) (hf : Function.Injective f) :
    ∃ r : N →ₗ[A] M, r.comp f = LinearMap.id := by
  obtain ⟨W, hW⟩ := exists_isCompl (LinearMap.range f)
  let e : (LinearMap.range f × W) ≃ₗ[A] N := Submodule.prodEquivOfIsCompl _ _ hW
  let eRange : M ≃ₗ[A] LinearMap.range f := LinearEquiv.ofInjective f hf
  refine ⟨eRange.symm.toLinearMap.comp ((LinearMap.fst A _ _).comp e.symm.toLinearMap), ?_⟩
  ext x
  have h1 : e.symm (f x) = (eRange x, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    symm
    change (eRange x : N) + (0 : W) = f x
    simp [eRange]
  simp [h1]

/-- An epimorphism in `FGModuleCat A` is surjective on underlying elements. -/
theorem surjective_of_epi_fg {A : Type u} [Ring A] [IsNoetherianRing A]
    {X Y : FGModuleCat.{u} A} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom := by
  let q : Y ⟶ FGModuleCat.of A (Y.obj ⧸ LinearMap.range f.hom.hom) :=
    FGModuleCat.ofHom (LinearMap.range f.hom.hom).mkQ
  have h0 : f ≫ q = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  have hq0 : q = 0 := (cancel_epi f).mp (h0.trans (Limits.comp_zero).symm)
  intro y
  have hy0 : (LinearMap.range f.hom.hom).mkQ y = 0 :=
    congrArg (fun g : Y ⟶ _ => g.hom.hom y) hq0
  exact (Submodule.Quotient.mk_eq_zero _).mp hy0

/-- Elementwise characterization of `ShortExact` in `FGModuleCat A` over a left Noetherian ring. -/
theorem shortExact_iff_fg {A : Type u} [Ring A] [IsNoetherianRing A]
    (S : ShortComplex (FGModuleCat.{u} A)) :
    S.ShortExact ↔
      Function.Injective S.f.hom.hom ∧
      Function.Surjective S.g.hom.hom ∧
      ∀ x : S.X₂.obj, S.g.hom.hom x = 0 → ∃ y : S.X₁.obj, S.f.hom.hom y = x := by
  constructor
  · intro hS
    have : Mono S.f := hS.mono_f
    have : Epi S.g := hS.epi_g
    refine ⟨FGModuleCat.injective_of_mono S.f, surjective_of_epi_fg S.g, fun x hx => ?_⟩
    let k : FGModuleCat.of A A ⟶ S.X₂ := FGModuleCat.ofHom (LinearMap.toSpanSingleton A S.X₂.obj x)
    have hk : k ≫ S.g = 0 := by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext; intro a
      change S.g.hom.hom (a • x) = 0
      rw [map_smul, hx, smul_zero]
    let l : FGModuleCat.of A A ⟶ S.X₁ := hS.exact.lift k hk
    refine ⟨l.hom.hom 1, ?_⟩
    have hcomp := congrArg (fun φ : FGModuleCat.of A A ⟶ S.X₂ => φ.hom.hom 1) (hS.exact.lift_f k hk)
    exact hcomp.trans (one_smul A x)
  · rintro ⟨hinj, hsurj, hex⟩
    have hMono : Mono S.f := ConcreteCategory.mono_of_injective S.f hinj
    have hEpi : Epi S.g := ConcreteCategory.epi_of_surjective S.g hsurj
    refine ShortComplex.ShortExact.mk' ?_ hMono hEpi
    refine S.exact_of_f_is_kernel ?_
    refine KernelFork.IsLimit.ofι _ _ (fun {W} k hk => ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm => ?_)
    · let liftFun (w : W.obj) : S.X₁.obj :=
        (hex (k.hom.hom w) (by
          have := congrArg (fun φ : W ⟶ S.X₃ => φ.hom.hom w) hk
          simpa using this)).choose
      have hlift (w : W.obj) : S.f.hom.hom (liftFun w) = k.hom.hom w :=
        (hex (k.hom.hom w) (by
          have := congrArg (fun φ : W ⟶ S.X₃ => φ.hom.hom w) hk
          simpa using this)).choose_spec
      refine FGModuleCat.ofHom
        { toFun := liftFun
          map_add' := fun w₁ w₂ => hinj (by
            rw [hlift, map_add, map_add, hlift, hlift])
          map_smul' := fun a w => hinj (by
            rw [hlift, map_smul, map_smul, hlift]; rfl) }
    · ext w
      exact (hex (k.hom.hom w) (by
        have := congrArg (fun φ : W ⟶ S.X₃ => φ.hom.hom w) hk; simpa using this)).choose_spec
    · apply (cancel_mono S.f).mp
      rw [hm]
      ext w
      exact ((hex (k.hom.hom w) (by
        have := congrArg (fun φ : W ⟶ S.X₃ => φ.hom.hom w) hk; simpa using this)).choose_spec).symm

end Helpers

/-! ### 1. Radical and Top in `FGModuleCat A` -/

section RadicalAndTop

variable {A : Type u} [Ring A]

/-- The radical submodule `J(A) • M` of a finitely generated `A`-module `M`. -/
def moduleRad (M : FGModuleCat.{u} A) : Submodule A M.obj :=
  Ring.jacobson A • (⊤ : Submodule A M.obj)

/-- Every `A`-linear map maps `moduleRad M` into `moduleRad N`. -/
theorem map_moduleRad_le {M N : FGModuleCat.{u} A} (f : M ⟶ N) :
    Submodule.map f.hom.hom (moduleRad M) ≤ moduleRad N := by
  change Submodule.map f.hom.hom (Ring.jacobson A • ⊤) ≤ Ring.jacobson A • ⊤
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- A surjective morphism sends `moduleRad M` onto `moduleRad N`. -/
theorem map_moduleRad_eq_of_surjective {M N : FGModuleCat.{u} A} (f : M ⟶ N)
    (hf : Function.Surjective f.hom.hom) :
    Submodule.map f.hom.hom (moduleRad M) = moduleRad N := by
  change Submodule.map f.hom.hom (Ring.jacobson A • ⊤) = Ring.jacobson A • ⊤
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- The top object `top M = M ⧸ rad M` in `FGModuleCat A`. -/
noncomputable def topObj (M : FGModuleCat.{u} A) : FGModuleCat.{u} A :=
  FGModuleCat.of A (M.obj ⧸ moduleRad M)

/-- The canonical projection `M ↠ top M`. -/
noncomputable def topProj (M : FGModuleCat.{u} A) : M ⟶ topObj M :=
  FGModuleCat.ofHom (moduleRad M).mkQ

instance epi_topProj (M : FGModuleCat.{u} A) : Epi (topProj M) :=
  ConcreteCategory.epi_of_surjective _ (Submodule.mkQ_surjective _)

/-- The map induced by `f : M ⟶ N` on tops `top M ⟶ top N`. -/
noncomputable def topMap {M N : FGModuleCat.{u} A} (f : M ⟶ N) : topObj M ⟶ topObj N :=
  FGModuleCat.ofHom (Submodule.mapQ (moduleRad M) (moduleRad N) f.hom.hom
    (Submodule.map_le_iff_le_comap.mp (map_moduleRad_le f)))

@[reassoc (attr := simp)]
theorem topProj_comp_topMap {M N : FGModuleCat.{u} A} (f : M ⟶ N) :
    topProj M ≫ topMap f = f ≫ topProj N := by
  ext x; rfl

@[simp] theorem topMap_id (M : FGModuleCat.{u} A) : topMap (𝟙 M) = 𝟙 (topObj M) := by
  ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl

@[simp] theorem topMap_comp {L M N : FGModuleCat.{u} A} (f : L ⟶ M) (g : M ⟶ N) :
    topMap (f ≫ g) = topMap f ≫ topMap g := by
  ext x; induction x using Submodule.Quotient.induction_on with | H m => rfl

/-- If `X ≤ rad M`, the quotient map `M ↠ M ⧸ X` induces an isomorphism `top M ≅ top (M ⧸ X)`. -/
theorem isIso_topMap_mkQ_of_le_rad (M : FGModuleCat.{u} A) {X : Submodule A M.obj}
    (hX : X ≤ moduleRad M) :
    IsIso (topMap (FGModuleCat.ofHom X.mkQ : M ⟶ FGModuleCat.of A (M.obj ⧸ X))) := by
  let q : M ⟶ FGModuleCat.of A (M.obj ⧸ X) := FGModuleCat.ofHom X.mkQ
  have hbij : Function.Bijective (topMap q).hom.hom := by
    constructor
    · intro a b hab
      induction a using Submodule.Quotient.induction_on with | H x =>
      induction b using Submodule.Quotient.induction_on with | H y =>
      have hsub : X.mkQ (x - y) ∈ moduleRad (FGModuleCat.of A (M.obj ⧸ X)) := by
        rw [map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr hab)
      rw [← map_moduleRad_eq_of_surjective q X.mkQ_surjective] at hsub
      obtain ⟨r, hr, hrx⟩ := hsub
      have hker : x - y - r ∈ X :=
        (Submodule.Quotient.mk_eq_zero X).mp (by
          change X.mkQ (x - y - r) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr hrx.symm)
      have hmem : x - y ∈ moduleRad M := by
        have := (moduleRad M).add_mem (hX hker) hr
        rwa [sub_add_cancel] at this
      exact (Submodule.Quotient.eq (moduleRad M)).mpr hmem
    · intro y
      induction y using Submodule.Quotient.induction_on with | H u =>
      obtain ⟨m, rfl⟩ := X.mkQ_surjective u
      exact ⟨(moduleRad M).mkQ m, rfl⟩
  let e : (topObj M).obj ≃ₗ[A] (topObj (FGModuleCat.of A (M.obj ⧸ X))).obj :=
    LinearEquiv.ofBijective (topMap q).hom.hom hbij
  exact ⟨⟨FGModuleCat.ofHom e.symm.toLinearMap,
    by ext x; exact e.symm_apply_apply x,
    by ext y; exact e.apply_symm_apply y⟩⟩

variable [IsArtinianRing A]

/-- Over a left Artinian ring `A`, `J(A) • M` equals `Module.jacobson A M`. -/
theorem moduleRad_eq_jacobson (M : FGModuleCat.{u} A) :
    moduleRad M = Module.jacobson A M.obj := by
  apply le_antisymm
  · exact Ring.jacobson_smul_top_le A M.obj
  · have : IsSemisimpleModule A (M.obj ⧸ moduleRad M) :=
      TauCeti.isSemisimpleModule_quotient_jacobson_smul_top A M.obj
    have hle := IsSemisimpleModule.jacobson_le_ker A A M.obj (M.obj ⧸ moduleRad M)
      (moduleRad M).mkQ
    rwa [Submodule.ker_mkQ] at hle

/-- The top `M ⧸ rad M` is a semisimple `A`-module. -/
theorem isSemisimple_top (M : FGModuleCat.{u} A) :
    IsSemisimpleModule A (M.obj ⧸ moduleRad M) :=
  TauCeti.isSemisimpleModule_quotient_jacobson_smul_top A M.obj

/-- The radical object `rad M` in `FGModuleCat A`. -/
noncomputable def radObj (M : FGModuleCat.{u} A) : FGModuleCat.{u} A :=
  haveI : Module.Finite A (moduleRad M) := finite_submodule (moduleRad M)
  FGModuleCat.of A (moduleRad M)

/-- The canonical inclusion `rad M ↪ M`. -/
noncomputable def radIncl (M : FGModuleCat.{u} A) : radObj M ⟶ M :=
  FGModuleCat.ofHom (moduleRad M).subtype

instance mono_radIncl (M : FGModuleCat.{u} A) : Mono (radIncl M) :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective

@[reassoc (attr := simp)]
theorem radIncl_comp_topProj (M : FGModuleCat.{u} A) : radIncl M ≫ topProj M = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero (moduleRad M)).mpr x.2

/-- The radical short complex `0 → rad M → M → top M → 0`. -/
noncomputable def radShortComplex (M : FGModuleCat.{u} A) : ShortComplex (FGModuleCat.{u} A) :=
  ShortComplex.mk (radIncl M) (topProj M) (radIncl_comp_topProj M)

/-- Every submodule `X ≤ M` defines a short exact sequence `0 → X → M → M ⧸ X → 0` in `FGModuleCat A`. -/
theorem shortExact_submodule_quotient (M : FGModuleCat.{u} A) (X : Submodule A M.obj) :
    haveI : Module.Finite A X := finite_submodule X
    (ShortComplex.mk
      (FGModuleCat.ofHom X.subtype : FGModuleCat.of A X ⟶ M)
      (FGModuleCat.ofHom X.mkQ : M ⟶ FGModuleCat.of A (M.obj ⧸ X))
      (by ext x; exact (Submodule.Quotient.mk_eq_zero X).mpr x.2)).ShortExact := by
  have : Module.Finite A X := finite_submodule X
  rw [shortExact_iff_fg]
  refine ⟨Subtype.val_injective, X.mkQ_surjective, fun m hm => ?_⟩
  exact ⟨⟨m, (Submodule.Quotient.mk_eq_zero X).mp hm⟩, rfl⟩

/-- The radical short complex `0 → rad M → M → top M → 0` is short exact. -/
theorem radShortComplex_shortExact (M : FGModuleCat.{u} A) :
    (radShortComplex M).ShortExact :=
  shortExact_submodule_quotient M (moduleRad M)

/-- The restriction of `f : M ⟶ N` to radicals `rad M ⟶ rad N`. -/
noncomputable def radMap {M N : FGModuleCat.{u} A} (f : M ⟶ N) : radObj M ⟶ radObj N :=
  FGModuleCat.ofHom (f.hom.hom.restrict fun _ hx => map_moduleRad_le f ⟨_, hx, rfl⟩)

@[reassoc (attr := simp)]
theorem radMap_comp_radIncl {M N : FGModuleCat.{u} A} (f : M ⟶ N) :
    radMap f ≫ radIncl N = radIncl M ≫ f := by
  ext x; rfl

@[simp] theorem radMap_id (M : FGModuleCat.{u} A) : radMap (𝟙 M) = 𝟙 (radObj M) := by ext x; rfl

@[simp] theorem radMap_comp {L M N : FGModuleCat.{u} A} (f : L ⟶ M) (g : M ⟶ N) :
    radMap (f ≫ g) = radMap f ≫ radMap g := by ext x; rfl

/-- If `X ≤ rad M`, then `0 → X → rad M → rad (M ⧸ X) → 0` is short exact. -/
theorem rad_quotient_shortExact_of_le_rad (M : FGModuleCat.{u} A) {X : Submodule A M.obj}
    (hX : X ≤ moduleRad M) :
    haveI : Module.Finite A X := finite_submodule X
    let q : M ⟶ FGModuleCat.of A (M.obj ⧸ X) := FGModuleCat.ofHom X.mkQ
    let incX : FGModuleCat.of A X ⟶ radObj M := FGModuleCat.ofHom (Submodule.inclusion hX)
    (ShortComplex.mk incX (radMap q) (by
      ext x; apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero X).mpr x.2)).ShortExact := by
  have : Module.Finite A X := finite_submodule X
  let q : M ⟶ FGModuleCat.of A (M.obj ⧸ X) := FGModuleCat.ofHom X.mkQ
  let incX : FGModuleCat.of A X ⟶ radObj M := FGModuleCat.ofHom (Submodule.inclusion hX)
  rw [shortExact_iff_fg]
  refine ⟨fun a b h => Subtype.ext (congrArg (fun z : (radObj M).obj => z.1) h), fun ⟨y, hy⟩ => ?_, fun ⟨m, hm⟩ h0 => ?_⟩
  · rw [← map_moduleRad_eq_of_surjective q X.mkQ_surjective] at hy
    obtain ⟨m, hm, hmy⟩ := hy
    exact ⟨⟨m, hm⟩, Subtype.ext hmy⟩
  · have hmem : m ∈ X := (Submodule.Quotient.mk_eq_zero X).mp (congrArg Subtype.val h0)
    exact ⟨⟨m, hmem⟩, rfl⟩

/-- If `X ⊓ rad M = ⊥`, then the inclusion `X ↪ M` is a split monomorphism in `FGModuleCat A`. -/
theorem isSplitMono_of_disjoint_rad (M : FGModuleCat.{u} A) {X : Submodule A M.obj}
    (hdisj : X ⊓ moduleRad M = ⊥) :
    haveI : Module.Finite A X := finite_submodule X
    IsSplitMono (FGModuleCat.ofHom X.subtype : FGModuleCat.of A X ⟶ M) := by
  have : Module.Finite A X := finite_submodule X
  have : IsSemisimpleModule A (M.obj ⧸ moduleRad M) := isSemisimple_top M
  let f : X →ₗ[A] M.obj ⧸ moduleRad M := (moduleRad M).mkQ.comp X.subtype
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨x, hx⟩ h0
    have hxrad : x ∈ moduleRad M := (Submodule.Quotient.mk_eq_zero _).mp h0
    have hbot : x ∈ (⊥ : Submodule A M.obj) := hdisj ▸ ⟨hx, hxrad⟩
    exact Subtype.ext hbot
  obtain ⟨r, hr⟩ := exists_leftInverse_of_injective_semisimple f hfinj
  refine ⟨⟨FGModuleCat.ofHom (r.comp (moduleRad M).mkQ), ?_⟩⟩
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun hr x)

/-- For a nonzero finite-dimensional module `M`, `rad M < M` (Nakayama's lemma). -/
theorem moduleRad_lt_top {M : FGModuleCat.{u} A} (hM : ¬ IsZero M) :
    moduleRad M < ⊤ := by
  have hnt : Nontrivial M.obj := by
    rw [nontrivial_iff_exists_ne (0 : M.obj)]
    by_contra hall
    push Not at hall
    apply hM
    rw [Limits.IsZero.iff_id_eq_zero]
    ext x
    exact hall x
  rw [moduleRad_eq_jacobson]
  exact Module.jacobson_lt_top A M.obj

/-- The `k`-dimension of `rad M` is strictly less than that of `M` when `M` is nonzero. -/
theorem finrank_radObj_lt {k : Type u} [Field k] [Algebra k A] [Module.Finite k A]
    {M : FGModuleCat.{u} A} (hM : ¬ IsZero M) :
    letI : Module k M.obj := Module.compHom M.obj (algebraMap k A)
    letI : Module k (radObj M).obj := Module.compHom (radObj M).obj (algebraMap k A)
    Module.finrank k (radObj M).obj < Module.finrank k M.obj := by
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k A)
  have : IsScalarTower k A M.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k A c) • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k M.obj := Module.Finite.trans A M.obj
  let Rk : Submodule k M.obj := (moduleRad M).restrictScalars k
  have hne : Rk ≠ ⊤ := fun htop =>
    (moduleRad_lt_top hM).ne (top_le_iff.mp fun x _ => by
      have : x ∈ Rk := by rw [htop]; trivial
      exact this)
  exact Submodule.finrank_lt hne

end RadicalAndTop

/-! ### 2. Loewy length and truncation to `A ⧸ J(A)^(m - 1)` -/

section LoewyTruncation

variable (A : Type u) [Ring A]

/-- The truncated algebra `A ⧸ J(A)^r`. -/
abbrev quotPowRad (r : ℕ) : Type u :=
  A ⧸ ((Ring.jacobson A) ^ r : Ideal A)

instance instTwoSidedPowRad (r : ℕ) : ((Ring.jacobson A) ^ r : Ideal A).IsTwoSided :=
  inferInstance

noncomputable instance instAlgebraQuotPowRad {k : Type u} [Field k] [Algebra k A] (r : ℕ) :
    Algebra k (quotPowRad A r) :=
  Ideal.Quotient.algebra k

instance instFiniteQuotPowRad {k : Type u} [Field k] [Algebra k A] [Module.Finite k A] (r : ℕ) :
    Module.Finite k (quotPowRad A r) :=
  Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k ((Ring.jacobson A) ^ r)).toLinearMap
    Ideal.Quotient.mk_surjective

/-- The property of `A`-modules annihilated by `J(A)^r`. -/
def annPowRadProp (r : ℕ) : ObjectProperty (FGModuleCat.{u} A) :=
  fun M => ∀ a ∈ (Ring.jacobson A) ^ r, ∀ m : M.obj, a • m = 0

instance annPowRadProp_isClosedUnderIsomorphisms (r : ℕ) :
    (annPowRadProp A r).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX a ha y := by
    have h1 := congrArg e.hom.hom.hom (hX a ha (e.inv.hom.hom y))
    rw [map_smul, map_zero] at h1
    have h2 : e.hom.hom.hom (e.inv.hom.hom y) = y :=
      congrArg (fun g : Y ⟶ Y => g.hom.hom y) e.inv_hom_id
    rwa [h2] at h1

theorem annPowRadProp_zero (r : ℕ) : annPowRadProp A r (0 : FGModuleCat.{u} A) := fun _ _ m => by
  have h0 : 𝟙 (0 : FGModuleCat.{u} A) = 0 := Limits.IsZero.eq_of_src (Limits.isZero_zero _) _ _
  have hm : m = 0 := congrArg (fun g : (0 : FGModuleCat.{u} A) ⟶ _ => g.hom.hom m) h0
  rw [hm, smul_zero]

theorem annPowRadProp_biprod (r : ℕ) {X Y : FGModuleCat.{u} A}
    (hX : annPowRadProp A r X) (hY : annPowRadProp A r Y) :
    annPowRadProp A r (X ⊞ Y) := by
  intro a ha z
  let e := FGModuleCat.biprodIsoProd X Y
  apply (FGModuleCat.isoToLinearEquiv e).injective
  rw [map_smul, map_zero]
  ext
  · exact hX a ha (e.hom.hom.hom z).1
  · exact hY a ha (e.hom.hom.hom z).2

theorem annPowRadProp_of_mono (r : ℕ) {X Y : FGModuleCat.{u} A} (f : X ⟶ Y) [Mono f]
    (hY : annPowRadProp A r Y) : annPowRadProp A r X := fun a ha x =>
  FGModuleCat.injective_of_mono f (by rw [map_smul, hY a ha, map_zero])

/-- Quotienting by `J(A)^r` on an `A`-module `M` produces an object of `annPowRadProp A r`. -/
noncomputable def truncObj (r : ℕ) (M : FGModuleCat.{u} A) : FGModuleCat.{u} A :=
  FGModuleCat.of A (M.obj ⧸ ((Ring.jacobson A) ^ r • (⊤ : Submodule A M.obj)))

noncomputable def truncProj (r : ℕ) (M : FGModuleCat.{u} A) : M ⟶ truncObj A r M :=
  FGModuleCat.ofHom ((Ring.jacobson A) ^ r • (⊤ : Submodule A M.obj)).mkQ

instance epi_truncProj (r : ℕ) (M : FGModuleCat.{u} A) : Epi (truncProj A r M) :=
  ConcreteCategory.epi_of_surjective _ (Submodule.mkQ_surjective _)

theorem truncObj_mem_annPowRad (r : ℕ) (M : FGModuleCat.{u} A) :
    annPowRadProp A r (truncObj A r M) := by
  intro a ha y
  induction y using Submodule.Quotient.induction_on with | H m =>
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial)

/-- Every morphism from `M` to an object `N ∈ annPowRadProp A r` factors uniquely through
`truncProj A r M`. -/
theorem exists_unique_factor_truncProj (r : ℕ) {M N : FGModuleCat.{u} A}
    (hN : annPowRadProp A r N) (f : M ⟶ N) :
    ∃! g : truncObj A r M ⟶ N, truncProj A r M ≫ g = f := by
  have hle : (Ring.jacobson A) ^ r • (⊤ : Submodule A M.obj) ≤ LinearMap.ker f.hom.hom := by
    rw [Submodule.smul_le]
    intro a ha m _
    rw [LinearMap.mem_ker, map_smul, hN a ha]
  refine ⟨FGModuleCat.ofHom (Submodule.liftQ _ f.hom.hom hle), by ext m; rfl, fun g hg => ?_⟩
  have : Epi (truncProj A r M) := epi_truncProj A r M
  exact (cancel_epi (truncProj A r M)).mp (hg.trans (by ext m; rfl : truncProj A r M ≫ _ = f).symm)

/-- Wrapper type carrying the restricted `A`-module structure on a `quotPowRad A r`-module. -/
structure RestrictQuotCarrier (A : Type u) [Ring A] (r : ℕ) (M : Type u) where
  val : M

namespace RestrictQuotCarrier

variable {A}

instance {r : ℕ} {M : Type u} [AddCommGroup M] : AddCommGroup (RestrictQuotCarrier A r M) :=
  (show RestrictQuotCarrier A r M ≃ M from ⟨val, mk, fun _ => rfl, fun _ => rfl⟩).addCommGroup

instance {r : ℕ} {M : Type u} [AddCommGroup M] [Module (quotPowRad A r) M] :
    Module A (RestrictQuotCarrier A r M) where
  smul a x := ⟨Ideal.Quotient.mk ((Ring.jacobson A) ^ r) a • x.val⟩
  one_smul x := congrArg mk (by rw [map_one, one_smul])
  mul_smul a b x := congrArg mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero a := congrArg mk (smul_zero _)
  smul_add a x y := congrArg mk (smul_add _ x.val y.val)
  add_smul a b x := congrArg mk (by rw [map_add, add_smul]; rfl)
  zero_smul x := congrArg mk (by rw [map_zero, zero_smul])

instance {r : ℕ} {M : Type u} [AddCommGroup M] [Module (quotPowRad A r) M]
    [Module.Finite (quotPowRad A r) M] :
    Module.Finite A (RestrictQuotCarrier A r M) := by
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family (R := quotPowRad A r)).mp
    (Module.Finite.fg_top (R := quotPowRad A r) (M := M))
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨n, fun i => ⟨v i⟩, eq_top_iff.mpr fun ⟨m⟩ _ => ?_⟩
  have hmem : ∀ x : M, x ∈ Submodule.span (quotPowRad A r) (Set.range v) →
      (⟨x⟩ : RestrictQuotCarrier A r M) ∈ Submodule.span A (Set.range fun i => (⟨v i⟩ : RestrictQuotCarrier A r M)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul q y _ hy =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Submodule.smul_mem _ a hy
  exact hmem m (by rw [hv]; trivial)

end RestrictQuotCarrier

/-- Wrapper type carrying the descended `quotPowRad A r`-module structure on an `A`-module in
`annPowRadProp A r`. -/
structure LiftQuotCarrier (A : Type u) [Ring A] (r : ℕ) (M : (annPowRadProp A r).FullSubcategory) where
  val : M.obj.obj

namespace LiftQuotCarrier

variable {A}

instance {r : ℕ} (M : (annPowRadProp A r).FullSubcategory) :
    AddCommGroup (LiftQuotCarrier A r M) :=
  (show LiftQuotCarrier A r M ≃ M.obj.obj from ⟨val, mk, fun _ => rfl, fun _ => rfl⟩).addCommGroup

noncomputable instance {r : ℕ} (M : (annPowRadProp A r).FullSubcategory) :
    Module (quotPowRad A r) (LiftQuotCarrier A r M) :=
  let mkEnd (a : A) : Module.End ℤ (LiftQuotCarrier A r M) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun x => ⟨a • x.val⟩
        map_zero' := congrArg mk (smul_zero a)
        map_add' := fun x y => congrArg mk (smul_add a x.val y.val) }
  let hom : quotPowRad A r →+* Module.End ℤ (LiftQuotCarrier A r M) :=
    Ideal.Quotient.lift ((Ring.jacobson A) ^ r)
      { toFun := mkEnd
        map_one' := LinearMap.ext fun x => congrArg mk (one_smul A x.val)
        map_mul' := fun a b => LinearMap.ext fun x => congrArg mk (mul_smul a b x.val)
        map_zero' := LinearMap.ext fun x => congrArg mk (zero_smul A x.val)
        map_add' := fun a b => LinearMap.ext fun x => congrArg mk (add_smul a b x.val) }
      (fun a ha => LinearMap.ext fun x => congrArg mk (M.property a ha x.val))
  Module.compHom (LiftQuotCarrier A r M) hom

instance {r : ℕ} (M : (annPowRadProp A r).FullSubcategory) :
    Module.Finite (quotPowRad A r) (LiftQuotCarrier A r M) := by
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family (R := A)).mp
    (Module.Finite.fg_top (R := A) (M := M.obj.obj))
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨n, fun i => ⟨v i⟩, eq_top_iff.mpr fun ⟨m⟩ _ => ?_⟩
  have hmem : ∀ x : M.obj.obj, x ∈ Submodule.span A (Set.range v) →
      (⟨x⟩ : LiftQuotCarrier A r M) ∈
        Submodule.span (quotPowRad A r) (Set.range fun i => (⟨v i⟩ : LiftQuotCarrier A r M)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul a y _ hy =>
      exact Submodule.smul_mem _ (Ideal.Quotient.mk ((Ring.jacobson A) ^ r) a) hy
  exact hmem m (by rw [hv]; trivial)

end LiftQuotCarrier

/-- Restriction of scalars from `A ⧸ J(A)^r` to `A` as an additive `k`-linear functor
`FGModuleCat (quotPowRad A r) ⥤ FGModuleCat A`. -/
noncomputable def restrictQuotPowRad (r : ℕ) :
    FGModuleCat.{u} (quotPowRad A r) ⥤ FGModuleCat.{u} A where
  obj M := FGModuleCat.of A (RestrictQuotCarrier A r M.obj)
  map f := FGModuleCat.ofHom
    { toFun := fun x => ⟨f.hom.hom x.val⟩
      map_add' := fun x y => congrArg RestrictQuotCarrier.mk (f.hom.hom.map_add' x.val y.val)
      map_smul' := fun a x => congrArg RestrictQuotCarrier.mk
        (f.hom.hom.map_smul' (Ideal.Quotient.mk ((Ring.jacobson A) ^ r) a) x.val) }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

instance restrictQuotPowRad_additive (r : ℕ) : (restrictQuotPowRad A r).Additive where
  map_add := by intros; ext x; rfl

instance restrictQuotPowRad_linear {k : Type u} [Field k] [Algebra k A] (r : ℕ) :
    (restrictQuotPowRad A r).Linear k where
  map_smul f c := by
    ext x
    apply congrArg RestrictQuotCarrier.mk
    change (c • f).hom.hom x.val =
      Ideal.Quotient.mk ((Ring.jacobson A) ^ r) (algebraMap k A c) • f.hom.hom x.val
    rfl

theorem restrictQuotPowRad_mem_annPowRad (r : ℕ) (M : FGModuleCat.{u} (quotPowRad A r)) :
    annPowRadProp A r ((restrictQuotPowRad A r).obj M) := by
  intro a ha x
  apply congrArg RestrictQuotCarrier.mk
  change Ideal.Quotient.mk ((Ring.jacobson A) ^ r) a • x.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]

/-- Equivalence `FGModuleCat (quotPowRad A r) ≌ (annPowRadProp A r).FullSubcategory`. -/
noncomputable def quotPowRadEquiv (r : ℕ) :
    FGModuleCat.{u} (quotPowRad A r) ≌ (annPowRadProp A r).FullSubcategory where
  functor := (annPowRadProp A r).lift (restrictQuotPowRad A r) (restrictQuotPowRad_mem_annPowRad A r)
  inverse :=
    { obj := fun M => FGModuleCat.of (quotPowRad A r) (LiftQuotCarrier A r M)
      map := fun f => FGModuleCat.ofHom
        { toFun := fun x => ⟨f.hom.hom.hom x.val⟩
          map_add' := fun x y => congrArg LiftQuotCarrier.mk (f.hom.hom.hom.map_add' x.val y.val)
          map_smul' := fun q x => by
            induction q using Submodule.Quotient.induction_on with | H a =>
            exact congrArg LiftQuotCarrier.mk (f.hom.hom.hom.map_smul' a x.val) }
      map_id := fun _ => by ext x; rfl
      map_comp := fun _ _ => by ext x; rfl }
  unitIso := NatIso.ofComponents (fun M =>
    { hom := FGModuleCat.ofHom
        { toFun := fun m => ⟨⟨m⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun q m => by
            induction q using Submodule.Quotient.induction_on with | H a => rfl }
      inv := FGModuleCat.ofHom
        { toFun := fun x => x.val.val
          map_add' := fun _ _ => rfl
          map_smul' := fun q x => by
            induction q using Submodule.Quotient.induction_on with | H a => rfl }
      hom_inv_id := by ext x; rfl
      inv_hom_id := by ext x; rfl }) (fun _ => by ext x; rfl)
  counitIso := NatIso.ofComponents (fun M =>
    ObjectProperty.isoMk (annPowRadProp A r)
      { hom := FGModuleCat.ofHom
          { toFun := fun x => x.val.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        inv := FGModuleCat.ofHom
          { toFun := fun m => ⟨⟨m⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl }) (fun _ => by ext x; rfl)
  functor_unitIso_comp := fun _ => by ext x; rfl

/-- If every simple left `A`-module has `End = k`, then the same holds for `quotPowRad A r`. -/
theorem isSplitLeft_quotPowRad {k : Type u} [Field k] [Algebra k A] (r : ℕ)
    (hsplit : ∀ (I : Ideal A), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End A (A ⧸ I)))) :
    ∀ (I : Ideal (quotPowRad A r)), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End (quotPowRad A r) (quotPowRad A r ⧸ I))) := by
  intro I hI
  let π := Ideal.Quotient.mk ((Ring.jacobson A) ^ r)
  let J : Ideal A := Ideal.comap π I
  have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  have hbij := hsplit J hJ
  let _ : Module A (quotPowRad A r ⧸ I) := Module.compHom _ π
  let f : A →ₗ[A] (quotPowRad A r ⧸ I) :=
    { toFun := fun a => I.mkQ (π a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a b => by
        change I.mkQ (π (a * b)) = π a • I.mkQ (π b)
        rw [map_mul, ← map_smul]; rfl }
  have hker : LinearMap.ker f = J := by
    ext a
    exact Submodule.Quotient.mk_eq_zero I
  have hsurj : Function.Surjective f := fun y => by
    induction y using Submodule.Quotient.induction_on with | H q =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, rfl⟩
  let e : (A ⧸ J) ≃ₗ[A] (quotPowRad A r ⧸ I) :=
    (Submodule.quotEquivOfEq J (LinearMap.ker f) hker.symm).trans
      (f.quotKerEquivOfSurjective hsurj)
  constructor
  · intro c₁ c₂ hc
    apply hbij.1
    apply LinearMap.ext; intro x
    have hEq := congrArg (fun g : Module.End (quotPowRad A r) (quotPowRad A r ⧸ I) => g (e x)) hc
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← algebraMap_smul (quotPowRad A r) c₁, ← algebraMap_smul (quotPowRad A r) c₂] at hEq
    apply e.injective
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← algebraMap_smul A c₁, ← algebraMap_smul A c₂, e.map_smul, e.map_smul]
    exact hEq
  · intro φ
    let φA : Module.End A (A ⧸ J) :=
      { toFun := fun x => e.symm (φ (e x))
        map_add' := fun x y => by rw [map_add, map_add, map_add]
        map_smul' := fun a x => by
          change e.symm (φ (e (a • x))) = a • e.symm (φ (e x))
          rw [e.map_smul]
          change e.symm (φ (π a • e x)) = a • e.symm (φ (e x))
          rw [φ.map_smul]
          exact e.symm.map_smul a (φ (e x)) }
    obtain ⟨c, hc⟩ := hbij.2 φA
    refine ⟨c, ?_⟩
    apply LinearMap.ext; intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have h1 := LinearMap.congr_fun hc x
    rw [Module.algebraMap_end_apply, ← algebraMap_smul A c] at h1
    have h2 := congrArg e h1
    change e (algebraMap k A c • x) = e (e.symm (φ (e x))) at h2
    rw [e.apply_symm_apply, e.map_smul] at h2
    rw [Module.algebraMap_end_apply, ← algebraMap_smul (quotPowRad A r) c]
    exact h2

variable [IsArtinianRing A]

/-- The Jacobson radical of a left Artinian ring is nilpotent. -/
theorem exists_jacobson_pow_eq_zero : ∃ m : ℕ, (Ring.jacobson A) ^ m = 0 :=
  IsSemiprimaryRing.isNilpotent (R := A)

/-- The Loewy length of a left Artinian ring `A`: the least `m : ℕ` with `J(A)^m = 0`. -/
noncomputable def loewyLength : ℕ :=
  Nat.find (exists_jacobson_pow_eq_zero A)

theorem jacobson_pow_loewyLength_eq_zero :
    (Ring.jacobson A) ^ (loewyLength A) = 0 :=
  Nat.find_spec (exists_jacobson_pow_eq_zero A)

theorem loewyLength_le_of_pow_eq_zero {m : ℕ} (h : (Ring.jacobson A) ^ m = 0) :
    loewyLength A ≤ m :=
  Nat.find_min' (exists_jacobson_pow_eq_zero A) h

/-- If `loewyLength A ≤ 1`, then `A` is semisimple. -/
theorem isSemisimpleRing_of_loewyLength_le_one (h : loewyLength A ≤ 1) :
    IsSemisimpleRing A := by
  have hJ : Ring.jacobson A = ⊥ := by
    have hpow := jacobson_pow_loewyLength_eq_zero A
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at hpow
      have : Subsingleton A := subsingleton_of_zero_eq_one (by
        have h1mem : (1 : A) ∈ (0 : Ideal A) := hpow ▸ Submodule.mem_top
        exact (Ideal.mem_bot.mp h1mem).symm)
      exact Subsingleton.elim _ _
    · rw [h1, Submodule.pow_one] at hpow
      exact hpow
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) := inferInstance
  let e : A ≃+* (A ⧸ Ring.jacobson A) :=
    RingEquiv.ofBijective (Ideal.Quotient.mk (Ring.jacobson A))
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by rw [Ideal.mk_ker, hJ]),
       Ideal.Quotient.mk_surjective⟩
  exact e.symm.isSemisimpleRing

/-- Over a semisimple ring, every short exact sequence in `FGModuleCat A` splits. -/
theorem nonempty_splitting_of_isSemisimpleRing [IsSemisimpleRing A]
    (S : ShortComplex (FGModuleCat.{u} A)) (hS : S.ShortExact) :
    Nonempty S.Splitting := by
  have : Mono S.f := hS.mono_f
  have hinj : Function.Injective S.f.hom.hom := FGModuleCat.injective_of_mono S.f
  obtain ⟨r, hr⟩ := exists_leftInverse_of_injective_semisimple S.f.hom.hom hinj
  have hr' : S.f ≫ FGModuleCat.ofHom r = 𝟙 S.X₁ := by
    ext x; exact LinearMap.congr_fun hr x
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact (FGModuleCat.ofHom r) hr' hS.epi_g⟩

/-- The Loewy length of `A ⧸ J(A)^r` is at most `r`. -/
theorem loewyLength_quotPowRad_le (r : ℕ) :
    loewyLength (quotPowRad A r) ≤ r := by
  apply loewyLength_le_of_pow_eq_zero
  by_cases hr : r = 0
  · subst hr
    have htop : ((Ring.jacobson A) ^ 0 : Ideal A) = ⊤ := by rw [Submodule.pow_zero, Ideal.one_eq_top]
    have : Subsingleton (quotPowRad A 0) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact Subsingleton.elim _ _
  · have hpow_le : (Ring.jacobson A) ^ r ≤ Ring.jacobson A := Ideal.pow_le_self hr
    have hjac : Ring.jacobson (quotPowRad A r) =
        Ideal.map (Ideal.Quotient.mk ((Ring.jacobson A) ^ r)) (Ring.jacobson A) := by
      have h1 := Ring.jacobson_quotient_of_le (R := A) (I := (Ring.jacobson A) ^ r) hpow_le
      apply le_antisymm
      · intro x hx
        rw [h1] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Ideal.mem_map_of_mem _ ha
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, h1]
        exact ⟨a, ha, rfl⟩
    rw [hjac]
    have hmem_map : ∀ {I : Ideal A} (x : quotPowRad A r),
        x ∈ Ideal.map (Ideal.Quotient.mk ((Ring.jacobson A) ^ r)) I →
        ∃ a ∈ I, Ideal.Quotient.mk ((Ring.jacobson A) ^ r) a = x := by
      intro I x hx
      induction hx using Submodule.span_induction with
      | mem u hu => exact hu
      | zero => exact ⟨0, I.zero_mem, map_zero _⟩
      | add u₁ u₂ _ _ h₁ h₂ =>
        obtain ⟨a₁, ha₁, rfl⟩ := h₁
        obtain ⟨a₂, ha₂, rfl⟩ := h₂
        exact ⟨a₁ + a₂, I.add_mem ha₁ ha₂, map_add _ _ _⟩
      | smul q u _ hu =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨a, ha, rfl⟩ := hu
        exact ⟨b * a, I.mul_mem_left b ha, map_mul _ _ _⟩
    have hmap_pow : ∀ n : ℕ,
        (Ideal.map (Ideal.Quotient.mk ((Ring.jacobson A) ^ r)) (Ring.jacobson A)) ^ n ≤
          Ideal.map (Ideal.Quotient.mk ((Ring.jacobson A) ^ r)) ((Ring.jacobson A) ^ n) := fun n => by
      induction n with
      | zero =>
        rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
      | succ n ih =>
        rw [Submodule.pow_succ, Submodule.pow_succ]
        refine (Ideal.mul_mono_left ih).trans ?_
        rw [Ideal.mul_le]
        intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := hmem_map x hx
        obtain ⟨b, hb, rfl⟩ := hmem_map y hy
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha hb)
    have hmap0 : Ideal.map (Ideal.Quotient.mk ((Ring.jacobson A) ^ r)) ((Ring.jacobson A) ^ r) = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    exact le_bot_iff.mp ((hmap_pow r).trans hmap0.le)

/-- For `m = loewyLength A ≥ 2`, every `rad M` is annihilated by `J(A)^(m - 1)`. -/
theorem radObj_mem_annPowRad {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    (M : FGModuleCat.{u} A) :
    annPowRadProp A (m - 1) (radObj M) := by
  intro a ha ⟨x, hx⟩
  apply Subtype.ext
  change a • x = 0
  have hmem : a • x ∈ ((Ring.jacobson A) ^ (m - 1) * Ring.jacobson A) • (⊤ : Submodule A M.obj) := by
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul ha hx
  have hmul : (Ring.jacobson A) ^ (m - 1) * Ring.jacobson A = (Ring.jacobson A) ^ m := by
    rw [← Submodule.pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hmul, hpow] at hmem
  have hbot : (0 : Ideal A) • (⊤ : Submodule A M.obj) = ⊥ := Submodule.bot_smul _
  rw [hbot] at hmem
  exact hmem

theorem annPowRadProp_of_epi (r : ℕ) {X Y : FGModuleCat.{u} A} (f : X ⟶ Y) [Epi f]
    (hX : annPowRadProp A r X) : annPowRadProp A r Y := fun a ha y => by
  obtain ⟨x, rfl⟩ := surjective_of_epi_fg f y
  rw [← map_smul, hX a ha x, map_zero]

theorem restrictQuotPowRad_shortExact_iff (r : ℕ) (S : ShortComplex (FGModuleCat.{u} (quotPowRad A r))) :
    S.ShortExact ↔ (S.map (restrictQuotPowRad A r)).ShortExact := by
  rw [shortExact_iff_fg, shortExact_iff_fg]
  constructor
  · rintro ⟨hinj, hsurj, hex⟩
    refine ⟨fun ⟨x⟩ ⟨y⟩ h => congrArg RestrictQuotCarrier.mk (hinj (congrArg RestrictQuotCarrier.val h)),
      fun ⟨y⟩ => let ⟨x, hx⟩ := hsurj y; ⟨⟨x⟩, congrArg RestrictQuotCarrier.mk hx⟩,
      fun ⟨x⟩ hx => let ⟨y, hy⟩ := hex x (congrArg RestrictQuotCarrier.val hx);
        ⟨⟨y⟩, congrArg RestrictQuotCarrier.mk hy⟩⟩
  · rintro ⟨hinj, hsurj, hex⟩
    refine ⟨fun x y h => congrArg RestrictQuotCarrier.val (hinj (congrArg RestrictQuotCarrier.mk h)),
      fun y => let ⟨⟨x⟩, hx⟩ := hsurj ⟨y⟩; ⟨x, congrArg RestrictQuotCarrier.val hx⟩,
      fun x hx => let ⟨⟨y⟩, hy⟩ := hex ⟨x⟩ (congrArg RestrictQuotCarrier.mk hx);
        ⟨y, congrArg RestrictQuotCarrier.val hy⟩⟩

end LoewyTruncation

/-! ### 3. Projective covers and split endomorphisms of indecomposable projectives -/

section ProjectiveCovers

variable {A : Type u} [Ring A] [IsArtinianRing A]

/-- Every `M : FGModuleCat A` admits a projective cover `p : Q ⟶ M` with `ker p ≤ rad Q` and
`IsIso (topMap p)`. -/
theorem exists_projectiveCover_fg (M : FGModuleCat.{u} A) :
    ∃ (Q : FGModuleCat.{u} A) (p : Q ⟶ M),
      Projective Q ∧ Epi p ∧ LinearMap.ker p.hom.hom ≤ moduleRad Q ∧ IsIso (topMap p) := by
  have : TauCeti.IsSemiperfectRing A := inferInstance
  obtain ⟨P, _, _, p, hp⟩ := TauCeti.exists_isProjectiveCover_of_isSemiperfectRing (R := A) M.obj
  have : Module.Projective A P := hp.projective
  have : Module.Finite A P := hp.finite
  let Q : FGModuleCat.{u} A := FGModuleCat.of A P
  let pHom : Q ⟶ M := FGModuleCat.ofHom p
  have hProj : Projective Q := FGModuleCat.projective_of_moduleProjective A Q
  have hEpi : Epi pHom := ConcreteCategory.epi_of_surjective pHom hp.surjective
  have hKer : LinearMap.ker pHom.hom.hom ≤ moduleRad Q := by
    rw [moduleRad_eq_jacobson]
    exact hp.ker_le_jacobson
  have hbij : Function.Bijective (topMap pHom).hom.hom := by
    constructor
    · intro a b hab
      induction a using Submodule.Quotient.induction_on with | H x =>
      induction b using Submodule.Quotient.induction_on with | H y =>
      have hsub : pHom.hom.hom (x - y) ∈ moduleRad M := by
        rw [map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr hab)
      rw [← map_moduleRad_eq_of_surjective pHom hp.surjective] at hsub
      obtain ⟨r, hr, hrx⟩ := hsub
      have hker' : x - y - r ∈ LinearMap.ker pHom.hom.hom := by
        rw [LinearMap.mem_ker, map_sub, hrx, sub_self]
      have hmem : x - y ∈ moduleRad Q := by
        have := (moduleRad Q).add_mem (hKer hker') hr
        rwa [sub_add_cancel] at this
      exact (Submodule.Quotient.eq (moduleRad Q)).mpr hmem
    · intro y
      induction y using Submodule.Quotient.induction_on with | H m =>
      obtain ⟨x, rfl⟩ := hp.surjective m
      exact ⟨(moduleRad Q).mkQ x, rfl⟩
  let e : (topObj Q).obj ≃ₗ[A] (topObj M).obj := LinearEquiv.ofBijective (topMap pHom).hom.hom hbij
  have hIso : IsIso (topMap pHom) :=
    ⟨⟨FGModuleCat.ofHom e.symm.toLinearMap,
      by ext x; exact e.symm_apply_apply x,
      by ext y; exact e.apply_symm_apply y⟩⟩
  exact ⟨Q, pHom, hProj, hEpi, hKer, hIso⟩

/-- For an indecomposable projective `Q`, its top `top Q` is a simple module. -/
theorem isSimpleModule_top_of_indecProj {Q : FGModuleCat.{u} A}
    [Projective Q] (hQ : Indecomposable Q) :
    IsSimpleModule A (topObj Q).obj := by
  have : IsSemisimpleModule A (topObj Q).obj := isSemisimple_top Q
  have : Module.Projective A Q.obj := FGModuleCat.moduleProjective_of_projective Q
  have hnt : Nontrivial (topObj Q).obj :=
    Submodule.Quotient.nontrivial_iff.mpr (moduleRad_lt_top hQ.1).ne
  rw [isSimpleModule_iff]
  refine ⟨fun U => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hbot, htop⟩ := h
  obtain ⟨V, hUV⟩ := exists_isCompl U
  have hU_nt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hbot
  have hV_nt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr fun hV0 => by
    have : U = ⊤ := by rw [← sup_bot_eq U, ← hV0, hUV.sup_eq_top]
    exact htop this
  have : Module.Finite A U := finite_submodule U
  have : Module.Finite A V := finite_submodule V
  obtain ⟨PU, _, _, pU, hpU⟩ := TauCeti.exists_isProjectiveCover_of_isSemiperfectRing (R := A) U
  obtain ⟨PV, _, _, pV, hpV⟩ := TauCeti.exists_isProjectiveCover_of_isSemiperfectRing (R := A) V
  have : Module.Projective A PU := hpU.projective
  have : Module.Projective A PV := hpV.projective
  have : Module.Finite A PU := hpU.finite
  have : Module.Finite A PV := hpV.finite
  let eTop : (U × V) ≃ₗ[A] (topObj Q).obj := Submodule.prodEquivOfIsCompl U V hUV
  let pProd : (PU × PV) →ₗ[A] (topObj Q).obj := eTop.toLinearMap.comp (LinearMap.prodMap pU pV)
  have hpProd : TauCeti.IsProjectiveCover pProd := by
    refine ⟨inferInstance, eTop.surjective.comp (hpU.surjective.prodMap hpV.surjective), ?_⟩
    have hker : LinearMap.ker pProd = (LinearMap.ker pU).prod (LinearMap.ker pV) := by
      ext ⟨x, y⟩
      simp only [pProd, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        EmbeddingLike.map_eq_zero_iff, LinearMap.prodMap_apply, Prod.mk_eq_zero,
        Submodule.mem_prod]
    rw [hker]
    have hmap_sup : ∀ {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        (g : M →ₗ[A] N) {S : Submodule A M}, TauCeti.IsSuperfluous S →
        TauCeti.IsSuperfluous (Submodule.map g S) := by
      intro M N _ _ _ _ g S hS
      rw [TauCeti.isSuperfluous_iff]
      intro W hW
      have h1 : S ⊔ Submodule.comap g W = ⊤ := by
        rw [eq_top_iff]
        intro m _
        have hg : g m ∈ Submodule.map g S ⊔ W := by rw [hW]; trivial
        obtain ⟨y, ⟨s, hs, rfl⟩, w, hw, hsum⟩ := Submodule.mem_sup.mp hg
        have hm : m = s + (m - s) := (add_sub_cancel s m).symm
        rw [hm]
        refine Submodule.add_mem_sup hs ?_
        change g (m - s) ∈ W
        rw [map_sub, ← hsum, add_sub_cancel_left]
        exact hw
      have h2 : Submodule.comap g W = ⊤ := hS.eq_top_of_sup_eq_top h1
      have h3 : Submodule.map g S ≤ W := by
        rintro _ ⟨s, _, rfl⟩
        have hs : s ∈ Submodule.comap g W := by rw [h2]; trivial
        exact hs
      rw [← hW, sup_eq_right.mpr h3]
    have hprod_eq : (LinearMap.ker pU).prod (LinearMap.ker pV) =
        Submodule.map (LinearMap.inl A PU PV) (LinearMap.ker pU) ⊔
        Submodule.map (LinearMap.inr A PU PV) (LinearMap.ker pV) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy⟩
        have hxy : (x, y) = (x, 0) + (0, y) := by simp
        rw [hxy]
        exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      · intro hmem
        obtain ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, hsum⟩ := Submodule.mem_sup.mp hmem
        have h1 : x' = x := by simpa using congrArg Prod.fst hsum
        have h2 : y' = y := by simpa using congrArg Prod.snd hsum
        exact ⟨h1 ▸ hx', h2 ▸ hy'⟩
    rw [hprod_eq, TauCeti.isSuperfluous_iff]
    intro W hW
    have hL := hmap_sup (LinearMap.inl A PU PV) hpU.isSuperfluous_ker
    have hR := hmap_sup (LinearMap.inr A PU PV) hpV.isSuperfluous_ker
    rw [sup_assoc] at hW
    exact hR.eq_top_of_sup_eq_top (hL.eq_top_of_sup_eq_top hW)
  have hpQ : TauCeti.IsProjectiveCover (moduleRad Q).mkQ :=
    TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent
      (IsSemiprimaryRing.isNilpotent (R := A))
  obtain ⟨eQ, _⟩ := hpQ.exists_linearEquiv hpProd
  have hiso : Q ≅ FGModuleCat.of A PU ⊞ FGModuleCat.of A PV :=
    eQ.toFGModuleCatIso.trans (FGModuleCat.biprodIsoProd (FGModuleCat.of A PU) (FGModuleCat.of A PV)).symm
  rcases hQ.2 (FGModuleCat.of A PU) (FGModuleCat.of A PV) hiso with h0 | h0
  · have hPU0 : Subsingleton PU := ⟨fun x y => by
      have := Limits.IsZero.eq_of_src h0 (𝟙 _) (0 : FGModuleCat.of A PU ⟶ _)
      have hx := congrArg (fun g : FGModuleCat.of A PU ⟶ _ => g.hom.hom x) this
      have hy := congrArg (fun g : FGModuleCat.of A PU ⟶ _ => g.hom.hom y) this
      exact hx.trans hy.symm⟩
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    obtain ⟨x, rfl⟩ := hpU.surjective u
    exact hu (by rw [Subsingleton.elim x 0, map_zero])
  · have hPV0 : Subsingleton PV := ⟨fun x y => by
      have := Limits.IsZero.eq_of_src h0 (𝟙 _) (0 : FGModuleCat.of A PV ⟶ _)
      have hx := congrArg (fun g : FGModuleCat.of A PV ⟶ _ => g.hom.hom x) this
      have hy := congrArg (fun g : FGModuleCat.of A PV ⟶ _ => g.hom.hom y) this
      exact hx.trans hy.symm⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨y, rfl⟩ := hpV.surjective v
    exact hv (by rw [Subsingleton.elim y 0, map_zero])

/-- For any morphism `f : X ⟶ Q` into an indecomposable projective `Q`, either `range f ≤ rad Q`
or `f` is a split epimorphism. -/
theorem range_le_rad_or_isSplitEpi_of_indecProj {X Q : FGModuleCat.{u} A}
    [Projective Q] (hQ : Indecomposable Q) (f : X ⟶ Q) :
    LinearMap.range f.hom.hom ≤ moduleRad Q ∨ IsSplitEpi f := by
  have : IsSimpleModule A (topObj Q).obj := isSimpleModule_top_of_indecProj hQ
  have : Module.Projective A Q.obj := FGModuleCat.moduleProjective_of_projective Q
  rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range (f ≫ topProj Q).hom.hom) with hbot | htop
  · left
    rintro _ ⟨x, rfl⟩
    have h0 : (f ≫ topProj Q).hom.hom x = 0 := by
      have : (f ≫ topProj Q).hom.hom x ∈ (⊥ : Submodule A (topObj Q).obj) :=
        hbot ▸ ⟨x, rfl⟩
      exact this
    exact (Submodule.Quotient.mk_eq_zero (moduleRad Q)).mp h0
  · right
    have hsurj_comp : Function.Surjective ((moduleRad Q).mkQ.comp f.hom.hom) :=
      LinearMap.range_eq_top.mp htop
    have hpQ : TauCeti.IsProjectiveCover (moduleRad Q).mkQ :=
      TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent
        (IsSemiprimaryRing.isNilpotent (R := A))
    have hsup : TauCeti.IsSuperfluous (LinearMap.ker (moduleRad Q).mkQ) := hpQ.isSuperfluous_ker
    have hsurj : Function.Surjective f.hom.hom :=
      hsup.surjective_of_surjective_comp hsurj_comp
    have : Epi f := ConcreteCategory.epi_of_surjective f hsurj
    exact ⟨⟨Projective.factorThru (𝟙 Q) f, Projective.factorThru_comp (𝟙 Q) f⟩⟩

/-- Any morphism `f : X ⟶ Q` from `X ∈ annPowRadProp A r` to an indecomposable projective
`Q ∉ annPowRadProp A r` has `range f ≤ rad Q`. -/
theorem range_le_rad_of_annPowRad_to_indecProj {r : ℕ} {X Q : FGModuleCat.{u} A}
    [Projective Q] (hQ : Indecomposable Q)
    (hX : annPowRadProp A r X) (hQn : ¬ annPowRadProp A r Q) (f : X ⟶ Q) :
    LinearMap.range f.hom.hom ≤ moduleRad Q := by
  rcases range_le_rad_or_isSplitEpi_of_indecProj hQ f with hle | hsplit
  · exact hle
  · exfalso
    exact hQn (annPowRadProp_of_epi A r f hX)

/-- Any morphism `f : Q₁ ⟶ Q₂` between non-isomorphic indecomposable projectives has
`range f ≤ rad Q₂`. -/
theorem range_le_rad_of_not_iso_indecProj {Q₁ Q₂ : FGModuleCat.{u} A}
    [Projective Q₁] [Projective Q₂] (hQ₁ : Indecomposable Q₁) (hQ₂ : Indecomposable Q₂)
    (hne : IsEmpty (Q₁ ≅ Q₂)) (f : Q₁ ⟶ Q₂) :
    LinearMap.range f.hom.hom ≤ moduleRad Q₂ := by
  rcases range_le_rad_or_isSplitEpi_of_indecProj hQ₂ f with hle | hsplit
  · exact hle
  · exfalso
    have : IsSplitEpi f := hsplit
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hEx : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance
    let sp := ShortComplex.Splitting.ofExactOfSection S hEx.exact (section_ f) (IsSplitEpi.id f) inferInstance
    let iso : Q₁ ≅ kernel f ⊞ Q₂ :=
      { hom := biprod.lift sp.r f
        inv := biprod.desc (kernel.ι f) (section_ f)
        hom_inv_id := by
          rw [biprod.lift_desc]
          exact sp.id
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                biprod.inl_fst]
              exact sp.f_r
            · simp
          · apply biprod.hom_ext
            · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                biprod.inr_fst]
              exact sp.s_r
            · simp }
    rcases hQ₁.2 (kernel f) Q₂ iso with hK0 | hQ₂0
    · have : IsIso f := by
        have h1 : sp.r = 0 := Limits.IsZero.eq_of_tgt hK0 _ _
        have h2 : f ≫ section_ f = 𝟙 Q₁ := by
          have := sp.id
          rw [h1, Limits.zero_comp, zero_add] at this
          exact this
        exact ⟨⟨section_ f, h2, IsSplitEpi.id f⟩⟩
      exact hne.false (asIso f)
    · exact hQ₂.1 hQ₂0

/-- A morphism `f : X ⟶ Y` with `range f ≤ rad Y` factors uniquely through `radIncl Y`. -/
theorem exists_unique_factor_radIncl {X Y : FGModuleCat.{u} A} (f : X ⟶ Y)
    (hf : LinearMap.range f.hom.hom ≤ moduleRad Y) :
    ∃! g : X ⟶ radObj Y, g ≫ radIncl Y = f := by
  refine ⟨FGModuleCat.ofHom (f.hom.hom.codRestrict (moduleRad Y) fun x => hf ⟨x, rfl⟩),
    by ext x; rfl, fun g hg => ?_⟩
  exact (cancel_mono (radIncl Y)).mp (hg.trans (by ext x; rfl : _ ≫ radIncl Y = f).symm)

/-- Under the split assumption on `A` (every simple left `A`-module has `End = k`), every
endomorphism of an indecomposable projective `Q` decomposes uniquely as `c • 𝟙 Q + r` with
`c : k` and `range r ≤ rad Q`. -/
theorem split_end_indecProj_decomp {k : Type u} [Field k] [Algebra k A]
    (hsplit : ∀ (I : Ideal A), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End A (A ⧸ I))))
    {Q : FGModuleCat.{u} A} [Projective Q] (hQ : Indecomposable Q) (f : Q ⟶ Q) :
    ∃! c : k, LinearMap.range (f - c • 𝟙 Q).hom.hom ≤ moduleRad Q := by
  have : IsSimpleModule A (topObj Q).obj := isSimpleModule_top_of_indecProj hQ
  have hnt : Nontrivial (topObj Q).obj := IsSimpleModule.nontrivial A _
  obtain ⟨s, hs⟩ := exists_ne (0 : (topObj Q).obj)
  let φ : A →ₗ[A] (topObj Q).obj := LinearMap.toSpanSingleton A _ s
  have hsurj : Function.Surjective φ := IsSimpleModule.toSpanSingleton_surjective A hs
  let I : Ideal A := LinearMap.ker φ
  let eS : (A ⧸ I) ≃ₗ[A] (topObj Q).obj := φ.quotKerEquivOfSurjective hsurj
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨fun htop => hs (by
      have h1 : (1 : A) ∈ I := htop ▸ trivial
      simpa [φ] using LinearMap.mem_ker.mp h1), fun J hIJ => ?_⟩
    have hne : Submodule.map φ J ≠ ⊥ := by
      intro hbot
      apply hIJ.ne
      refine le_antisymm hIJ.le fun a ha => ?_
      have h0 : φ a ∈ (⊥ : Submodule A (topObj Q).obj) := hbot ▸ ⟨a, ha, rfl⟩
      exact LinearMap.mem_ker.mpr h0
    have htopJ : Submodule.map φ J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
    rw [eq_top_iff]
    intro a _
    have hmem : φ a ∈ Submodule.map φ J := htopJ ▸ trivial
    obtain ⟨b, hbJ, hba⟩ := hmem
    have hab : a - b ∈ I := by rw [LinearMap.mem_ker, map_sub, hba, sub_self]
    have := J.add_mem (hIJ.le hab) hbJ
    rwa [sub_add_cancel] at this
  have hbij := hsplit I hI_max
  let topEnd : Module.End A (A ⧸ I) :=
    eS.symm.toLinearMap.comp ((topMap f).hom.hom.comp eS.toLinearMap)
  obtain ⟨c, hc⟩ := hbij.2 topEnd
  have htop_eq : ∀ y : (topObj Q).obj, (topMap f).hom.hom y = algebraMap k A c • y := by
    intro y
    obtain ⟨x, rfl⟩ := eS.surjective y
    have h1 := LinearMap.congr_fun hc x
    rw [Module.algebraMap_end_apply, ← algebraMap_smul A c] at h1
    have h2 := congrArg eS h1
    change eS (algebraMap k A c • x) = eS (eS.symm ((topMap f).hom.hom (eS x))) at h2
    rw [eS.apply_symm_apply, eS.map_smul] at h2
    exact h2.symm
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · rintro _ ⟨q, rfl⟩
    have h0 : (topProj Q).hom.hom ((f - c • 𝟙 Q).hom.hom q) = 0 := by
      have h1 : ((f - c • 𝟙 Q) ≫ topProj Q).hom.hom q =
          (topMap f).hom.hom ((topProj Q).hom.hom q) - algebraMap k A c • (topProj Q).hom.hom q := by
        simp [Preadditive.sub_comp, Linear.smul_comp]
        rfl
      change ((f - c • 𝟙 Q) ≫ topProj Q).hom.hom q = 0
      rw [h1, htop_eq, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (moduleRad Q)).mp h0
  · by_contra hne
    have hsub : LinearMap.range ((c' - c) • 𝟙 Q).hom.hom ≤ moduleRad Q := by
      have heq : (c' - c) • 𝟙 Q = (f - c • 𝟙 Q) - (f - c' • 𝟙 Q) := by
        rw [sub_smul]; abel
      rw [heq]
      rintro _ ⟨q, rfl⟩
      have h1 : (f - c • 𝟙 Q).hom.hom q ∈ moduleRad Q := by
        have h0 : (topProj Q).hom.hom ((f - c • 𝟙 Q).hom.hom q) = 0 := by
          have hcomp : ((f - c • 𝟙 Q) ≫ topProj Q).hom.hom q =
              (topMap f).hom.hom ((topProj Q).hom.hom q) - algebraMap k A c • (topProj Q).hom.hom q := by
            simp [Preadditive.sub_comp, Linear.smul_comp]
            rfl
          change ((f - c • 𝟙 Q) ≫ topProj Q).hom.hom q = 0
          rw [hcomp, htop_eq, sub_self]
        exact (Submodule.Quotient.mk_eq_zero (moduleRad Q)).mp h0
      have h2 : (f - c' • 𝟙 Q).hom.hom q ∈ moduleRad Q := hc' ⟨q, rfl⟩
      exact (moduleRad Q).sub_mem h1 h2
    have htop : moduleRad Q = ⊤ := eq_top_iff.mpr fun q _ => by
      have h1 : ((c' - c) • 𝟙 Q).hom.hom (algebraMap k A (c' - c)⁻¹ • q) ∈ moduleRad Q :=
        hsub ⟨algebraMap k A (c' - c)⁻¹ • q, rfl⟩
      have hne0 : c' - c ≠ 0 := sub_ne_zero.mpr hne
      have hsimp : ((c' - c) • 𝟙 Q).hom.hom (algebraMap k A (c' - c)⁻¹ • q) = q := by
        change algebraMap k A (c' - c) • (algebraMap k A (c' - c)⁻¹ • q) = q
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ hne0, map_one, one_smul]
      rwa [hsimp] at h1
    exact (moduleRad_lt_top hQ.1).ne htop

end ProjectiveCovers

end ExactCategoriesProjectiveInjective.Modules
