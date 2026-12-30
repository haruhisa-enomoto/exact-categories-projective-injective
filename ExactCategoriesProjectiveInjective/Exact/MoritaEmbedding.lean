module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import ExactCategoriesProjectiveInjective.Modules.DualityAndK0
public import ExactCategoriesProjectiveInjective.Modules.RadicalAndCover
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Injective
public import TauCeti.CategoryTheory.Exact.Opposite
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived

/-!
# Morita embedding, opposite exact structures, and inherited exact structures (Proposition 2.2)

This file develops the exact-category infrastructure needed for Section 2 and the main theorems:

1. Exact bridge between `Statement.ExactStructure` and `TauCeti.ExactStructure`, yielding:
   - the opposite exact structure `exactStructureOp` on `Cᵒᵖ`, with canonical identifications
     `ExactK0 E ≃+ ExactK0 (exactStructureOp E)`,
     `IndClasses (exactStructureOp E).IsProjective ≃ IndClasses E.IsInjective`,
     `IsProjectiveGenerator (exactStructureOp E) (op I) ↔ IsInjectiveCogenerator E I`, and
     `IsDualizingVariety k C → IsDualizingVariety k Cᵒᵖ`;
   - the inherited exact structure `inheritedExactStructure` on `𝒞.FullSubcategory` for any
     extension- and summand-closed subcategory `𝒞 ⊆ RightMod Λ`.
2. Pointwise characterization of cokernels in `D ⥤ ModuleCat k` and invariance of
   `IsDualizingVariety`, `ExactK0`, and `IndClasses` under exact `k`-linear equivalences.
3. **Proposition 2.2 (Morita embedding)**: for an idempotent-complete Hom-finite `k`-linear exact
   category `(C, E)` with projective generator `P`, the functor
   `ℙ = Hom_C(P, -) : C ⥤ RightMod (End P)` is fully faithful, exact, and `k`-linear; its essential
   image `MoritaImage P` is a resolving subcategory of `RightMod (End P)`; and `ℙ` induces an exact
   `k`-linear equivalence `C ≌ (MoritaImage P).FullSubcategory`.
-/

@[expose] public section

namespace ExactCategoriesProjectiveInjective.Exact

open CategoryTheory CategoryTheory.Limits Opposite
open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules
open scoped ZeroObject

universe u v

/-! ### 1. Bridge between `Statement.ExactStructure` and `TauCeti.ExactStructure` -/

section Bridge

variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Convert `Statement.IsKernelCokernelPair` to `TauCeti.IsKernelCokernelPair`. -/
theorem isKernelCokernelPairToTauCeti {S : ShortComplex C}
    (h : Statement.IsKernelCokernelPair S) : TauCeti.IsKernelCokernelPair S :=
  ⟨h.1, h.2⟩

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Convert `TauCeti.IsKernelCokernelPair` to `Statement.IsKernelCokernelPair`. -/
theorem isKernelCokernelPairOfTauCeti {S : ShortComplex C}
    (h : TauCeti.IsKernelCokernelPair S) : Statement.IsKernelCokernelPair S :=
  ⟨h.1, h.2⟩

/-- Convert a `Statement.ExactStructure` to a `TauCeti.ExactStructure`. -/
noncomputable def exactStructureToTauCeti (E : Statement.ExactStructure C) :
    TauCeti.ExactStructure C :=
  let cc : TauCeti.ConflationClass C :=
    { Conflation := E.Conflation
      isKernelCokernelPair := fun S hS => isKernelCokernelPairToTauCeti (E.isKernelCokernelPair S hS)
      isClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms }
  { toConflationClass := cc
    isInflation_id := fun X => (cc.isInflation_iff (𝟙 X)).mpr (E.isInflation_id X)
    isDeflation_id := fun X => (cc.isDeflation_iff (𝟙 X)).mpr (E.isDeflation_id X)
    isInflation_comp := fun i j hi hj =>
      (cc.isInflation_iff (i ≫ j)).mpr
        (E.isInflation_comp i j ((cc.isInflation_iff i).mp hi) ((cc.isInflation_iff j).mp hj))
    isDeflation_comp := fun p q hp hq =>
      (cc.isDeflation_iff (p ≫ q)).mpr
        (E.isDeflation_comp p q ((cc.isDeflation_iff p).mp hp) ((cc.isDeflation_iff q).mp hq))
    hasPushouts_inflations := by
      constructor
      intro X Y S f g hf
      obtain ⟨Y', i', g', hpo, _⟩ := E.pushout_inflation f g ((cc.isInflation_iff f).mp hf)
      exact hpo.hasPushout
    isStableUnderCobaseChange_inflations := by
      constructor
      intro A A' B B' f g f' g' sq hf
      obtain ⟨Y₀, f₀, g₀, hpo₀, Z₀, p₀, hp₀, hS₀⟩ :=
        E.pushout_inflation f g ((cc.isInflation_iff f).mp hf)
      let eIso : Y₀ ≅ B' := hpo₀.flip.isoIsPushout _ _ sq
      have he : f₀ ≫ eIso.hom = f' := hpo₀.flip.inl_isoIsPushout_hom _ _ sq
      refine (cc.isInflation_iff f').mpr ⟨Z₀, eIso.inv ≫ p₀, by rw [← he, Category.assoc, Iso.hom_inv_id_assoc, hp₀], ?_⟩
      exact E.isClosedUnderIsomorphisms.of_iso
        (ShortComplex.isoMk (Iso.refl B) eIso (Iso.refl Z₀) (by simp [he]) (by simp)) hS₀
    hasPullbacks_deflations := by
      constructor
      intro X Y S f g hf
      obtain ⟨Y', p', g', hpb, _⟩ := E.pullback_deflation f g ((cc.isDeflation_iff f).mp hf)
      exact hpb.hasPullback
    isStableUnderBaseChange_deflations := by
      constructor
      intro X Y Y' S f g f' g' sq hg
      obtain ⟨Y₀, p₀, g₀, hpb₀, K₀, i₀, hi₀, hS₀⟩ :=
        E.pullback_deflation g f ((cc.isDeflation_iff g).mp hg)
      let eIso : Y' ≅ Y₀ := sq.isoIsPullback _ _ hpb₀
      have he : eIso.hom ≫ p₀ = g' := sq.isoIsPullback_hom_snd _ _ hpb₀
      refine (cc.isDeflation_iff g').mpr ⟨K₀, i₀ ≫ eIso.inv, by rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, hi₀], ?_⟩
      exact E.isClosedUnderIsomorphisms.of_iso
        (ShortComplex.isoMk (Iso.refl K₀) eIso.symm (Iso.refl X) (by simp) (by simp [← he])) hS₀ }

/-- Convert a `TauCeti.ExactStructure` to a `Statement.ExactStructure`. -/
noncomputable def exactStructureOfTauCeti (E : TauCeti.ExactStructure C) :
    Statement.ExactStructure C where
  Conflation := E.Conflation
  isKernelCokernelPair := fun S hS => isKernelCokernelPairOfTauCeti (E.isKernelCokernelPair S hS)
  isClosedUnderIsomorphisms := E.isClosedUnderIsomorphisms
  isInflation_id := fun X => (E.isInflation_iff (𝟙 X)).mp (E.isInflation_id X)
  isDeflation_id := fun X => (E.isDeflation_iff (𝟙 X)).mp (E.isDeflation_id X)
  isInflation_comp := fun i j hi hj =>
    (E.isInflation_iff (i ≫ j)).mp
      (E.isInflation_comp i j ((E.isInflation_iff i).mpr hi) ((E.isInflation_iff j).mpr hj))
  isDeflation_comp := fun p q hp hq =>
    (E.isDeflation_iff (p ≫ q)).mp
      (E.isDeflation_comp p q ((E.isDeflation_iff p).mpr hp) ((E.isDeflation_iff q).mpr hq))
  pushout_inflation := fun {X Y X'} i f hi => by
    have hi' : E.IsInflation i := (E.isInflation_iff i).mpr hi
    have : HasPushout i f := E.hasPushouts_inflations.hasPushout f hi'
    have hpo : IsPushout i f (pushout.inl i f) (pushout.inr i f) := IsPushout.of_hasPushout i f
    have hin : E.IsInflation (pushout.inr i f) :=
      E.isStableUnderCobaseChange_inflations.of_isPushout hpo.flip hi'
    exact ⟨pushout i f, pushout.inr i f, pushout.inl i f, hpo, (E.isInflation_iff _).mp hin⟩
  pullback_deflation := fun {Y Z Z'} p g hp => by
    have hp' : E.IsDeflation p := (E.isDeflation_iff p).mpr hp
    have : HasPullback p g := E.hasPullbacks_deflations.hasPullback g hp'
    have hpb : IsPullback (pullback.fst p g) (pullback.snd p g) p g :=
      IsPullback.of_hasPullback p g
    have hdef : E.IsDeflation (pullback.snd p g) :=
      E.isStableUnderBaseChange_deflations.of_isPullback hpb hp'
    exact ⟨pullback p g, pullback.snd p g, pullback.fst p g, hpb, (E.isDeflation_iff _).mp hdef⟩

@[simp]
theorem exactStructureToTauCeti_conflation (E : Statement.ExactStructure C) (S : ShortComplex C) :
    (exactStructureToTauCeti E).Conflation S ↔ E.Conflation S :=
  Iff.rfl

@[simp]
theorem exactStructureOfTauCeti_conflation (E : TauCeti.ExactStructure C) (S : ShortComplex C) :
    (exactStructureOfTauCeti E).Conflation S ↔ E.Conflation S :=
  Iff.rfl

@[simp]
theorem exactStructureToTauCeti_isInflation (E : Statement.ExactStructure C) {X Y : C}
    (i : X ⟶ Y) :
    (exactStructureToTauCeti E).IsInflation i ↔ E.IsInflation i :=
  (exactStructureToTauCeti E).isInflation_iff i

@[simp]
theorem exactStructureToTauCeti_isDeflation (E : Statement.ExactStructure C) {Y Z : C}
    (p : Y ⟶ Z) :
    (exactStructureToTauCeti E).IsDeflation p ↔ E.IsDeflation p :=
  (exactStructureToTauCeti E).isDeflation_iff p

@[simp]
theorem exactStructureToTauCeti_isProjective (E : Statement.ExactStructure C) (Q : C) :
    (exactStructureToTauCeti E).isProjective Q ↔ E.IsProjective Q := by
  rw [TauCeti.ExactStructure.isProjective_iff]
  constructor
  · intro h A B p hp f
    exact h ((exactStructureToTauCeti_isDeflation E p).mpr hp) f
  · intro h A B p hp f
    exact h ((exactStructureToTauCeti_isDeflation E p).mp hp) f

@[simp]
theorem exactStructureToTauCeti_isInjective (E : Statement.ExactStructure C) (J : C) :
    (exactStructureToTauCeti E).isInjective J ↔ E.IsInjective J := by
  rw [TauCeti.ExactStructure.isInjective_iff]
  constructor
  · intro h A B i hi f
    exact h ((exactStructureToTauCeti_isInflation E i).mpr hi) f
  · intro h A B i hi f
    exact h ((exactStructureToTauCeti_isInflation E i).mp hi) f

/-- Every `E`-projective is closed under `InAdd`. -/
theorem isProjective_of_inAdd (E : Statement.ExactStructure C) {P Q : C}
    (hP : E.IsProjective P) (hQ : InAdd P Q) : E.IsProjective Q := by
  have hPow : ∀ n : ℕ, (exactStructureToTauCeti E).isProjective (finPower P n) := by
    intro n
    induction n with
    | zero =>
      rw [TauCeti.ExactStructure.isProjective_iff]
      intro X Y p _ f
      exact ⟨0, (isZero_zero C).eq_of_src _ f⟩
    | succ n ih =>
      exact TauCeti.ExactStructure.isProjective_biprod ih
        ((exactStructureToTauCeti_isProjective E P).mpr hP)
  obtain ⟨n, ⟨r⟩⟩ := hQ
  exact (exactStructureToTauCeti_isProjective E Q).mp
    ((exactStructureToTauCeti E).isProjective.prop_of_retract r (hPow n))

/-- Every `E`-injective is closed under `InAdd`. -/
theorem isInjective_of_inAdd (E : Statement.ExactStructure C) {I J : C}
    (hI : E.IsInjective I) (hJ : InAdd I J) : E.IsInjective J := by
  have hPow : ∀ n : ℕ, (exactStructureToTauCeti E).isInjective (finPower I n) := by
    intro n
    induction n with
    | zero =>
      rw [TauCeti.ExactStructure.isInjective_iff]
      intro X Y i _ f
      exact ⟨0, (isZero_zero C).eq_of_tgt _ f⟩
    | succ n ih =>
      rw [TauCeti.ExactStructure.isInjective_iff]
      intro X Y i hi f
      obtain ⟨g₁, hg₁⟩ := (TauCeti.ExactStructure.isInjective_iff.mp ih) hi (f ≫ biprod.fst)
      obtain ⟨g₂, hg₂⟩ := hI ((exactStructureToTauCeti_isInflation E i).mp hi) (f ≫ biprod.snd)
      refine ⟨biprod.lift g₁ g₂, ?_⟩
      change i ≫ biprod.lift g₁ g₂ = f
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, hg₁]; rfl
      · rw [Category.assoc, biprod.lift_snd, hg₂]; rfl
  obtain ⟨n, ⟨r⟩⟩ := hJ
  exact (exactStructureToTauCeti_isInjective E J).mp
    ((exactStructureToTauCeti E).isInjective.prop_of_retract r (hPow n))

/-- Every `E`-conflation has mono first map and epi second map. -/
theorem mono_f_of_conflation (E : Statement.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : Mono S.f :=
  ((exactStructureToTauCeti E).isKernelCokernelPair S hS).mono_f

theorem epi_g_of_conflation (E : Statement.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) : Epi S.g :=
  ((exactStructureToTauCeti E).isKernelCokernelPair S hS).epi_g

end Bridge

/-! ### 2. Pointwise characterization of cokernels in `D ⥤ ModuleCat k` -/

section PointwiseCokernel

/-- Construct a `IsColimit (CokernelCofork.ofπ p h)` in `D ⥤ ModuleCat k` from pointwise
surjectivity of `p` and pointwise exactness `ker(p.app Z) ≤ im(f.app Z)`. -/
noncomputable def isColimitCokernelCoforkOfPointwise
    {k : Type u} [Field k] {D : Type*} [Category.{u} D]
    {A B F : D ⥤ ModuleCat.{u} k} (f : A ⟶ B) (p : B ⟶ F) (h : f ≫ p = 0)
    (hsurj : ∀ Z : D, Function.Surjective (p.app Z).hom)
    (hexact : ∀ (Z : D) (b : B.obj Z), (p.app Z).hom b = 0 →
      ∃ a : A.obj Z, (f.app Z).hom a = b) :
    IsColimit (CokernelCofork.ofπ p h) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} s hs =>
      have hwelldef : ∀ (Z : D) (b₁ b₂ : B.obj Z),
          (p.app Z).hom b₁ = (p.app Z).hom b₂ → (s.app Z).hom b₁ = (s.app Z).hom b₂ := by
        intro Z b₁ b₂ hEq
        have hsub : (p.app Z).hom (b₁ - b₂) = 0 := by rw [map_sub, hEq, sub_self]
        obtain ⟨a, ha⟩ := hexact Z (b₁ - b₂) hsub
        have h0 : (s.app Z).hom (b₁ - b₂) = 0 := by
          rw [← ha]
          exact congrArg (fun τ : A ⟶ W => (τ.app Z).hom a) hs
        exact sub_eq_zero.mp (by rwa [← map_sub])
      { app := fun Z => ModuleCat.ofHom
          { toFun := fun y => (s.app Z).hom (hsurj Z y).choose
            map_add' := fun y₁ y₂ => by
              rw [← map_add]
              apply hwelldef Z
              rw [map_add, (hsurj Z _).choose_spec, (hsurj Z y₁).choose_spec,
                (hsurj Z y₂).choose_spec]
            map_smul' := fun c y => by
              rw [RingHom.id_apply, ← LinearMap.map_smul]
              apply hwelldef Z
              rw [LinearMap.map_smul, (hsurj Z _).choose_spec, (hsurj Z y).choose_spec] }
        naturality := fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
          change (s.app Z₂).hom (hsurj Z₂ ((F.map g).hom y)).choose =
            (W.map g).hom ((s.app Z₁).hom (hsurj Z₁ y).choose)
          have hnat := congrArg (fun τ : B.obj Z₁ ⟶ W.obj Z₂ => τ.hom (hsurj Z₁ y).choose)
            (s.naturality g)
          change (s.app Z₂).hom ((B.map g).hom (hsurj Z₁ y).choose) =
            (W.map g).hom ((s.app Z₁).hom (hsurj Z₁ y).choose) at hnat
          rw [← hnat]
          apply hwelldef Z₂
          have hpnat := congrArg (fun τ : B.obj Z₁ ⟶ F.obj Z₂ => τ.hom (hsurj Z₁ y).choose)
            (p.naturality g)
          change (p.app Z₂).hom ((B.map g).hom (hsurj Z₁ y).choose) =
            (F.map g).hom ((p.app Z₁).hom (hsurj Z₁ y).choose) at hpnat
          rw [hpnat, (hsurj Z₁ y).choose_spec, (hsurj Z₂ _).choose_spec] })
    (fun {W} s hs => by
      ext Z b
      change (s.app Z).hom (hsurj Z ((p.app Z).hom b)).choose = (s.app Z).hom b
      have hsub : (p.app Z).hom ((hsurj Z ((p.app Z).hom b)).choose - b) = 0 := by
        rw [map_sub, (hsurj Z _).choose_spec, sub_self]
      obtain ⟨a, ha⟩ := hexact Z _ hsub
      have h0 : (s.app Z).hom ((hsurj Z ((p.app Z).hom b)).choose - b) = 0 := by
        rw [← ha]; exact congrArg (fun τ : A ⟶ W => (τ.app Z).hom a) hs
      exact sub_eq_zero.mp (by rwa [← map_sub]))
    (fun {W} s hs m hm => by
      apply NatTrans.ext; funext Z; apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      obtain ⟨b, rfl⟩ := hsurj Z y
      have h1 := congrArg (fun τ : B ⟶ W => (τ.app Z).hom b) hm
      change (m.app Z).hom ((p.app Z).hom b) = (s.app Z).hom b at h1
      change (m.app Z).hom ((p.app Z).hom b) = (s.app Z).hom (hsurj Z ((p.app Z).hom b)).choose
      rw [h1]
      have hsub : (p.app Z).hom (b - (hsurj Z ((p.app Z).hom b)).choose) = 0 := by
        rw [map_sub, (hsurj Z _).choose_spec, sub_self]
      obtain ⟨a, ha⟩ := hexact Z _ hsub
      have h0 : (s.app Z).hom (b - (hsurj Z ((p.app Z).hom b)).choose) = 0 := by
        rw [← ha]; exact congrArg (fun τ : A ⟶ W => (τ.app Z).hom a) hs
      exact sub_eq_zero.mp (by rwa [← map_sub]))

/-- Characterization of cokernel colimits in `D ⥤ ModuleCat k` via pointwise surjectivity and
pointwise exactness. -/
theorem isColimit_cokernelCofork_iff_pointwise
    {k : Type u} [Field k] {D : Type*} [Category.{u} D]
    {A B F : D ⥤ ModuleCat.{u} k} (f : A ⟶ B) (p : B ⟶ F) (h : f ≫ p = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ p h)) ↔
      (∀ Z : D, Function.Surjective (p.app Z).hom ∧
        ∀ b : B.obj Z, (p.app Z).hom b = 0 → ∃ a : A.obj Z, (f.app Z).hom a = b) := by
  constructor
  · rintro ⟨hc⟩
    -- Build the pointwise quotient functor `Q : D ⥤ ModuleCat k`.
    let R (Z : D) : Submodule k (B.obj Z) := LinearMap.range (f.app Z).hom
    let Q : D ⥤ ModuleCat.{u} k :=
      { obj := fun Z => ModuleCat.of k (B.obj Z ⧸ R Z)
        map := fun {Z₁ Z₂} g => ModuleCat.ofHom
          (Submodule.mapQ (R Z₁) (R Z₂) (B.map g).hom (by
            rintro _ ⟨a, rfl⟩
            refine ⟨(A.map g).hom a, ?_⟩
            exact congrArg (fun τ : A.obj Z₁ ⟶ B.obj Z₂ => τ.hom a) (f.naturality g)))
        map_id := fun Z => by
          apply ModuleCat.hom_ext; apply Submodule.linearMap_qext
          apply LinearMap.ext; intro b
          change Submodule.Quotient.mk ((B.map (𝟙 Z)).hom b) = Submodule.Quotient.mk b
          rw [B.map_id]; rfl
        map_comp := fun {Z₁ Z₂ Z₃} g₁ g₂ => by
          apply ModuleCat.hom_ext; apply Submodule.linearMap_qext
          apply LinearMap.ext; intro b
          change Submodule.Quotient.mk ((B.map (g₁ ≫ g₂)).hom b) =
            Submodule.Quotient.mk ((B.map g₂).hom ((B.map g₁).hom b))
          rw [B.map_comp]; rfl }
    let π : B ⟶ Q :=
      { app := fun Z => ModuleCat.ofHom (R Z).mkQ
        naturality := fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; rfl }
    have hfπ : f ≫ π = 0 := by
      ext Z a
      change (R Z).mkQ ((f.app Z).hom a) = 0
      exact (Submodule.Quotient.mk_eq_zero (R Z)).mpr ⟨a, rfl⟩
    have hcQ : IsColimit (CokernelCofork.ofπ π hfπ) :=
      isColimitCokernelCoforkOfPointwise f π hfπ
        (fun Z => Submodule.mkQ_surjective (R Z))
        (fun Z b hb => (Submodule.Quotient.mk_eq_zero (R Z)).mp hb)
    let e : F ≅ Q := IsColimit.coconePointUniqueUpToIso hc hcQ
    have hpπ : p ≫ e.hom = π :=
      IsColimit.comp_coconePointUniqueUpToIso_hom hc hcQ WalkingParallelPair.one
    intro Z
    constructor
    · intro y
      obtain ⟨b, hb⟩ := Submodule.mkQ_surjective (R Z) ((e.hom.app Z).hom y)
      refine ⟨b, ?_⟩
      have h1 : (e.hom.app Z).hom ((p.app Z).hom b) = (e.hom.app Z).hom y := by
        have h2 := congrArg (fun τ : B ⟶ Q => (τ.app Z).hom b) hpπ
        exact h2.trans hb
      have hinv := congrArg (e.inv.app Z).hom h1
      have hli1 := congrArg (fun τ : F.obj Z ⟶ F.obj Z => τ.hom ((p.app Z).hom b))
        (Iso.hom_inv_id_app e Z)
      have hli2 := congrArg (fun τ : F.obj Z ⟶ F.obj Z => τ.hom y) (Iso.hom_inv_id_app e Z)
      exact hli1.symm.trans (hinv.trans hli2)
    · intro b hb
      have h1 : (π.app Z).hom b = 0 := by
        have h2 := congrArg (fun τ : B ⟶ Q => (τ.app Z).hom b) hpπ
        change (e.hom.app Z).hom ((p.app Z).hom b) = (π.app Z).hom b at h2
        rw [← h2, hb, map_zero]
      exact (Submodule.Quotient.mk_eq_zero (R Z)).mp h1
  · intro hpt
    exact ⟨isColimitCokernelCoforkOfPointwise f p h
      (fun Z => (hpt Z).1) (fun Z => (hpt Z).2)⟩

/-- `IsFinitelyPresentedContra` is closed under natural isomorphism. -/
theorem isFinitelyPresentedContra_of_iso {k : Type u} [Field k] {C : Type v} [Category.{u} C]
    [Preadditive C] [Linear k C] {F₁ F₂ : Cᵒᵖ ⥤ ModuleCat.{u} k} (e : F₁ ≅ F₂)
    (h₁ : IsFinitelyPresentedContra k F₁) : IsFinitelyPresentedContra k F₂ := by
  obtain ⟨X, Y, f, p, hfp, hColim⟩ := h₁
  have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
  refine ⟨X, Y, f, p ≫ e.hom, by rw [← Category.assoc, hfp, Limits.zero_comp], ?_⟩
  rw [isColimit_cokernelCofork_iff_pointwise]
  intro Z
  constructor
  · intro y
    obtain ⟨b, hb⟩ := (hpt Z).1 ((e.inv.app Z).hom y)
    refine ⟨b, ?_⟩
    change (e.hom.app Z).hom ((p.app Z).hom b) = y
    rw [hb]
    exact congrArg (fun τ : F₂.obj Z ⟶ F₂.obj Z => τ.hom y) (Iso.inv_hom_id_app e Z)
  · intro b hb
    apply (hpt Z).2 b
    have h1 := congrArg (e.inv.app Z).hom hb
    rw [map_zero] at h1
    have h2 := congrArg (fun τ : F₁.obj Z ⟶ F₁.obj Z => τ.hom ((p.app Z).hom b))
      (Iso.hom_inv_id_app e Z)
    exact h2.symm.trans h1

/-- `IsFinitelyPresentedCo` is closed under natural isomorphism. -/
theorem isFinitelyPresentedCo_of_iso {k : Type u} [Field k] {C : Type v} [Category.{u} C]
    [Preadditive C] [Linear k C] {G₁ G₂ : C ⥤ ModuleCat.{u} k} (e : G₁ ≅ G₂)
    (h₁ : IsFinitelyPresentedCo k G₁) : IsFinitelyPresentedCo k G₂ := by
  obtain ⟨X, Y, f, p, hfp, hColim⟩ := h₁
  have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
  refine ⟨X, Y, f, p ≫ e.hom, by rw [← Category.assoc, hfp, Limits.zero_comp], ?_⟩
  rw [isColimit_cokernelCofork_iff_pointwise]
  intro Z
  constructor
  · intro y
    obtain ⟨b, hb⟩ := (hpt Z).1 ((e.inv.app Z).hom y)
    refine ⟨b, ?_⟩
    change (e.hom.app Z).hom ((p.app Z).hom b) = y
    rw [hb]
    exact congrArg (fun τ : G₂.obj Z ⟶ G₂.obj Z => τ.hom y) (Iso.inv_hom_id_app e Z)
  · intro b hb
    apply (hpt Z).2 b
    have h1 := congrArg (e.inv.app Z).hom hb
    rw [map_zero] at h1
    have h2 := congrArg (fun τ : G₁.obj Z ⟶ G₁.obj Z => τ.hom ((p.app Z).hom b))
      (Iso.hom_inv_id_app e Z)
    exact h2.symm.trans h1

end PointwiseCokernel

/-! ### 3. Opposite exact structure and duality on `ExactK0`, `IndClasses`, and dualizing varieties -/

section OppositeExact

variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The opposite exact structure `Eᵒᵖ` on `Cᵒᵖ`. -/
noncomputable def exactStructureOp (E : Statement.ExactStructure C) :
    Statement.ExactStructure Cᵒᵖ :=
  exactStructureOfTauCeti (exactStructureToTauCeti E).op

@[simp]
theorem exactStructureOp_conflation (E : Statement.ExactStructure C) (S : ShortComplex Cᵒᵖ) :
    (exactStructureOp E).Conflation S ↔ E.Conflation S.unop :=
  TauCeti.ExactStructure.op_conflation (exactStructureToTauCeti E) S

theorem exactStructureOp_conflation_op (E : Statement.ExactStructure C) (S : ShortComplex C) :
    (exactStructureOp E).Conflation S.op ↔ E.Conflation S :=
  TauCeti.ExactStructure.op_conflation_op_iff (exactStructureToTauCeti E) S

theorem exactStructureOp_isInflation_iff (E : Statement.ExactStructure C) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) :
    (exactStructureOp E).IsInflation f ↔ E.IsDeflation f.unop := by
  rw [← exactStructureToTauCeti_isDeflation]
  rw [← TauCeti.ExactStructure.op_isInflation_iff (exactStructureToTauCeti E) f]
  exact ((exactStructureToTauCeti E).op.isInflation_iff f).symm

theorem exactStructureOp_isDeflation_iff (E : Statement.ExactStructure C) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) :
    (exactStructureOp E).IsDeflation f ↔ E.IsInflation f.unop := by
  rw [← exactStructureToTauCeti_isInflation]
  rw [← TauCeti.ExactStructure.op_isDeflation_iff (exactStructureToTauCeti E) f]
  exact ((exactStructureToTauCeti E).op.isDeflation_iff f).symm

theorem exactStructureOp_isProjective_iff (E : Statement.ExactStructure C) (X : C) :
    (exactStructureOp E).IsProjective (op X) ↔ E.IsInjective X := by
  constructor
  · intro h A B i hi f
    have hi' : (exactStructureOp E).IsDeflation i.op :=
      (exactStructureOp_isDeflation_iff E i.op).mpr hi
    obtain ⟨g, hg⟩ := h hi' f.op
    exact ⟨g.unop, congrArg Quiver.Hom.unop hg⟩
  · intro h A B p hp f
    have hp' : E.IsInflation p.unop := (exactStructureOp_isDeflation_iff E p).mp hp
    obtain ⟨g, hg⟩ := h hp' f.unop
    exact ⟨g.op, congrArg Quiver.Hom.op hg⟩

theorem exactStructureOp_isInjective_iff (E : Statement.ExactStructure C) (X : C) :
    (exactStructureOp E).IsInjective (op X) ↔ E.IsProjective X := by
  constructor
  · intro h A B p hp f
    have hp' : (exactStructureOp E).IsInflation p.op :=
      (exactStructureOp_isInflation_iff E p.op).mpr hp
    obtain ⟨g, hg⟩ := h hp' f.op
    exact ⟨g.unop, congrArg Quiver.Hom.unop hg⟩
  · intro h A B i hi f
    have hi' : E.IsDeflation i.unop := (exactStructureOp_isInflation_iff E i).mp hi
    obtain ⟨g, hg⟩ := h hi' f.unop
    exact ⟨g.op, congrArg Quiver.Hom.op hg⟩

/-- Opposite of `finPower X n` is isomorphic to `finPower (op X) n`. -/
noncomputable def opFinPowerIso (X : C) : ∀ n : ℕ, op (finPower X n) ≅ finPower (op X) n
  | 0 => (isZero_zero C).op.iso (isZero_zero Cᵒᵖ)
  | n + 1 =>
    let ih := opFinPowerIso X n
    let eBip : op (finPower X n ⊞ X) ≅ op (finPower X n) ⊞ op X :=
      { hom := biprod.lift biprod.inl.op biprod.inr.op
        inv := biprod.desc biprod.fst.op biprod.snd.op
        hom_inv_id := by
          rw [biprod.lift_desc, ← op_comp, ← op_comp, ← op_add, biprod.total, op_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← op_comp,
                biprod.inl_fst, op_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← op_comp,
                biprod.inr_fst, op_zero, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← op_comp,
                biprod.inl_snd, op_zero, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← op_comp,
                biprod.inr_snd, op_id, Category.comp_id, biprod.inr_snd] }
    eBip ≪≫ biprod.mapIso ih (Iso.refl (op X))

theorem inAdd_op_iff (I X : C) : InAdd (op I) (op X) ↔ InAdd I X := by
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    let e := opFinPowerIso I n
    refine ⟨n, ⟨{
      i := (e.hom ≫ r.r).unop
      r := (r.i ≫ e.inv).unop
      retract := by
        rw [← unop_comp, Category.assoc, e.inv_hom_id_assoc, r.retract, unop_id] }⟩⟩
  · rintro ⟨n, ⟨r⟩⟩
    let e := opFinPowerIso I n
    refine ⟨n, ⟨{
      i := r.r.op ≫ e.hom
      r := e.inv ≫ r.i.op
      retract := by
        rw [Category.assoc, e.hom_inv_id_assoc, ← op_comp, r.retract, op_id] }⟩⟩

theorem exactStructureOp_isProjectiveGenerator_iff (E : Statement.ExactStructure C) (I : C) :
    IsProjectiveGenerator (exactStructureOp E) (op I) ↔ IsInjectiveCogenerator E I := by
  constructor
  · rintro ⟨hProj, hGen⟩
    refine ⟨(exactStructureOp_isProjective_iff E I).mp hProj, fun X => ?_⟩
    obtain ⟨Jop, pop, hInAdd, hDefl⟩ := hGen (op X)
    refine ⟨Jop.unop, pop.unop, ?_, (exactStructureOp_isDeflation_iff E pop).mp hDefl⟩
    exact (inAdd_op_iff I Jop.unop).mp (by simpa using hInAdd)
  · rintro ⟨hInj, hCogen⟩
    refine ⟨(exactStructureOp_isProjective_iff E I).mpr hInj, fun Xop => ?_⟩
    obtain ⟨J, i, hInAdd, hInfl⟩ := hCogen Xop.unop
    exact ⟨op J, i.op, (inAdd_op_iff I J).mpr hInAdd,
      (exactStructureOp_isDeflation_iff E i.op).mpr hInfl⟩

theorem isIndecomposable_op_iff (X : C) :
    Statement.IsIndecomposable (op X) ↔ Statement.IsIndecomposable X := by
  constructor
  · rintro ⟨hnz, hdec⟩
    refine ⟨fun h0 => hnz h0.op, fun A B ⟨e⟩ => ?_⟩
    let eBip : op (A ⊞ B) ≅ op A ⊞ op B :=
      { hom := biprod.lift biprod.inl.op biprod.inr.op
        inv := biprod.desc biprod.fst.op biprod.snd.op
        hom_inv_id := by
          rw [biprod.lift_desc, ← op_comp, ← op_comp, ← op_add, biprod.total, op_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← op_comp,
                biprod.inl_fst, op_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← op_comp,
                biprod.inr_fst, op_zero, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← op_comp,
                biprod.inl_snd, op_zero, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← op_comp,
                biprod.inr_snd, op_id, Category.comp_id, biprod.inr_snd] }
    rcases hdec (op A) (op B) ⟨e.op.symm ≪≫ eBip⟩ with hA | hB
    · exact Or.inl hA.unop
    · exact Or.inr hB.unop
  · rintro ⟨hnz, hdec⟩
    refine ⟨fun h0 => hnz h0.unop, fun A B ⟨e⟩ => ?_⟩
    let eBip : A.unop ⊞ B.unop ≅ (A ⊞ B).unop :=
      { hom := biprod.desc biprod.fst.unop biprod.snd.unop
        inv := biprod.lift biprod.inl.unop biprod.inr.unop
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← unop_comp,
                biprod.inl_fst, unop_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← unop_comp,
                biprod.inr_fst, unop_zero, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← unop_comp,
                biprod.inl_snd, unop_zero, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← unop_comp,
                biprod.inr_snd, unop_id, Category.comp_id, biprod.inr_snd]
        inv_hom_id := by
          rw [biprod.lift_desc, ← unop_comp, ← unop_comp, ← unop_add, biprod.total, unop_id] }
    rcases hdec A.unop B.unop ⟨e.unop.symm ≪≫ eBip.symm⟩ with hA | hB
    · exact Or.inl hA.op
    · exact Or.inr hB.op

/-- Helper: `isoClassOf X = isoClassOf Y ↔ Nonempty (X ≅ Y)`. -/
theorem isoClassOf_eq_iff {D : Type*} [Category.{u} D] [EssentiallySmall.{u} D] {X Y : D} :
    isoClassOf X = isoClassOf Y ↔ Nonempty (X ≅ Y) := by
  change Quotient.mk (isoSetoid (SmallModel.{u} D)) ((equivSmallModel.{u} D).functor.obj X) =
    Quotient.mk (isoSetoid (SmallModel.{u} D)) ((equivSmallModel.{u} D).functor.obj Y) ↔
    Nonempty (X ≅ Y)
  rw [Quotient.eq]
  change Nonempty ((equivSmallModel.{u} D).functor.obj X ≅ (equivSmallModel.{u} D).functor.obj Y) ↔
    Nonempty (X ≅ Y)
  constructor
  · rintro ⟨e⟩
    exact ⟨(equivSmallModel.{u} D).unitIso.app X ≪≫
      (equivSmallModel.{u} D).inverse.mapIso e ≪≫ ((equivSmallModel.{u} D).unitIso.app Y).symm⟩
  · rintro ⟨e⟩
    exact ⟨(equivSmallModel.{u} D).functor.mapIso e⟩

/-- Every element of `IsoClass D` is of the form `isoClassOf X` for some `X : D`. -/
theorem exists_isoClassOf {D : Type*} [Category.{u} D] [EssentiallySmall.{u} D] (c : IsoClass D) :
    ∃ X : D, c = isoClassOf X := by
  refine Quotient.inductionOn c fun s => ?_
  refine ⟨(equivSmallModel.{u} D).inverse.obj s, ?_⟩
  change Quotient.mk (isoSetoid (SmallModel.{u} D)) s =
    Quotient.mk (isoSetoid (SmallModel.{u} D)) _
  apply Quotient.sound
  exact ⟨((equivSmallModel.{u} D).counitIso.app s).symm⟩

/-- Equivalence `IsoClass C ≃ IsoClass Cᵒᵖ` sending `[X] ↦ [op X]`. -/
noncomputable def isoClassOpEquiv [EssentiallySmall.{u} C] : IsoClass C ≃ IsoClass Cᵒᵖ :=
  let toFun : IsoClass C → IsoClass Cᵒᵖ := fun c =>
    isoClassOf (op (exists_isoClassOf c).choose)
  let invFun : IsoClass Cᵒᵖ → IsoClass C := fun c =>
    isoClassOf (exists_isoClassOf c).choose.unop
  have hto : ∀ X : C, toFun (isoClassOf X) = isoClassOf (op X) := fun X => by
    dsimp only [toFun]
    rw [isoClassOf_eq_iff]
    obtain ⟨e⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
    exact ⟨e.op.symm⟩
  have hinv : ∀ X : Cᵒᵖ, invFun (isoClassOf X) = isoClassOf X.unop := fun X => by
    dsimp only [invFun]
    rw [isoClassOf_eq_iff]
    obtain ⟨e⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
    exact ⟨e.unop.symm⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun c => by
      obtain ⟨X, rfl⟩ := exists_isoClassOf c
      rw [hto, hinv]
    right_inv := fun c => by
      obtain ⟨X, rfl⟩ := exists_isoClassOf c
      rw [hinv, hto] }

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
theorem isoClassOpEquiv_of [EssentiallySmall.{u} C] (X : C) :
    isoClassOpEquiv (isoClassOf X) = isoClassOf (op X) := by
  change isoClassOf (op (exists_isoClassOf (isoClassOf X)).choose) = isoClassOf (op X)
  rw [isoClassOf_eq_iff]
  obtain ⟨e⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
  exact ⟨e.op.symm⟩

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
theorem isoClassOpEquiv_symm_of [EssentiallySmall.{u} C] (X : Cᵒᵖ) :
    isoClassOpEquiv.symm (isoClassOf X) = isoClassOf X.unop := by
  change isoClassOf (exists_isoClassOf (isoClassOf X)).choose.unop = isoClassOf X.unop
  rw [isoClassOf_eq_iff]
  obtain ⟨e⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
  exact ⟨e.unop.symm⟩

/-- `ExactK0 E ≃+ ExactK0 (exactStructureOp E)`. -/
noncomputable def exactK0OpEquiv [EssentiallySmall.{u} C] (E : Statement.ExactStructure C) :
    ExactK0 E ≃+ ExactK0 (exactStructureOp E) := by
  let fFree : FreeAddCommGroup (IsoClass C) →+ FreeAddCommGroup (IsoClass Cᵒᵖ) :=
    FreeAddCommGroup.map isoClassOpEquiv
  let gFree : FreeAddCommGroup (IsoClass Cᵒᵖ) →+ FreeAddCommGroup (IsoClass C) :=
    FreeAddCommGroup.map isoClassOpEquiv.symm
  have hf_le : conflationRelations E ≤ (conflationRelations (exactStructureOp E)).comap fFree := by
    rw [conflationRelations, AddSubgroup.closure_le]
    rintro _ ⟨S, hS, rfl⟩
    change fFree _ ∈ conflationRelations (exactStructureOp E)
    have hmap : ∀ c : IsoClass C, fFree (FreeAddCommGroup.of c) =
        FreeAddCommGroup.of (isoClassOpEquiv c) := fun _ => rfl
    rw [map_sub, map_sub, hmap, hmap, hmap, isoClassOpEquiv_of, isoClassOpEquiv_of,
      isoClassOpEquiv_of]
    have hmem : FreeAddCommGroup.of (isoClassOf S.op.X₂) -
        FreeAddCommGroup.of (isoClassOf S.op.X₁) -
        FreeAddCommGroup.of (isoClassOf S.op.X₃) ∈ conflationRelations (exactStructureOp E) :=
      AddSubgroup.subset_closure ⟨S.op, (exactStructureOp_conflation_op E S).mpr hS, rfl⟩
    have hrew : FreeAddCommGroup.of (isoClassOf (op S.X₂)) -
        FreeAddCommGroup.of (isoClassOf (op S.X₁)) -
        FreeAddCommGroup.of (isoClassOf (op S.X₃)) =
        FreeAddCommGroup.of (isoClassOf S.op.X₂) -
        FreeAddCommGroup.of (isoClassOf S.op.X₁) -
        FreeAddCommGroup.of (isoClassOf S.op.X₃) := by
      change FreeAddCommGroup.of (isoClassOf (op S.X₂)) -
          FreeAddCommGroup.of (isoClassOf (op S.X₁)) -
          FreeAddCommGroup.of (isoClassOf (op S.X₃)) =
        FreeAddCommGroup.of (isoClassOf (op S.X₂)) -
          FreeAddCommGroup.of (isoClassOf (op S.X₃)) -
          FreeAddCommGroup.of (isoClassOf (op S.X₁))
      abel
    rw [hrew]; exact hmem
  have hg_le : conflationRelations (exactStructureOp E) ≤ (conflationRelations E).comap gFree := by
    rw [conflationRelations, AddSubgroup.closure_le]
    rintro _ ⟨S, hS, rfl⟩
    change gFree _ ∈ conflationRelations E
    have hmap : ∀ c : IsoClass Cᵒᵖ, gFree (FreeAddCommGroup.of c) =
        FreeAddCommGroup.of (isoClassOpEquiv.symm c) := fun _ => rfl
    rw [map_sub, map_sub, hmap, hmap, hmap, isoClassOpEquiv_symm_of, isoClassOpEquiv_symm_of,
      isoClassOpEquiv_symm_of]
    have hmem : FreeAddCommGroup.of (isoClassOf S.unop.X₂) -
        FreeAddCommGroup.of (isoClassOf S.unop.X₁) -
        FreeAddCommGroup.of (isoClassOf S.unop.X₃) ∈ conflationRelations E :=
      AddSubgroup.subset_closure ⟨S.unop, (exactStructureOp_conflation E S).mp hS, rfl⟩
    have hrew : FreeAddCommGroup.of (isoClassOf S.X₂.unop) -
        FreeAddCommGroup.of (isoClassOf S.X₁.unop) -
        FreeAddCommGroup.of (isoClassOf S.X₃.unop) =
        FreeAddCommGroup.of (isoClassOf S.unop.X₂) -
        FreeAddCommGroup.of (isoClassOf S.unop.X₁) -
        FreeAddCommGroup.of (isoClassOf S.unop.X₃) := by
      change FreeAddCommGroup.of (isoClassOf S.X₂.unop) -
          FreeAddCommGroup.of (isoClassOf S.X₁.unop) -
          FreeAddCommGroup.of (isoClassOf S.X₃.unop) =
        FreeAddCommGroup.of (isoClassOf S.X₂.unop) -
          FreeAddCommGroup.of (isoClassOf S.X₃.unop) -
          FreeAddCommGroup.of (isoClassOf S.X₁.unop)
      abel
    rw [hrew]; exact hmem
  let toFun : ExactK0 E →+ ExactK0 (exactStructureOp E) :=
    QuotientAddGroup.map (conflationRelations E) (conflationRelations (exactStructureOp E)) fFree hf_le
  let invFun : ExactK0 (exactStructureOp E) →+ ExactK0 E :=
    QuotientAddGroup.map (conflationRelations (exactStructureOp E)) (conflationRelations E) gFree hg_le
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => QuotientAddGroup.induction_on x fun a => by
        change QuotientAddGroup.mk (gFree (fFree a)) = QuotientAddGroup.mk a
        congr 1
        induction a using FreeAddCommGroup.induction_on with
        | zero => simp
        | of c => simp [fFree, gFree]
        | neg c => simp [fFree, gFree]
        | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun y => QuotientAddGroup.induction_on y fun b => by
        change QuotientAddGroup.mk (fFree (gFree b)) = QuotientAddGroup.mk b
        congr 1
        induction b using FreeAddCommGroup.induction_on with
        | zero => simp
        | of c => simp [fFree, gFree]
        | neg c => simp [fFree, gFree]
        | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      map_add' := toFun.map_add }

/-- `IndClasses (exactStructureOp E).IsProjective ≃ IndClasses E.IsInjective`. -/
noncomputable def indClassesOpProjectiveEquiv [EssentiallySmall.{u} C]
    (E : Statement.ExactStructure C) :
    IndClasses (exactStructureOp E).IsProjective ≃ IndClasses E.IsInjective where
  toFun c :=
    ⟨isoClassOpEquiv.symm c.1, by
      obtain ⟨Xop, hX, hP, hInd⟩ := c.2
      refine ⟨Xop.unop, ?_, (exactStructureOp_isProjective_iff E Xop.unop).mp (by simpa using hP),
        (isIndecomposable_op_iff Xop.unop).mp (by simpa using hInd)⟩
      rw [hX, isoClassOpEquiv_symm_of]⟩
  invFun c :=
    ⟨isoClassOpEquiv c.1, by
      obtain ⟨X, hX, hI, hInd⟩ := c.2
      refine ⟨op X, ?_, (exactStructureOp_isProjective_iff E X).mpr hI,
        (isIndecomposable_op_iff X).mpr hInd⟩
      rw [hX, isoClassOpEquiv_of]⟩
  left_inv c := Subtype.ext (isoClassOpEquiv.apply_symm_apply c.1)
  right_inv c := Subtype.ext (isoClassOpEquiv.symm_apply_apply c.1)

/-- `IndClasses (exactStructureOp E).IsInjective ≃ IndClasses E.IsProjective`. -/
noncomputable def indClassesOpInjectiveEquiv [EssentiallySmall.{u} C]
    (E : Statement.ExactStructure C) :
    IndClasses (exactStructureOp E).IsInjective ≃ IndClasses E.IsProjective where
  toFun c :=
    ⟨isoClassOpEquiv.symm c.1, by
      obtain ⟨Xop, hX, hI, hInd⟩ := c.2
      refine ⟨Xop.unop, ?_, (exactStructureOp_isInjective_iff E Xop.unop).mp (by simpa using hI),
        (isIndecomposable_op_iff Xop.unop).mp (by simpa using hInd)⟩
      rw [hX, isoClassOpEquiv_symm_of]⟩
  invFun c :=
    ⟨isoClassOpEquiv c.1, by
      obtain ⟨X, hX, hP, hInd⟩ := c.2
      refine ⟨op X, ?_, (exactStructureOp_isInjective_iff E X).mpr hP,
        (isIndecomposable_op_iff X).mpr hInd⟩
      rw [hX, isoClassOpEquiv_of]⟩
  left_inv c := Subtype.ext (isoClassOpEquiv.apply_symm_apply c.1)
  right_inv c := Subtype.ext (isoClassOpEquiv.symm_apply_apply c.1)

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Split endomorphism rings are preserved under `op`. -/
theorem isSplitEnd_op_iff (k : Type u) [Field k] [Linear k C] (X : C) :
    IsSplitEnd k (op X) ↔ IsSplitEnd k X := by
  constructor
  · intro h f
    obtain ⟨c, n, hn⟩ := h f.op
    refine ⟨c, n, ?_⟩
    have hpow : ∀ m : ℕ, (End.of (f - c • 𝟙 X) ^ m).asHom.op =
        (End.of (f.op - c • 𝟙 (op X)) ^ m).asHom := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, pow_succ']
        change ((f - c • 𝟙 X) ≫ (End.of (f - c • 𝟙 X) ^ m).asHom).op =
          (End.of (f.op - c • 𝟙 (op X)) ^ m).asHom ≫ (f.op - c • 𝟙 (op X))
        rw [op_comp, ih]
        rfl
    apply End.ext
    have h1 := congrArg Quiver.Hom.unop (hpow n)
    rw [hn] at h1
    exact h1
  · intro h f
    obtain ⟨c, n, hn⟩ := h f.unop
    refine ⟨c, n, ?_⟩
    have hpow : ∀ m : ℕ, (End.of (f - c • 𝟙 (op X)) ^ m).asHom.unop =
        (End.of (f.unop - c • 𝟙 X) ^ m).asHom := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, pow_succ']
        change ((f - c • 𝟙 (op X)) ≫ (End.of (f - c • 𝟙 (op X)) ^ m).asHom).unop =
          (End.of (f.unop - c • 𝟙 X) ^ m).asHom ≫ (f.unop - c • 𝟙 X)
        rw [unop_comp, ih]
        rfl
    apply End.ext
    have h1 := congrArg Quiver.Hom.op (hpow n)
    rw [hn] at h1
    exact h1

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- If `C` is a dualizing `k`-variety, then `Cᵒᵖ` is also a dualizing `k`-variety. -/
theorem isDualizingVariety_op (k : Type u) [Field k] [Linear k C]
    (hD : IsDualizingVariety k C) : IsDualizingVariety k Cᵒᵖ := by
  let eOpOp := opOpEquivalence C
  constructor
  · intro F ⟨X, Y, f, p, hfp, hColim⟩
    have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
    let G : C ⥤ ModuleCat.{u} k := eOpOp.inverse ⋙ F
    let pG : (linearCoyoneda k C).obj Y ⟶ G :=
      { app := fun Z => ModuleCat.ofHom
          { toFun := fun g => (p.app (op (op Z))).hom g.op
            map_add' := fun _ _ => map_add _ _ _
            map_smul' := fun _ _ => LinearMap.map_smul _ _ _ }
        naturality := fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          exact congrArg (fun τ : _ ⟶ F.obj (op (op Z₂)) => τ.hom u.op)
            (p.naturality g.op.op) }
    have hfpG : (linearCoyoneda k C).map f.unop.op ≫ pG = 0 := by
      ext Z u
      exact congrArg (fun τ : (linearYoneda k Cᵒᵖ).obj X ⟶ F => (τ.app (op (op Z))).hom u.op) hfp
    have hG_fp : IsFinitelyPresentedCo k G := by
      refine ⟨X.unop, Y.unop, f.unop, pG, hfpG, ?_⟩
      rw [isColimit_cokernelCofork_iff_pointwise]
      intro Z
      refine ⟨fun y => ?_, fun b hb => ?_⟩
      · obtain ⟨b, hb⟩ := (hpt (op (op Z))).1 y
        exact ⟨b.unop, hb⟩
      · obtain ⟨a, ha⟩ := (hpt (op (op Z))).2 b.op hb
        exact ⟨a.unop, congrArg Quiver.Hom.unop ha⟩
    obtain ⟨A, B, g, q, hgq, hColimQ⟩ := hD.2 G hG_fp
    have hptQ := (isColimit_cokernelCofork_iff_pointwise _ _ hgq).mp hColimQ
    let q' : (linearCoyoneda k Cᵒᵖ).obj (op (op B)) ⟶ pointwiseDualContra k F :=
      { app := fun Z =>
          (ModuleCat.ofHom
            ({ toFun := fun u => u.unop
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl } :
              ((linearCoyoneda k Cᵒᵖ).obj (op (op B))).obj Z →ₗ[k]
                ((linearYoneda k C).obj B).obj Z)) ≫ q.app Z
        naturality := fun {Z₁ Z₂} h => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          have hnat := q.naturality h
          exact congrArg (fun τ : ((linearYoneda k C).obj B).obj Z₁ ⟶
              (pointwiseDualCo k G).obj Z₂ => τ.hom u.unop) hnat }
    have hgq' : (linearCoyoneda k Cᵒᵖ).map g.op.op ≫ q' = 0 := by
      ext Z u
      exact congrArg (fun τ : (linearYoneda k C).obj A ⟶ pointwiseDualCo k G =>
        (τ.app Z).hom u.unop) hgq
    refine ⟨op A, op B, g.op, q', hgq', ?_⟩
    rw [isColimit_cokernelCofork_iff_pointwise]
    intro Z
    refine ⟨fun y => ?_, fun b hb => ?_⟩
    · obtain ⟨u, hu⟩ := (hptQ Z).1 y
      exact ⟨u.op, hu⟩
    · obtain ⟨a, ha⟩ := (hptQ Z).2 b.unop hb
      exact ⟨a.op, congrArg Quiver.Hom.op ha⟩
  · intro G ⟨X, Y, f, p, hfp, hColim⟩
    have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
    let pF : (linearYoneda k C).obj Y.unop ⟶ G :=
      { app := fun Z => ModuleCat.ofHom
          ({ toFun := fun u => (p.app Z).hom u.op
             map_add' := fun _ _ => map_add _ _ _
             map_smul' := fun _ _ => LinearMap.map_smul _ _ _ } :
            ((linearYoneda k C).obj Y.unop).obj Z →ₗ[k] G.obj Z)
        naturality := fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          have hnat := p.naturality g
          exact congrArg (fun τ : ((linearCoyoneda k Cᵒᵖ).obj (op Y)).obj Z₁ ⟶ G.obj Z₂ =>
            τ.hom u.op) hnat }
    have hfpF : (linearYoneda k C).map f.unop ≫ pF = 0 := by
      ext Z u
      exact congrArg (fun τ : (linearCoyoneda k Cᵒᵖ).obj (op X) ⟶ G =>
        (τ.app Z).hom u.op) hfp
    have hG_fp : IsFinitelyPresentedContra k G := by
      refine ⟨X.unop, Y.unop, f.unop, pF, hfpF, ?_⟩
      rw [isColimit_cokernelCofork_iff_pointwise]
      intro Z
      refine ⟨fun y => ?_, fun b hb => ?_⟩
      · obtain ⟨b, hb⟩ := (hpt Z).1 y
        exact ⟨b.unop, hb⟩
      · obtain ⟨a, ha⟩ := (hpt Z).2 b.op hb
        exact ⟨a.unop, congrArg Quiver.Hom.unop ha⟩
    obtain ⟨A, B, g, q, hgq, hColimQ⟩ := hD.1 G hG_fp
    have hptQ := (isColimit_cokernelCofork_iff_pointwise _ _ hgq).mp hColimQ
    let q' : (linearYoneda k Cᵒᵖ).obj (op B) ⟶ pointwiseDualCo k G :=
      { app := fun Z =>
          (ModuleCat.ofHom
            ({ toFun := fun u => u.unop
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl } :
              ((linearYoneda k Cᵒᵖ).obj (op B)).obj Z →ₗ[k]
                ((linearCoyoneda k C).obj (op B)).obj Z.unop.unop)) ≫ q.app Z.unop.unop
        naturality := fun {Z₁ Z₂} h => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          have hnat := q.naturality h.unop.unop
          exact congrArg (fun τ : ((linearCoyoneda k C).obj (op B)).obj Z₁.unop.unop ⟶
              (pointwiseDualContra k G).obj Z₂.unop.unop => τ.hom u.unop) hnat }
    have hgq' : (linearYoneda k Cᵒᵖ).map g.op ≫ q' = 0 := by
      ext Z u
      exact congrArg (fun τ : (linearCoyoneda k C).obj (op A) ⟶ pointwiseDualContra k G =>
        (τ.app Z.unop.unop).hom u.unop) hgq
    refine ⟨op A, op B, g.op, q', hgq', ?_⟩
    rw [isColimit_cokernelCofork_iff_pointwise]
    intro Z
    refine ⟨fun y => ?_, fun b hb => ?_⟩
    · obtain ⟨u, hu⟩ := (hptQ Z.unop.unop).1 y
      exact ⟨u.op, hu⟩
    · obtain ⟨a, ha⟩ := (hptQ Z.unop.unop).2 b.unop hb
      exact ⟨a.op, congrArg Quiver.Hom.op ha⟩

end OppositeExact

/-! ### 4. Inherited exact structure on `𝒞.FullSubcategory` and transport along exact equivalences -/

section InheritedAndEquiv

variable {k : Type u} [Field k]

/-- For an extension- and summand-closed subcategory `𝒞 ⊆ RightMod Λ`, `𝒞.FullSubcategory`
inherits a Quillen exact structure whose conflations are the short exact sequences in `RightMod Λ`
with all three terms in `𝒞`. -/
noncomputable def inheritedExactStructure {Λ : Type u} [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞) :
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    letI : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
    letI : 𝒞.ContainsZero := h𝒞.2.1
    letI : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
    letI : 𝒞.IsClosedUnderBinaryProducts :=
      ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1).isClosedUnderBinaryProducts
    Statement.ExactStructure 𝒞.FullSubcategory := by
  let _ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let _ : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  let _ : 𝒞.ContainsZero := h𝒞.2.1
  let _ : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
  have hExt : (TauCeti.ExactStructure.abelian (RightMod Λ)).IsExtensionClosed 𝒞 :=
    (TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1
  let _ : 𝒞.IsClosedUnderBinaryProducts := hExt.isClosedUnderBinaryProducts
  exact exactStructureOfTauCeti
    ((TauCeti.ExactStructure.abelian (RightMod Λ)).fullSubcategory 𝒞 hExt)

/-- Conflations in `inheritedExactStructure` are precisely short exact sequences in `RightMod Λ`. -/
theorem inheritedExactStructure_conflation {Λ : Type u} [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞)
    (S : ShortComplex 𝒞.FullSubcategory) :
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    letI : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
    letI : 𝒞.ContainsZero := h𝒞.2.1
    letI : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
    letI : 𝒞.IsClosedUnderBinaryProducts :=
      ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1).isClosedUnderBinaryProducts
    (inheritedExactStructure (k := k) h𝒞).Conflation S ↔ (S.map 𝒞.ι).ShortExact := by
  let _ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let _ : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  let _ : 𝒞.ContainsZero := h𝒞.2.1
  let _ : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
  have hExt : (TauCeti.ExactStructure.abelian (RightMod Λ)).IsExtensionClosed 𝒞 :=
    (TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1
  let _ : 𝒞.IsClosedUnderBinaryProducts := hExt.isClosedUnderBinaryProducts
  rw [inheritedExactStructure, exactStructureOfTauCeti_conflation,
    TauCeti.ExactStructure.fullSubcategory_conflation_iff]
  exact TauCeti.ExactStructure.abelian_conflation (S.map 𝒞.ι)

/-- `𝒞.FullSubcategory` is idempotent complete when `𝒞` is closed under retracts. -/
theorem isIdempotentComplete_fullSubcategory {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsStableUnderRetracts] :
    IsIdempotentComplete 𝒞.FullSubcategory := by
  refine ⟨fun X e he => ?_⟩
  let eAmb : X.obj ⟶ X.obj := 𝒞.ι.map e
  have heAmb : eAmb ≫ eAmb = eAmb := by
    rw [← 𝒞.ι.map_comp, he]
  let Y : RightMod Λ := Limits.image eAmb
  let hRet : Retract Y X.obj :=
    { i := Limits.image.ι eAmb
      r := Limits.factorThruImage eAmb
      retract := by
        apply (cancel_mono (Limits.image.ι eAmb)).mp
        rw [Category.assoc, Limits.image.fac, Category.id_comp]
        apply (cancel_epi (Limits.factorThruImage eAmb)).mp
        rw [Limits.image.fac_assoc, heAmb, Limits.image.fac] }
  have hY : 𝒞 Y := 𝒞.prop_of_retract hRet X.property
  refine ⟨⟨Y, hY⟩, ObjectProperty.homMk hRet.i, ObjectProperty.homMk hRet.r, ?_, ?_⟩
  · apply ObjectProperty.hom_ext; exact hRet.retract
  · apply ObjectProperty.hom_ext
    exact Limits.image.fac eAmb

/-- Given an exact equivalence `e : C ≌ 𝒞.FullSubcategory` with `e.functor` exact and
reflecting conflations, `E.IsProjective X ↔ IsSubcatProjective 𝒞 (e.functor.obj X).obj`. -/
theorem isProjective_iff_of_exactEquiv
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {E : Statement.ExactStructure C}
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) [e.functor.Additive]
    (hExact : ∀ S : ShortComplex C, E.Conflation S ↔ ((S.map e.functor).map 𝒞.ι).ShortExact)
    (Q : C) :
    E.IsProjective Q ↔ IsSubcatProjective 𝒞 (e.functor.obj Q).obj := by
  let F := e.functor ⋙ 𝒞.ι
  have hF_exact : ∀ S : ShortComplex C, E.Conflation S ↔ (S.map F).ShortExact := hExact
  have hF_ff : ∀ {X Y : C}, Function.Bijective (fun f : X ⟶ Y => F.map f) := fun {X Y} => by
    have h1 := e.fullyFaithfulFunctor.map_bijective (X := X) (Y := Y)
    have h2 : Function.Bijective (fun f : e.functor.obj X ⟶ e.functor.obj Y => 𝒞.ι.map f) :=
      (ObjectProperty.fullyFaithfulι 𝒞).map_bijective (e.functor.obj X) (e.functor.obj Y)
    exact h2.comp h1
  constructor
  · intro hQ
    refine ⟨(e.functor.obj Q).property, fun S hS h₁ h₂ h₃ f => ?_⟩
    -- Pull `S` back to `C` via `e.inverse`.
    let X₁ := e.inverse.obj ⟨S.X₁, h₁⟩
    let X₂ := e.inverse.obj ⟨S.X₂, h₂⟩
    let X₃ := e.inverse.obj ⟨S.X₃, h₃⟩
    let e₁ : F.obj X₁ ≅ S.X₁ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₁, h₁⟩)
    let e₂ : F.obj X₂ ≅ S.X₂ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₂, h₂⟩)
    let e₃ : F.obj X₃ ≅ S.X₃ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₃, h₃⟩)
    let sf : (⟨S.X₁, h₁⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₂, h₂⟩ := ObjectProperty.homMk S.f
    let sg : (⟨S.X₂, h₂⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₃, h₃⟩ := ObjectProperty.homMk S.g
    let T : ShortComplex C :=
      ShortComplex.mk (e.inverse.map sf) (e.inverse.map sg) (by
        rw [← e.inverse.map_comp]
        have h0 : sf ≫ sg = 0 := by apply ObjectProperty.hom_ext; exact S.zero
        rw [h0, e.inverse.map_zero])
    let eTS : T.map F ≅ S :=
      ShortComplex.isoMk e₁ e₂ e₃
        (congrArg 𝒞.ι.map (e.counit.naturality sf)).symm
        (congrArg 𝒞.ι.map (e.counit.naturality sg)).symm
    have hT : E.Conflation T := (hF_exact T).mpr (ShortComplex.shortExact_of_iso eTS.symm hS)
    obtain ⟨f', hf'⟩ := hF_ff.2 (f ≫ e₃.inv)
    dsimp only at hf'
    obtain ⟨g', hg'⟩ := hQ ⟨T.X₁, T.f, T.zero, hT⟩ f'
    refine ⟨F.map g' ≫ e₂.hom, ?_⟩
    have hcomm : e₂.hom ≫ S.g = F.map T.g ≫ e₃.hom := eTS.hom.comm₂₃
    rw [Category.assoc, hcomm, ← Category.assoc, ← F.map_comp, hg', hf', Category.assoc,
      e₃.inv_hom_id, Category.comp_id]
  · intro ⟨_, hQ⟩ A B p ⟨K, i, hi, hS⟩ f
    have hFS : (ShortComplex.mk (F.map i) (F.map p) (by rw [← F.map_comp, hi, F.map_zero])).ShortExact :=
      (hF_exact (ShortComplex.mk i p hi)).mp hS
    obtain ⟨g, hg⟩ := hQ _ hFS (e.functor.obj K).property (e.functor.obj A).property
      (e.functor.obj B).property (F.map f)
    obtain ⟨g', hg'⟩ := hF_ff.2 g
    dsimp only at hg'
    refine ⟨g', hF_ff.1 ?_⟩
    dsimp only
    rw [F.map_comp, hg', hg]

/-- Given an exact equivalence `e : C ≌ 𝒞.FullSubcategory`,
`E.IsInjective J ↔ IsSubcatInjective 𝒞 (e.functor.obj J).obj`. -/
theorem isInjective_iff_of_exactEquiv
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {E : Statement.ExactStructure C}
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) [e.functor.Additive]
    (hExact : ∀ S : ShortComplex C, E.Conflation S ↔ ((S.map e.functor).map 𝒞.ι).ShortExact)
    (J : C) :
    E.IsInjective J ↔ IsSubcatInjective 𝒞 (e.functor.obj J).obj := by
  let F := e.functor ⋙ 𝒞.ι
  have hF_exact : ∀ S : ShortComplex C, E.Conflation S ↔ (S.map F).ShortExact := hExact
  have hF_ff : ∀ {X Y : C}, Function.Bijective (fun f : X ⟶ Y => F.map f) := fun {X Y} => by
    have h1 := e.fullyFaithfulFunctor.map_bijective (X := X) (Y := Y)
    have h2 : Function.Bijective (fun f : e.functor.obj X ⟶ e.functor.obj Y => 𝒞.ι.map f) :=
      (ObjectProperty.fullyFaithfulι 𝒞).map_bijective (e.functor.obj X) (e.functor.obj Y)
    exact h2.comp h1
  constructor
  · intro hJ
    refine ⟨(e.functor.obj J).property, fun S hS h₁ h₂ h₃ f => ?_⟩
    let X₁ := e.inverse.obj ⟨S.X₁, h₁⟩
    let X₂ := e.inverse.obj ⟨S.X₂, h₂⟩
    let X₃ := e.inverse.obj ⟨S.X₃, h₃⟩
    let e₁ : F.obj X₁ ≅ S.X₁ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₁, h₁⟩)
    let e₂ : F.obj X₂ ≅ S.X₂ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₂, h₂⟩)
    let e₃ : F.obj X₃ ≅ S.X₃ := 𝒞.ι.mapIso (e.counitIso.app ⟨S.X₃, h₃⟩)
    let sf : (⟨S.X₁, h₁⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₂, h₂⟩ := ObjectProperty.homMk S.f
    let sg : (⟨S.X₂, h₂⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₃, h₃⟩ := ObjectProperty.homMk S.g
    let T : ShortComplex C :=
      ShortComplex.mk (e.inverse.map sf) (e.inverse.map sg) (by
        rw [← e.inverse.map_comp]
        have h0 : sf ≫ sg = 0 := by apply ObjectProperty.hom_ext; exact S.zero
        rw [h0, e.inverse.map_zero])
    let eTS : T.map F ≅ S :=
      ShortComplex.isoMk e₁ e₂ e₃
        (congrArg 𝒞.ι.map (e.counit.naturality sf)).symm
        (congrArg 𝒞.ι.map (e.counit.naturality sg)).symm
    have hT : E.Conflation T := (hF_exact T).mpr (ShortComplex.shortExact_of_iso eTS.symm hS)
    obtain ⟨f', hf'⟩ := hF_ff.2 (e₁.hom ≫ f)
    dsimp only at hf'
    obtain ⟨g', hg'⟩ := hJ ⟨T.X₃, T.g, T.zero, hT⟩ f'
    refine ⟨e₂.inv ≫ F.map g', ?_⟩
    have hcomm : S.f ≫ e₂.inv = e₁.inv ≫ F.map T.f := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hc : e₁.hom ≫ S.f = F.map T.f ≫ e₂.hom := eTS.hom.comm₁₂
      rw [← hc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hcomm, Category.assoc, ← F.map_comp, hg', hf', Iso.inv_hom_id_assoc]
  · intro ⟨_, hJ⟩ A B i ⟨Q, p, hp, hS⟩ f
    have hFS : (ShortComplex.mk (F.map i) (F.map p) (by rw [← F.map_comp, hp, F.map_zero])).ShortExact :=
      (hF_exact (ShortComplex.mk i p hp)).mp hS
    obtain ⟨g, hg⟩ := hJ _ hFS (e.functor.obj A).property (e.functor.obj B).property
      (e.functor.obj Q).property (F.map f)
    obtain ⟨g', hg'⟩ := hF_ff.2 g
    dsimp only at hg'
    refine ⟨g', hF_ff.1 ?_⟩
    dsimp only
    rw [F.map_comp, hg', hg]

/-- Transport of `IsoClass C ≃ PropIsoClass 𝒞` along an equivalence `e : C ≌ 𝒞.FullSubcategory`. -/
noncomputable def isoClassEquivOfEquiv
    {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) :
    IsoClass C ≃ PropIsoClass 𝒞 :=
  let toFun : IsoClass C → PropIsoClass 𝒞 := fun c =>
    propIsoClassOf (e.functor.obj (exists_isoClassOf c).choose).obj
      (e.functor.obj (exists_isoClassOf c).choose).property
  let invFun : PropIsoClass 𝒞 → IsoClass C := fun c =>
    isoClassOf (e.inverse.obj ⟨c.2.choose, c.2.choose_spec.2⟩)
  have hto : ∀ X : C, toFun (isoClassOf X) =
      propIsoClassOf (e.functor.obj X).obj (e.functor.obj X).property := fun X => by
    apply Subtype.ext
    change isoClassOf (e.functor.obj (exists_isoClassOf (isoClassOf X)).choose).obj =
      isoClassOf (e.functor.obj X).obj
    rw [isoClassOf_eq_iff]
    obtain ⟨iso⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
    exact ⟨𝒞.ι.mapIso (e.functor.mapIso iso)⟩
  have hinv : ∀ (M : RightMod Λ) (hM : 𝒞 M),
      invFun (propIsoClassOf M hM) = isoClassOf (e.inverse.obj ⟨M, hM⟩) := fun M hM => by
    change isoClassOf (e.inverse.obj ⟨(propIsoClassOf M hM).2.choose, _⟩) =
      isoClassOf (e.inverse.obj ⟨M, hM⟩)
    rw [isoClassOf_eq_iff]
    obtain ⟨iso⟩ := isoClassOf_eq_iff.mp (propIsoClassOf M hM).2.choose_spec.1.symm
    exact ⟨e.inverse.mapIso (𝒞.isoMk iso)⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun c => by
      obtain ⟨X, rfl⟩ := exists_isoClassOf c
      rw [hto, hinv, isoClassOf_eq_iff]
      exact ⟨(e.unitIso.app X).symm⟩
    right_inv := fun c => by
      obtain ⟨M, hM_eq, hM⟩ := c.2
      have hc : c = propIsoClassOf M hM := Subtype.ext hM_eq
      rw [hc, hinv, hto]
      apply Subtype.ext
      change isoClassOf (e.functor.obj (e.inverse.obj ⟨M, hM⟩)).obj = isoClassOf M
      rw [isoClassOf_eq_iff]
      exact ⟨𝒞.ι.mapIso (e.counitIso.app ⟨M, hM⟩)⟩ }

theorem isoClassEquivOfEquiv_of
    {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) (X : C) :
    isoClassEquivOfEquiv e (isoClassOf X) =
      propIsoClassOf (e.functor.obj X).obj (e.functor.obj X).property := by
  apply Subtype.ext
  change isoClassOf (e.functor.obj (exists_isoClassOf (isoClassOf X)).choose).obj =
    isoClassOf (e.functor.obj X).obj
  rw [isoClassOf_eq_iff]
  obtain ⟨iso⟩ := isoClassOf_eq_iff.mp (exists_isoClassOf (isoClassOf X)).choose_spec.symm
  exact ⟨𝒞.ι.mapIso (e.functor.mapIso iso)⟩

theorem isoClassEquivOfEquiv_symm_of
    {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) (M : RightMod Λ) (hM : 𝒞 M) :
    (isoClassEquivOfEquiv e).symm (propIsoClassOf M hM) =
      isoClassOf (e.inverse.obj ⟨M, hM⟩) := by
  change isoClassOf (e.inverse.obj ⟨(propIsoClassOf M hM).2.choose, _⟩) =
    isoClassOf (e.inverse.obj ⟨M, hM⟩)
  rw [isoClassOf_eq_iff]
  obtain ⟨iso⟩ := isoClassOf_eq_iff.mp (propIsoClassOf M hM).2.choose_spec.1.symm
  exact ⟨e.inverse.mapIso (𝒞.isoMk iso)⟩

/-- Transport of `ExactK0 E ≃+ SubcatExactK0 𝒞` along an exact equivalence `e : C ≌ 𝒞.FullSubcategory`. -/
noncomputable def exactK0EquivOfExactEquiv
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C]
    {E : Statement.ExactStructure C}
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms]
    (e : C ≌ 𝒞.FullSubcategory) [e.functor.Additive]
    (hExact : ∀ S : ShortComplex C, E.Conflation S ↔ ((S.map e.functor).map 𝒞.ι).ShortExact) :
    ExactK0 E ≃+ SubcatExactK0 𝒞 := by
  let fFree : FreeAddCommGroup (IsoClass C) →+ FreeAddCommGroup (PropIsoClass 𝒞) :=
    FreeAddCommGroup.map (isoClassEquivOfEquiv e)
  let gFree : FreeAddCommGroup (PropIsoClass 𝒞) →+ FreeAddCommGroup (IsoClass C) :=
    FreeAddCommGroup.map (isoClassEquivOfEquiv e).symm
  have hf_le : conflationRelations E ≤ (subcatConflationRelations 𝒞).comap fFree := by
    rw [conflationRelations, AddSubgroup.closure_le]
    rintro _ ⟨S, hS, rfl⟩
    change fFree _ ∈ subcatConflationRelations 𝒞
    have hmap : ∀ c : IsoClass C, fFree (FreeAddCommGroup.of c) =
        FreeAddCommGroup.of (isoClassEquivOfEquiv e c) := fun _ => rfl
    rw [map_sub, map_sub, hmap, hmap, hmap, isoClassEquivOfEquiv_of, isoClassEquivOfEquiv_of,
      isoClassEquivOfEquiv_of]
    exact AddSubgroup.subset_closure
      ⟨(S.map e.functor).map 𝒞.ι, (e.functor.obj S.X₁).property, (e.functor.obj S.X₂).property,
        (e.functor.obj S.X₃).property, (hExact S).mp hS, rfl⟩
  have hg_le : subcatConflationRelations 𝒞 ≤ (conflationRelations E).comap gFree := by
    rw [subcatConflationRelations, AddSubgroup.closure_le]
    rintro _ ⟨S, h₁, h₂, h₃, hS, rfl⟩
    change gFree _ ∈ conflationRelations E
    have hmap : ∀ c : PropIsoClass 𝒞, gFree (FreeAddCommGroup.of c) =
        FreeAddCommGroup.of ((isoClassEquivOfEquiv e).symm c) := fun _ => rfl
    rw [map_sub, map_sub, hmap, hmap, hmap, isoClassEquivOfEquiv_symm_of,
      isoClassEquivOfEquiv_symm_of, isoClassEquivOfEquiv_symm_of]
    let sf : (⟨S.X₁, h₁⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₂, h₂⟩ := ObjectProperty.homMk S.f
    let sg : (⟨S.X₂, h₂⟩ : 𝒞.FullSubcategory) ⟶ ⟨S.X₃, h₃⟩ := ObjectProperty.homMk S.g
    let T : ShortComplex C :=
      ShortComplex.mk (e.inverse.map sf) (e.inverse.map sg) (by
        rw [← e.inverse.map_comp]
        have h0 : sf ≫ sg = 0 := by apply ObjectProperty.hom_ext; exact S.zero
        rw [h0, e.inverse.map_zero])
    let eTS : (T.map e.functor).map 𝒞.ι ≅ S :=
      ShortComplex.isoMk (𝒞.ι.mapIso (e.counitIso.app ⟨S.X₁, h₁⟩))
        (𝒞.ι.mapIso (e.counitIso.app ⟨S.X₂, h₂⟩))
        (𝒞.ι.mapIso (e.counitIso.app ⟨S.X₃, h₃⟩))
        (congrArg 𝒞.ι.map (e.counit.naturality sf)).symm
        (congrArg 𝒞.ι.map (e.counit.naturality sg)).symm
    have hT : E.Conflation T := (hExact T).mpr (ShortComplex.shortExact_of_iso eTS.symm hS)
    exact AddSubgroup.subset_closure ⟨T, hT, rfl⟩
  let toFun : ExactK0 E →+ SubcatExactK0 𝒞 :=
    QuotientAddGroup.map (conflationRelations E) (subcatConflationRelations 𝒞) fFree hf_le
  let invFun : SubcatExactK0 𝒞 →+ ExactK0 E :=
    QuotientAddGroup.map (subcatConflationRelations 𝒞) (conflationRelations E) gFree hg_le
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => QuotientAddGroup.induction_on x fun a => by
        change QuotientAddGroup.mk (gFree (fFree a)) = QuotientAddGroup.mk a
        congr 1
        induction a using FreeAddCommGroup.induction_on with
        | zero => simp
        | of c => simp [fFree, gFree]
        | neg c => simp [fFree, gFree]
        | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun y => QuotientAddGroup.induction_on y fun b => by
        change QuotientAddGroup.mk (fFree (gFree b)) = QuotientAddGroup.mk b
        congr 1
        induction b using FreeAddCommGroup.induction_on with
        | zero => simp
        | of c => simp [fFree, gFree]
        | neg c => simp [fFree, gFree]
        | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      map_add' := toFun.map_add }

/-- An additive equivalence `e : C ≌ 𝒞.FullSubcategory` preserves and reflects indecomposability
when `𝒞` is closed under retracts. -/
theorem isIndecomposable_iff_of_equiv
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms] [𝒞.ContainsZero]
    [𝒞.IsStableUnderRetracts] [𝒞.IsClosedUnderBinaryProducts]
    (e : C ≌ 𝒞.FullSubcategory) [e.functor.Additive] (X : C) :
    Statement.IsIndecomposable X ↔ Statement.IsIndecomposable (e.functor.obj X).obj := by
  let F := e.functor ⋙ 𝒞.ι
  have : F.Additive := inferInstance
  have hMapBip : ∀ X₁ X₂ : C, F.obj (X₁ ⊞ X₂) ≅ F.obj X₁ ⊞ F.obj X₂ := fun X₁ X₂ =>
    { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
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
              biprod.inr_snd, F.map_id, Category.comp_id, biprod.inr_snd] }
  constructor
  · rintro ⟨hnz, hdec⟩
    refine ⟨fun h0 => hnz ?_, fun A B ⟨iso⟩ => ?_⟩
    · have h0' : IsZero (e.functor.obj X) := by
        rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext
        change 𝟙 (e.functor.obj X).obj = 0; exact h0.eq_of_src _ _
      have h0'' : IsZero (e.inverse.obj (e.functor.obj X)) := e.inverse.map_isZero h0'
      exact h0''.of_iso (e.unitIso.app X)
    · have hRetA : Retract A (F.obj X) :=
        { i := biprod.inl ≫ iso.inv, r := iso.hom ≫ biprod.fst,
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst] }
      have hRetB : Retract B (F.obj X) :=
        { i := biprod.inr ≫ iso.inv, r := iso.hom ≫ biprod.snd,
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd] }
      have hA : 𝒞 A := 𝒞.prop_of_retract hRetA (e.functor.obj X).property
      have hB : 𝒞 B := 𝒞.prop_of_retract hRetB (e.functor.obj X).property
      let X₁ := e.inverse.obj ⟨A, hA⟩
      let X₂ := e.inverse.obj ⟨B, hB⟩
      have hFX : F.obj (X₁ ⊞ X₂) ≅ F.obj X :=
        hMapBip X₁ X₂ ≪≫
          biprod.mapIso (𝒞.ι.mapIso (e.counitIso.app ⟨A, hA⟩))
            (𝒞.ι.mapIso (e.counitIso.app ⟨B, hB⟩)) ≪≫ iso.symm
      have hXiso : X ≅ X₁ ⊞ X₂ :=
        e.unitIso.app X ≪≫ e.inverse.mapIso (𝒞.isoMk hFX.symm) ≪≫ (e.unitIso.app (X₁ ⊞ X₂)).symm
      rcases hdec X₁ X₂ ⟨hXiso⟩ with h1 | h2
      · left
        have hF1 : IsZero (F.obj X₁) := F.map_isZero h1
        exact hF1.of_iso (𝒞.ι.mapIso (e.counitIso.app ⟨A, hA⟩)).symm
      · right
        have hF2 : IsZero (F.obj X₂) := F.map_isZero h2
        exact hF2.of_iso (𝒞.ι.mapIso (e.counitIso.app ⟨B, hB⟩)).symm
  · rintro ⟨hnz, hdec⟩
    refine ⟨fun h0 => hnz (F.map_isZero h0), fun A B ⟨iso⟩ => ?_⟩
    rcases hdec (F.obj A) (F.obj B) ⟨F.mapIso iso ≪≫ hMapBip A B⟩ with hA | hB
    · left
      have hA' : IsZero (e.functor.obj A) := by
        rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext
        change 𝟙 (F.obj A) = 0; exact hA.eq_of_src _ _
      exact (e.inverse.map_isZero hA').of_iso (e.unitIso.app A)
    · right
      have hB' : IsZero (e.functor.obj B) := by
        rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext
        change 𝟙 (F.obj B) = 0; exact hB.eq_of_src _ _
      exact (e.inverse.map_isZero hB').of_iso (e.unitIso.app B)

/-- Transport of `IndClasses P ≃ SubcatIndClasses Q` along an additive equivalence
`e : C ≌ 𝒞.FullSubcategory` matching `P` with `Q ⊆ 𝒞`. -/
noncomputable def indClassesEquivOfEquiv
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C]
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms] [𝒞.ContainsZero]
    [𝒞.IsStableUnderRetracts] [𝒞.IsClosedUnderBinaryProducts]
    (e : C ≌ 𝒞.FullSubcategory) [e.functor.Additive]
    {P : ObjectProperty C} {Q : ObjectProperty (RightMod Λ)}
    (hQ_le : ∀ M, Q M → 𝒞 M)
    (hQ_iso : Q.IsClosedUnderIsomorphisms)
    (hMatch : ∀ X : C, P X ↔ Q (e.functor.obj X).obj) :
    IndClasses P ≃ SubcatIndClasses Q where
  toFun c :=
    ⟨(isoClassEquivOfEquiv e c.1).1, by
      obtain ⟨X, hX, hPX, hInd⟩ := c.2
      refine ⟨(e.functor.obj X).obj, ?_, (hMatch X).mp hPX,
        (isIndecomposable_iff_of_equiv e X).mp hInd⟩
      rw [hX, isoClassEquivOfEquiv_of]; rfl⟩
  invFun c :=
    ⟨(isoClassEquivOfEquiv e).symm ⟨c.1, by
        obtain ⟨M, hM, hQM, _⟩ := c.2
        exact ⟨M, hM, hQ_le M hQM⟩⟩, by
      obtain ⟨M, hM, hQM, hInd⟩ := c.2
      have hM𝒞 : 𝒞 M := hQ_le M hQM
      have hsub : (⟨c.1, ⟨M, hM, hM𝒞⟩⟩ : PropIsoClass 𝒞) = propIsoClassOf M hM𝒞 :=
        Subtype.ext hM
      rw [hsub, isoClassEquivOfEquiv_symm_of]
      let X := e.inverse.obj ⟨M, hM𝒞⟩
      have hFX_iso : (e.functor.obj X).obj ≅ M := 𝒞.ι.mapIso (e.counitIso.app ⟨M, hM𝒞⟩)
      refine ⟨X, rfl, (hMatch X).mpr (hQ_iso.of_iso hFX_iso.symm hQM),
        (isIndecomposable_iff_of_equiv e X).mpr ?_⟩
      refine ⟨fun h0 => hInd.1 (h0.of_iso hFX_iso.symm), fun A B ⟨iso⟩ =>
        hInd.2 A B ⟨hFX_iso.symm ≪≫ iso⟩⟩⟩
  left_inv c := by
    apply Subtype.ext
    obtain ⟨X, hX, hPX, _⟩ := c.2
    have h1 : (isoClassEquivOfEquiv e c.1).1 = isoClassOf (e.functor.obj X).obj := by
      rw [hX, isoClassEquivOfEquiv_of]; rfl
    have h2 : (⟨(isoClassEquivOfEquiv e c.1).1, _⟩ : PropIsoClass 𝒞) =
        isoClassEquivOfEquiv e c.1 := Subtype.ext rfl
    dsimp only []
    rw [h2, (isoClassEquivOfEquiv e).symm_apply_apply]
  right_inv c := by
    apply Subtype.ext
    dsimp only []
    have h1 := (isoClassEquivOfEquiv e).apply_symm_apply
      ⟨c.1, by obtain ⟨M, hM, hQM, _⟩ := c.2; exact ⟨M, hM, hQ_le M hQM⟩⟩
    exact congrArg Subtype.val h1

/-- `IsSubcatProjective 𝒞` and `IsSubcatInjective 𝒞` are closed under isomorphisms when `𝒞` is. -/
theorem isSubcatProjective_closedUnderIso {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms] :
    (IsSubcatProjective 𝒞).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e ⟨hX, hLift⟩ => ⟨𝒞.prop_of_iso e hX, fun S hS h₁ h₂ h₃ f => by
    obtain ⟨g, hg⟩ := hLift S hS h₁ h₂ h₃ (e.hom ≫ f)
    exact ⟨e.inv ≫ g, by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩⟩⟩

theorem isSubcatInjective_closedUnderIso {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms] :
    (IsSubcatInjective 𝒞).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e ⟨hX, hExt⟩ => ⟨𝒞.prop_of_iso e hX, fun S hS h₁ h₂ h₃ f => by
    obtain ⟨g, hg⟩ := hExt S hS h₁ h₂ h₃ (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩⟩

/-- For any resolving subcategory `𝒳 ⊆ RightMod Λ`, `IsSubcatProjective 𝒳 = isRightProj Λ`. -/
theorem isSubcatProjective_eq_isRightProj_of_isResolving
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳) :
    IsSubcatProjective 𝒳 = isRightProj Λ := by
  ext Q
  constructor
  · rintro ⟨hQ, hLift⟩
    obtain ⟨P, p, hP, hp⟩ := exists_projective_epi_rightMod Q
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
        inferInstance hp
    have hP𝒳 : 𝒳 P := hRes.2.1 P hP
    have hK𝒳 : 𝒳 (kernel p) := hRes.2.2 S hS hP𝒳 hQ
    obtain ⟨s, hs⟩ := hLift S hS hK𝒳 hP𝒳 hQ (𝟙 Q)
    have : Projective P := hP
    exact Projective.mk fun {E X} f e _ =>
      ⟨s ≫ Projective.factorThru (p ≫ f) e, by
        rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hs, Category.id_comp]⟩
  · intro hQ
    have : Projective Q := hQ
    refine ⟨hRes.2.1 Q hQ, fun S hS _ _ _ f => ?_⟩
    have : Epi S.g := hS.epi_g
    exact ⟨Projective.factorThru f S.g, Projective.factorThru_comp f S.g⟩
where
  exists_projective_epi_rightMod (M : RightMod Λ) :
      ∃ (P : RightMod Λ) (p : P ⟶ M), Projective P ∧ Epi p := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Λᵐᵒᵖ) (M := M.obj)
    let n := s.card
    let eIdx : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let P : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ (Fin n → Λᵐᵒᵖ)
    let surj : (Fin n → Λᵐᵒᵖ) →ₗ[Λᵐᵒᵖ] M.obj :=
      { toFun := fun v => ∑ i : Fin n, v i • (eIdx i).1
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    have hsurj : Function.Surjective surj := by
      intro x
      have hx : x ∈ Submodule.span Λᵐᵒᵖ (s : Set M.obj) := by rw [hs]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨c, rfl⟩ := hx
      refine ⟨fun i => c (eIdx i), ?_⟩
      change ∑ i : Fin n, c (eIdx i) • (eIdx i).1 = c.sum (fun x a => a • x.1)
      rw [Finsupp.sum_fintype c (fun x a => a • x.1) (fun _ => zero_smul _ _)]
      exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    refine ⟨P, FGModuleCat.ofHom surj, FGModuleCat.projective_of_moduleProjective (R := Λᵐᵒᵖ) P, ?_⟩
    exact ConcreteCategory.epi_of_surjective (FGModuleCat.ofHom surj) hsurj

private theorem isFinitelyPresentedContra_pullback_equiv
    {A : Type*} [Category.{u} A] [Preadditive A] [Linear k A]
    {B : Type*} [Category.{u} B] [Preadditive B] [Linear k B]
    (eqv : A ≌ B) [eqv.functor.Additive] [eqv.functor.Linear k]
    [eqv.inverse.Additive] [eqv.inverse.Linear k]
    (F : Bᵒᵖ ⥤ ModuleCat.{u} k) (hF : IsFinitelyPresentedContra k F) :
    IsFinitelyPresentedContra k (eqv.functor.op ⋙ F) := by
  obtain ⟨X, Y, f, p, hfp, hColim⟩ := hF
  have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
  let X' := eqv.inverse.obj X
  let Y' := eqv.inverse.obj Y
  let f' : X' ⟶ Y' := eqv.inverse.map f
  let p' : (linearYoneda k A).obj Y' ⟶ eqv.functor.op ⋙ F :=
    { app := fun Z => ModuleCat.ofHom
        { toFun := fun u => (p.app (op (eqv.functor.obj Z.unop))).hom
            (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom)
          map_add' := fun u₁ u₂ => by
            rw [eqv.functor.map_add, Preadditive.add_comp, map_add]
          map_smul' := fun c u => by
            rw [RingHom.id_apply, eqv.functor.map_smul, Linear.smul_comp, LinearMap.map_smul] }
      naturality := fun {Z₁ Z₂} g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
        change (p.app (op (eqv.functor.obj Z₂.unop))).hom
            (eqv.functor.map (g.unop ≫ u) ≫ (eqv.counitIso.app Y).hom) =
          (F.map (eqv.functor.map g.unop).op).hom
            ((p.app (op (eqv.functor.obj Z₁.unop))).hom
              (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom))
        have hnat := congrArg (fun τ : ((linearYoneda k B).obj Y).obj (op (eqv.functor.obj Z₁.unop)) ⟶
            F.obj (op (eqv.functor.obj Z₂.unop)) =>
          τ.hom (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom))
          (p.naturality (eqv.functor.map g.unop).op)
        change (p.app _).hom (eqv.functor.map g.unop ≫ eqv.functor.map u ≫ (eqv.counitIso.app Y).hom) =
          (F.map (eqv.functor.map g.unop).op).hom
            ((p.app _).hom (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom)) at hnat
        rw [← hnat, eqv.functor.map_comp, Category.assoc] }
  have hfp' : (linearYoneda k A).map f' ≫ p' = 0 := by
    ext Z u
    change (p.app (op (eqv.functor.obj Z.unop))).hom
      (eqv.functor.map (u ≫ eqv.inverse.map f) ≫ (eqv.counitIso.app Y).hom) = 0
    have hc : eqv.functor.map (eqv.inverse.map f) ≫ (eqv.counitIso.app Y).hom =
        (eqv.counitIso.app X).hom ≫ f := eqv.counit.naturality f
    rw [eqv.functor.map_comp, Category.assoc, hc, ← Category.assoc]
    exact congrArg (fun τ : (linearYoneda k B).obj X ⟶ F =>
      (τ.app (op (eqv.functor.obj Z.unop))).hom
        (eqv.functor.map u ≫ (eqv.counitIso.app X).hom)) hfp
  refine ⟨X', Y', f', p', hfp', ?_⟩
  rw [isColimit_cokernelCofork_iff_pointwise]
  intro Z
  refine ⟨fun y => ?_, fun u hu => ?_⟩
  · obtain ⟨b, hb⟩ := (hpt (op (eqv.functor.obj Z.unop))).1 y
    obtain ⟨u, hu⟩ := eqv.fullyFaithfulFunctor.map_surjective (b ≫ (eqv.counitIso.app Y).inv)
    refine ⟨u, ?_⟩
    change (p.app _).hom (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom) = y
    rw [hu, Category.assoc, Iso.inv_hom_id, Category.comp_id, hb]
  · obtain ⟨a, ha⟩ := (hpt (op (eqv.functor.obj Z.unop))).2
      (eqv.functor.map u ≫ (eqv.counitIso.app Y).hom) hu
    obtain ⟨w, hw⟩ := eqv.fullyFaithfulFunctor.map_surjective (a ≫ (eqv.counitIso.app X).inv)
    refine ⟨w, eqv.fullyFaithfulFunctor.map_injective ?_⟩
    apply (cancel_mono (eqv.counitIso.app Y).hom).mp
    change eqv.functor.map (w ≫ eqv.inverse.map f) ≫ (eqv.counitIso.app Y).hom =
      eqv.functor.map u ≫ (eqv.counitIso.app Y).hom
    have hc : eqv.functor.map (eqv.inverse.map f) ≫ (eqv.counitIso.app Y).hom =
        (eqv.counitIso.app X).hom ≫ f := eqv.counit.naturality f
    rw [eqv.functor.map_comp, Category.assoc, hc, hw, Category.assoc, Iso.inv_hom_id_assoc]
    exact ha

private theorem isFinitelyPresentedCo_pullback_equiv
    {A : Type*} [Category.{u} A] [Preadditive A] [Linear k A]
    {B : Type*} [Category.{u} B] [Preadditive B] [Linear k B]
    (eqv : A ≌ B) [eqv.functor.Additive] [eqv.functor.Linear k]
    [eqv.inverse.Additive] [eqv.inverse.Linear k]
    (G : B ⥤ ModuleCat.{u} k) (hG : IsFinitelyPresentedCo k G) :
    IsFinitelyPresentedCo k (eqv.functor ⋙ G) := by
  obtain ⟨X, Y, f, p, hfp, hColim⟩ := hG
  have hpt := (isColimit_cokernelCofork_iff_pointwise _ _ hfp).mp hColim
  let X' := eqv.inverse.obj X
  let Y' := eqv.inverse.obj Y
  let f' : Y' ⟶ X' := eqv.inverse.map f
  let p' : (linearCoyoneda k A).obj (op Y') ⟶ eqv.functor ⋙ G :=
    { app := fun Z => ModuleCat.ofHom
        { toFun := fun u => (p.app (eqv.functor.obj Z)).hom
            ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u)
          map_add' := fun u₁ u₂ => by
            rw [eqv.functor.map_add, Preadditive.comp_add, map_add]
          map_smul' := fun c u => by
            rw [RingHom.id_apply, eqv.functor.map_smul, Linear.comp_smul, LinearMap.map_smul] }
      naturality := fun {Z₁ Z₂} g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
        change (p.app (eqv.functor.obj Z₂)).hom
            ((eqv.counitIso.app Y).inv ≫ eqv.functor.map (u ≫ g)) =
          (G.map (eqv.functor.map g)).hom
            ((p.app (eqv.functor.obj Z₁)).hom
              ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u))
        have hnat := congrArg (fun τ : ((linearCoyoneda k B).obj (op Y)).obj (eqv.functor.obj Z₁) ⟶
            G.obj (eqv.functor.obj Z₂) =>
          τ.hom ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u))
          (p.naturality (eqv.functor.map g))
        change (p.app _).hom (((eqv.counitIso.app Y).inv ≫ eqv.functor.map u) ≫ eqv.functor.map g) =
          (G.map (eqv.functor.map g)).hom
            ((p.app _).hom ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u)) at hnat
        rw [← hnat, eqv.functor.map_comp, Category.assoc] }
  have hnatf : (eqv.counitIso.app Y).inv ≫ eqv.functor.map (eqv.inverse.map f) =
      f ≫ (eqv.counitIso.app X).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact eqv.counit.naturality f
  have hfp' : (linearCoyoneda k A).map f'.op ≫ p' = 0 := by
    ext Z u
    change (p.app (eqv.functor.obj Z)).hom
      ((eqv.counitIso.app Y).inv ≫ eqv.functor.map (eqv.inverse.map f ≫ u)) = 0
    rw [eqv.functor.map_comp, ← Category.assoc, hnatf, Category.assoc]
    exact congrArg (fun τ : (linearCoyoneda k B).obj (op X) ⟶ G =>
      (τ.app (eqv.functor.obj Z)).hom ((eqv.counitIso.app X).inv ≫ eqv.functor.map u)) hfp
  refine ⟨X', Y', f', p', hfp', ?_⟩
  rw [isColimit_cokernelCofork_iff_pointwise]
  intro Z
  refine ⟨fun y => ?_, fun u hu => ?_⟩
  · obtain ⟨b, hb⟩ := (hpt (eqv.functor.obj Z)).1 y
    obtain ⟨u, hu⟩ := eqv.fullyFaithfulFunctor.map_surjective ((eqv.counitIso.app Y).hom ≫ b)
    refine ⟨u, ?_⟩
    change (p.app _).hom ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u) = y
    rw [hu, Iso.inv_hom_id_assoc, hb]
  · obtain ⟨a, ha⟩ := (hpt (eqv.functor.obj Z)).2
      ((eqv.counitIso.app Y).inv ≫ eqv.functor.map u) hu
    obtain ⟨w, hw⟩ := eqv.fullyFaithfulFunctor.map_surjective ((eqv.counitIso.app X).hom ≫ a)
    refine ⟨w, eqv.fullyFaithfulFunctor.map_injective ?_⟩
    apply (cancel_epi (eqv.counitIso.app Y).inv).mp
    change (eqv.counitIso.app Y).inv ≫ eqv.functor.map (eqv.inverse.map f ≫ w) =
      (eqv.counitIso.app Y).inv ≫ eqv.functor.map u
    rw [eqv.functor.map_comp, ← Category.assoc, hnatf, Category.assoc, hw, Iso.inv_hom_id_assoc]
    exact ha

private theorem isDualizingVariety_of_linearEquiv
    {A : Type*} [Category.{u} A] [Preadditive A] [Linear k A]
    {B : Type*} [Category.{u} B] [Preadditive B] [Linear k B]
    (eqv : A ≌ B) [eqv.functor.Additive] [eqv.functor.Linear k]
    [eqv.inverse.Additive] [eqv.inverse.Linear k]
    (hDA : IsDualizingVariety k A) : IsDualizingVariety k B := by
  have : eqv.symm.functor.Additive := inferInstanceAs eqv.inverse.Additive
  have : eqv.symm.functor.Linear k := inferInstanceAs (eqv.inverse.Linear k)
  have : eqv.symm.inverse.Additive := inferInstanceAs eqv.functor.Additive
  have : eqv.symm.inverse.Linear k := inferInstanceAs (eqv.functor.Linear k)
  constructor
  · intro F hF
    have h1 : IsFinitelyPresentedCo k (pointwiseDualContra k (eqv.functor.op ⋙ F)) :=
      hDA.1 _ (isFinitelyPresentedContra_pullback_equiv eqv F hF)
    have h2 : IsFinitelyPresentedCo k (eqv.inverse ⋙ pointwiseDualContra k (eqv.functor.op ⋙ F)) :=
      isFinitelyPresentedCo_pullback_equiv eqv.symm _ h1
    let eNat : eqv.inverse ⋙ pointwiseDualContra k (eqv.functor.op ⋙ F) ≅
        pointwiseDualContra k F :=
      NatIso.ofComponents (fun Z =>
        let iZ : F.obj (op Z) ≅ F.obj (op (eqv.functor.obj (eqv.inverse.obj Z))) :=
          F.mapIso (eqv.counitIso.app Z).op
        { hom := ModuleCat.ofHom iZ.hom.hom.dualMap
          inv := ModuleCat.ofHom iZ.inv.hom.dualMap
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
            change Module.Dual k _ at φ
            apply LinearMap.ext; intro x
            change φ (iZ.hom.hom (iZ.inv.hom x)) = φ x
            have h := congrArg (fun τ : F.obj (op (eqv.functor.obj (eqv.inverse.obj Z))) ⟶ _ =>
              τ.hom x) iZ.inv_hom_id
            exact congrArg φ h
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
            change Module.Dual k _ at φ
            apply LinearMap.ext; intro x
            change φ (iZ.inv.hom (iZ.hom.hom x)) = φ x
            have h := congrArg (fun τ : F.obj (op Z) ⟶ F.obj (op Z) => τ.hom x) iZ.hom_inv_id
            exact congrArg φ h })
        (fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          change Module.Dual k _ at φ
          apply LinearMap.ext; intro x
          change φ ((F.map (eqv.functor.map (eqv.inverse.map g)).op).hom
            ((F.map (eqv.counitIso.app Z₂).hom.op).hom x)) =
            φ ((F.map (eqv.counitIso.app Z₁).hom.op).hom ((F.map g.op).hom x))
          congr 1
          have hnat : eqv.functor.map (eqv.inverse.map g) ≫ (eqv.counitIso.app Z₂).hom =
              (eqv.counitIso.app Z₁).hom ≫ g := eqv.counit.naturality g
          have h1 : F.map (eqv.counitIso.app Z₂).hom.op ≫ F.map (eqv.functor.map (eqv.inverse.map g)).op =
              F.map g.op ≫ F.map (eqv.counitIso.app Z₁).hom.op := by
            rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hnat]
          exact congrArg (fun τ : F.obj (op Z₂) ⟶ _ => τ.hom x) h1)
    exact isFinitelyPresentedCo_of_iso eNat h2
  · intro G hG
    have h1 : IsFinitelyPresentedContra k (pointwiseDualCo k (eqv.functor ⋙ G)) :=
      hDA.2 _ (isFinitelyPresentedCo_pullback_equiv eqv G hG)
    have h2 : IsFinitelyPresentedContra k (eqv.inverse.op ⋙ pointwiseDualCo k (eqv.functor ⋙ G)) :=
      isFinitelyPresentedContra_pullback_equiv eqv.symm _ h1
    let eNat : eqv.inverse.op ⋙ pointwiseDualCo k (eqv.functor ⋙ G) ≅
        pointwiseDualCo k G :=
      NatIso.ofComponents (fun Z =>
        let iZ : G.obj (eqv.functor.obj (eqv.inverse.obj Z.unop)) ≅ G.obj Z.unop :=
          G.mapIso (eqv.counitIso.app Z.unop)
        { hom := ModuleCat.ofHom iZ.inv.hom.dualMap
          inv := ModuleCat.ofHom iZ.hom.hom.dualMap
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
            change Module.Dual k _ at φ
            apply LinearMap.ext; intro x
            change φ (iZ.inv.hom (iZ.hom.hom x)) = φ x
            have h := congrArg (fun τ : G.obj (eqv.functor.obj (eqv.inverse.obj Z.unop)) ⟶ _ =>
              τ.hom x) iZ.hom_inv_id
            exact congrArg φ h
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
            change Module.Dual k _ at φ
            apply LinearMap.ext; intro x
            change φ (iZ.hom.hom (iZ.inv.hom x)) = φ x
            have h := congrArg (fun τ : G.obj Z.unop ⟶ G.obj Z.unop => τ.hom x) iZ.inv_hom_id
            exact congrArg φ h })
        (fun {Z₁ Z₂} g => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          change Module.Dual k _ at φ
          apply LinearMap.ext; intro x
          change φ ((G.map (eqv.functor.map (eqv.inverse.map g.unop))).hom
            ((G.map (eqv.counitIso.app Z₂.unop).inv).hom x)) =
            φ ((G.map (eqv.counitIso.app Z₁.unop).inv).hom ((G.map g.unop).hom x))
          congr 1
          have hnat : (eqv.counitIso.app Z₂.unop).inv ≫ eqv.functor.map (eqv.inverse.map g.unop) =
              g.unop ≫ (eqv.counitIso.app Z₁.unop).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
            exact eqv.counit.naturality g.unop
          have h1 : G.map (eqv.counitIso.app Z₂.unop).inv ≫ G.map (eqv.functor.map (eqv.inverse.map g.unop)) =
              G.map g.unop ≫ G.map (eqv.counitIso.app Z₁.unop).inv := by
            rw [← G.map_comp, ← G.map_comp, hnat]
          exact congrArg (fun τ : G.obj Z₂.unop ⟶ _ => τ.hom x) h1)
    exact isFinitelyPresentedContra_of_iso eNat h2

/-- `IsDualizingVariety k C` is invariant under `k`-linear equivalences `e : C ≌ D`. -/
theorem isDualizingVariety_iff_of_linearEquiv
    {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
    {D : Type*} [Category.{u} D] [Preadditive D] [Linear k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    [e.inverse.Additive] [e.inverse.Linear k] :
    IsDualizingVariety k C ↔ IsDualizingVariety k D := by
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  have : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  have : e.symm.inverse.Additive := inferInstanceAs e.functor.Additive
  have : e.symm.inverse.Linear k := inferInstanceAs (e.functor.Linear k)
  exact ⟨isDualizingVariety_of_linearEquiv e, isDualizingVariety_of_linearEquiv e.symm⟩

end InheritedAndEquiv

/-! ### 5. Morita embedding `ℙ = Hom_C(P, -) : C ⥤ RightMod (End P)` (Proposition 2.2) -/

section Morita

variable {k : Type u} [Field k]
variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Linear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- Wrapper around `P ⟶ X` carrying the right `End P`-module structure via precomposition
(`op a • f = a.asHom ≫ f`). -/
structure MoritaHom (P X : C) where
  val : P ⟶ X

namespace MoritaHom

variable {P X : C}

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
@[ext]
theorem ext {u v : MoritaHom P X} (h : u.val = v.val) : u = v := by
  cases u; cases v; exact congrArg mk h

instance : AddCommGroup (MoritaHom P X) where
  add u v := ⟨u.val + v.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n u := ext (by
    change ((n : ℤ) + 1) • u.val = (n : ℤ) • u.val + u.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change (Int.negSucc n) • u.val = -(((n : ℤ) + 1) • u.val)
    rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

instance : Module k (MoritaHom P X) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul k _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul k _)

instance : Module (End P)ᵐᵒᵖ (MoritaHom P X) where
  smul a u := ⟨a.unop.asHom ≫ u.val⟩
  one_smul _ := ext (Category.id_comp _)
  mul_smul _ _ _ := ext (Category.assoc _ _ _)
  smul_zero _ := ext Limits.comp_zero
  smul_add _ _ _ := ext (Preadditive.comp_add _ _ _ _ _ _)
  add_smul _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul _ := ext Limits.zero_comp

instance : IsScalarTower k (End P)ᵐᵒᵖ (MoritaHom P X) :=
  ⟨fun c a u => ext (by
    change (c • a.unop.asHom) ≫ u.val = c • (a.unop.asHom ≫ u.val)
    exact Linear.smul_comp _ _ _ c a.unop.asHom u.val)⟩

omit [HasZeroObject C] [HasBinaryBiproducts C] in
theorem finite (k : Type u) [Field k] [Linear k C] [∀ A B : C, Module.Finite k (A ⟶ B)] :
    Module.Finite (End P)ᵐᵒᵖ (MoritaHom P X) := by
  let e : (P ⟶ X) ≃ₗ[k] MoritaHom P X :=
    { toFun := MoritaHom.mk, invFun := MoritaHom.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite k (MoritaHom P X) := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite k (End P)ᵐᵒᵖ (MoritaHom P X)

end MoritaHom

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- `End P` is finite-dimensional over `k`. -/
theorem module_finite_end_cat (P : C) : Module.Finite k (End P) := by
  let e : (P ⟶ P) ≃ₗ[k] End P :=
    { toFun := End.of, invFun := End.asHom,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

/-- The Morita functor `ℙ = Hom_C(P, -) : C ⥤ RightMod (End P)`. -/
noncomputable def moritaFunctor (k : Type u) [Field k] [Linear k C]
    [∀ A B : C, Module.Finite k (A ⟶ B)] (P : C) : C ⥤ RightMod (End P) where
  obj X :=
    letI : Module.Finite (End P)ᵐᵒᵖ (MoritaHom P X) := MoritaHom.finite k
    FGModuleCat.of (End P)ᵐᵒᵖ (MoritaHom P X)
  map {X Y} f :=
    letI : Module.Finite (End P)ᵐᵒᵖ (MoritaHom P X) := MoritaHom.finite k
    letI : Module.Finite (End P)ᵐᵒᵖ (MoritaHom P Y) := MoritaHom.finite k
    FGModuleCat.ofHom
      { toFun := fun u => ⟨u.val ≫ f⟩
        map_add' := fun _ _ => MoritaHom.ext (Preadditive.add_comp _ _ _ _ _ _)
        map_smul' := fun a u => MoritaHom.ext (Category.assoc a.unop.asHom u.val f) }
  map_id _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact MoritaHom.ext (Category.comp_id u.val)
  map_comp _ _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact MoritaHom.ext (Category.assoc u.val _ _).symm

instance moritaFunctor_additive (P : C) : (moritaFunctor k P).Additive where
  map_add := fun {X Y f g} => by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact MoritaHom.ext (Preadditive.comp_add _ _ _ _ _ _)

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- `(moritaFunctor k P).obj X` lies in `MoritaImage P`. -/
theorem moritaFunctor_mem_moritaImage (P X : C) :
    MoritaImage P ((moritaFunctor k P).obj X) := by
  refine ⟨X, ?_⟩
  let _ := moritaHomModule P X
  exact ⟨LinearEquiv.toModuleIso
    { toFun := MoritaHom.val
      invFun := MoritaHom.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Every object in `MoritaImage P` is isomorphic to `(moritaFunctor k P).obj X` for some `X`. -/
theorem moritaImage_iff (P : C) (M : RightMod (End P)) :
    MoritaImage P M ↔ ∃ X : C, Nonempty (M ≅ (moritaFunctor k P).obj X) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    let _ := moritaHomModule P X
    have : Module.Finite (End P)ᵐᵒᵖ (MoritaHom P X) := MoritaHom.finite k
    let e' : ModuleCat.of (End P)ᵐᵒᵖ (P ⟶ X) ≅ ((moritaFunctor k P).obj X).obj :=
      LinearEquiv.toModuleIso
        { toFun := MoritaHom.mk, invFun := MoritaHom.val,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eAll := e ≪≫ e'
    exact ⟨X, ⟨{
      hom := FGModuleCat.ofHom eAll.hom.hom
      inv := FGModuleCat.ofHom eAll.inv.hom
      hom_inv_id := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congrArg (fun h : M.obj ⟶ M.obj => h.hom x) eAll.hom_inv_id
      inv_hom_id := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact congrArg (fun h : ((moritaFunctor k P).obj X).obj ⟶ _ => h.hom x) eAll.inv_hom_id }⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    let _ := moritaHomModule P X
    let e' : ((moritaFunctor k P).obj X).obj ≅ ModuleCat.of (End P)ᵐᵒᵖ (P ⟶ X) :=
      LinearEquiv.toModuleIso
        { toFun := MoritaHom.val, invFun := MoritaHom.mk,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ⟨X, ⟨{
      hom := e.hom.hom, inv := e.inv.hom,
      hom_inv_id := congrArg (fun φ => φ.hom) e.hom_inv_id,
      inv_hom_id := congrArg (fun φ => φ.hom) e.inv_hom_id } ≪≫ e'⟩⟩

/-- `(moritaFunctor k P).obj (finPower P n)` is isomorphic to the free module `(End P)ᵐᵒᵖ^n`. -/
noncomputable def moritaHomFinPowerEquiv (P : C) :
    ∀ n : ℕ, MoritaHom P (finPower P n) ≃ₗ[(End P)ᵐᵒᵖ] (Fin n → (End P)ᵐᵒᵖ)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0⟩
      left_inv := fun u => MoritaHom.ext ((isZero_zero C).eq_of_tgt u.val 0).symm
      right_inv := fun v => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
  | n + 1 =>
    let ih := moritaHomFinPowerEquiv P n
    let eBip : MoritaHom P (finPower P n ⊞ P) ≃ₗ[(End P)ᵐᵒᵖ]
        MoritaHom P (finPower P n) × MoritaHom P P :=
      { toFun := fun u => (⟨u.val ≫ biprod.fst⟩, ⟨u.val ≫ biprod.snd⟩)
        invFun := fun p => ⟨biprod.lift p.1.val p.2.val⟩
        left_inv := fun u => MoritaHom.ext (by apply biprod.hom_ext <;> simp)
        right_inv := fun ⟨_, _⟩ => Prod.ext (MoritaHom.ext (by simp)) (MoritaHom.ext (by simp))
        map_add' := fun _ _ => Prod.ext (MoritaHom.ext (Preadditive.add_comp _ _ _ _ _ _))
          (MoritaHom.ext (Preadditive.add_comp _ _ _ _ _ _))
        map_smul' := fun a u => Prod.ext (MoritaHom.ext (Category.assoc a.unop.asHom u.val _))
          (MoritaHom.ext (Category.assoc a.unop.asHom u.val _)) }
    let eSelf : MoritaHom P P ≃ₗ[(End P)ᵐᵒᵖ] (End P)ᵐᵒᵖ :=
      { toFun := fun u => MulOpposite.op (End.of u.val)
        invFun := fun a => ⟨a.unop.asHom⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a u => by
          change MulOpposite.op (End.of (a.unop.asHom ≫ u.val)) =
            a * MulOpposite.op (End.of u.val)
          rfl }
    let eFin : ((Fin n → (End P)ᵐᵒᵖ) × (End P)ᵐᵒᵖ) ≃ₗ[(End P)ᵐᵒᵖ] (Fin (n + 1) → (End P)ᵐᵒᵖ) :=
      { toFun := fun p i => Fin.lastCases p.2 p.1 i
        invFun := fun v => (fun j => v j.castSucc, v (Fin.last n))
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by simp) (by simp)
        right_inv := fun v => funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        map_add' := fun _ _ => funext fun i =>
          Fin.lastCases (by simp) (fun j => by simp) i
        map_smul' := fun _ _ => funext fun i =>
          Fin.lastCases (by simp) (fun j => by simp) i }
    eBip.trans ((ih.prodCongr eSelf).trans eFin)

/-- For `Q ∈ InAdd P`, `(moritaFunctor k P).obj Q` is projective in `RightMod (End P)`. -/
theorem moritaFunctor_projective_of_inAdd (P : C) {Q : C} (hQ : InAdd P Q) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    Projective ((moritaFunctor k P).obj Q) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  obtain ⟨n, ⟨r⟩⟩ := hQ
  let eFP := moritaHomFinPowerEquiv P n
  let s : MoritaHom P Q →ₗ[(End P)ᵐᵒᵖ] (Fin n → (End P)ᵐᵒᵖ) :=
    eFP.toLinearMap.comp
      ({ toFun := fun u => ⟨u.val ≫ r.i⟩
         map_add' := fun _ _ => MoritaHom.ext (Preadditive.add_comp _ _ _ _ _ _)
         map_smul' := fun a u => MoritaHom.ext (Category.assoc a.unop.asHom u.val r.i) } :
        MoritaHom P Q →ₗ[(End P)ᵐᵒᵖ] MoritaHom P (finPower P n))
  let p : (Fin n → (End P)ᵐᵒᵖ) →ₗ[(End P)ᵐᵒᵖ] MoritaHom P Q :=
    LinearMap.comp
      ({ toFun := fun u => ⟨u.val ≫ r.r⟩
         map_add' := fun _ _ => MoritaHom.ext (Preadditive.add_comp _ _ _ _ _ _)
         map_smul' := fun a u => MoritaHom.ext (Category.assoc a.unop.asHom u.val r.r) } :
        MoritaHom P (finPower P n) →ₗ[(End P)ᵐᵒᵖ] MoritaHom P Q)
      eFP.symm.toLinearMap
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext; intro u
    change (⟨(eFP.symm (eFP ⟨u.val ≫ r.i⟩)).val ≫ r.r⟩ : MoritaHom P Q) = u
    rw [eFP.symm_apply_apply]
    exact MoritaHom.ext (by rw [Category.assoc, r.retract, Category.comp_id])
  have : Module.Projective (End P)ᵐᵒᵖ ((moritaFunctor k P).obj Q).obj :=
    Module.Projective.of_split s p hps
  exact FGModuleCat.projective_of_moduleProjective (R := (End P)ᵐᵒᵖ) ((moritaFunctor k P).obj Q)

/-- `moritaFunctor k P` is exact on conflations of `E` whenever `E.IsProjective P`. -/
theorem moritaFunctor_exact (E : Statement.ExactStructure C) {P : C} (hP : E.IsProjective P)
    (S : ShortComplex C) (hS : E.Conflation S) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    (S.map (moritaFunctor k P)).ShortExact := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  have hpair := (exactStructureToTauCeti E).isKernelCokernelPair S hS
  have : Mono S.f := hpair.mono_f
  rw [shortExact_iff_fg]
  refine ⟨fun u v hEq => MoritaHom.ext ((cancel_mono S.f).mp (congrArg MoritaHom.val hEq)),
    fun w => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu⟩ := hP ⟨S.X₁, S.f, S.zero, hS⟩ w.val
    exact ⟨⟨u⟩, MoritaHom.ext hu⟩
  · have hu0 : u.val ≫ S.g = 0 := congrArg MoritaHom.val hu
    exact ⟨⟨hpair.lift u.val hu0⟩, MoritaHom.ext (hpair.lift_f u.val hu0)⟩

/-- `moritaFunctor k P` is fully faithful on `InAdd P` (into any target `Y : C`). -/
theorem moritaFunctor_map_bijective_inAdd (P : C) {Q : C} (hQ : InAdd P Q) (Y : C) :
    Function.Bijective (fun f : Q ⟶ Y => (moritaFunctor k P).map f) := by
  have hSelf : ∀ Z : C, Function.Bijective (fun f : P ⟶ Z => (moritaFunctor k P).map f) := by
    intro Z
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ⟨(φ.hom.hom (⟨𝟙 P⟩ : MoritaHom P P)).val, ?_⟩⟩
    · have h1 := congrArg (fun g : (moritaFunctor k P).obj P ⟶ (moritaFunctor k P).obj Z =>
        (g.hom.hom (⟨𝟙 P⟩ : MoritaHom P P)).val) hf
      change 𝟙 P ≫ f₁ = 𝟙 P ≫ f₂ at h1
      simpa using h1
    · apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      change MoritaHom P P at u
      apply MoritaHom.ext
      have hsm : u = MulOpposite.op (End.of u.val) • (⟨𝟙 P⟩ : MoritaHom P P) :=
        MoritaHom.ext (Category.comp_id u.val).symm
      have h1 := φ.hom.hom.map_smul (MulOpposite.op (End.of u.val)) (⟨𝟙 P⟩ : MoritaHom P P)
      change φ.hom.hom (MulOpposite.op (End.of u.val) • (⟨𝟙 P⟩ : MoritaHom P P)) =
        MulOpposite.op (End.of u.val) • φ.hom.hom (⟨𝟙 P⟩ : MoritaHom P P) at h1
      rw [← hsm] at h1
      exact (congrArg MoritaHom.val h1).symm
  have hBip : ∀ {A B : C},
      (∀ Z, Function.Bijective (fun f : A ⟶ Z => (moritaFunctor k P).map f)) →
      (∀ Z, Function.Bijective (fun f : B ⟶ Z => (moritaFunctor k P).map f)) →
      ∀ Z, Function.Bijective (fun f : A ⊞ B ⟶ Z => (moritaFunctor k P).map f) := by
    intro A B hA hB Z
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
    · dsimp only at hf
      apply biprod.hom_ext'
      · exact (hA Z).1 (by
          change (moritaFunctor k P).map (biprod.inl ≫ f₁) = (moritaFunctor k P).map (biprod.inl ≫ f₂)
          rw [(moritaFunctor k P).map_comp, (moritaFunctor k P).map_comp, hf])
      · exact (hB Z).1 (by
          change (moritaFunctor k P).map (biprod.inr ≫ f₁) = (moritaFunctor k P).map (biprod.inr ≫ f₂)
          rw [(moritaFunctor k P).map_comp, (moritaFunctor k P).map_comp, hf])
    · obtain ⟨f₁, hf₁⟩ := (hA Z).2 ((moritaFunctor k P).map biprod.inl ≫ φ)
      obtain ⟨f₂, hf₂⟩ := (hB Z).2 ((moritaFunctor k P).map biprod.inr ≫ φ)
      dsimp only at hf₁ hf₂
      refine ⟨biprod.desc f₁ f₂, ?_⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      apply MoritaHom.ext
      let u0 : MoritaHom P (A ⊞ B) := u
      have htot : u0.val = (u0.val ≫ biprod.fst) ≫ biprod.inl + (u0.val ≫ biprod.snd) ≫ biprod.inr := by
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
      let u₁ : ((moritaFunctor k P).obj (A ⊞ B)).obj :=
        (⟨u0.val ≫ biprod.fst ≫ biprod.inl⟩ : MoritaHom P (A ⊞ B))
      let u₂ : ((moritaFunctor k P).obj (A ⊞ B)).obj :=
        (⟨u0.val ≫ biprod.snd ≫ biprod.inr⟩ : MoritaHom P (A ⊞ B))
      have h1 : (φ.hom.hom u₁).val = (u0.val ≫ biprod.fst) ≫ f₁ := by
        have := congrArg (fun g : (moritaFunctor k P).obj A ⟶ (moritaFunctor k P).obj Z =>
          (g.hom.hom (⟨u0.val ≫ biprod.fst⟩ : MoritaHom P A)).val) hf₁
        change (u0.val ≫ biprod.fst) ≫ f₁ =
          (φ.hom.hom (⟨(u0.val ≫ biprod.fst) ≫ biprod.inl⟩ : MoritaHom P (A ⊞ B))).val at this
        have hEq : (⟨(u0.val ≫ biprod.fst) ≫ biprod.inl⟩ : MoritaHom P (A ⊞ B)) = u₁ :=
          MoritaHom.ext (Category.assoc _ _ _)
        rw [hEq] at this; exact this.symm
      have h2 : (φ.hom.hom u₂).val = (u0.val ≫ biprod.snd) ≫ f₂ := by
        have := congrArg (fun g : (moritaFunctor k P).obj B ⟶ (moritaFunctor k P).obj Z =>
          (g.hom.hom (⟨u0.val ≫ biprod.snd⟩ : MoritaHom P B)).val) hf₂
        change (u0.val ≫ biprod.snd) ≫ f₂ =
          (φ.hom.hom (⟨(u0.val ≫ biprod.snd) ≫ biprod.inr⟩ : MoritaHom P (A ⊞ B))).val at this
        have hEq : (⟨(u0.val ≫ biprod.snd) ≫ biprod.inr⟩ : MoritaHom P (A ⊞ B)) = u₂ :=
          MoritaHom.ext (Category.assoc _ _ _)
        rw [hEq] at this; exact this.symm
      have hadd : u = u₁ + u₂ :=
        MoritaHom.ext (by
          change u0.val = (u0.val ≫ biprod.fst ≫ biprod.inl) + (u0.val ≫ biprod.snd ≫ biprod.inr)
          simp only [Category.assoc] at htot; exact htot)
      change u0.val ≫ biprod.desc f₁ f₂ = (φ.hom.hom u).val
      rw [hadd, map_add]
      change u0.val ≫ biprod.desc f₁ f₂ = (φ.hom.hom u₁).val + (φ.hom.hom u₂).val
      rw [htot, Preadditive.add_comp, Category.assoc _ biprod.inl, biprod.inl_desc,
        Category.assoc _ biprod.inr, biprod.inr_desc, h1, h2]
  have hPow : ∀ n Z, Function.Bijective (fun f : finPower P n ⟶ Z => (moritaFunctor k P).map f) := by
    intro n
    induction n with
    | zero =>
      intro Z
      refine ⟨fun f₁ f₂ _ => (isZero_zero C).eq_of_src f₁ f₂, fun φ => ⟨0, ?_⟩⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      have hu : u = (0 : ((moritaFunctor k P).obj (finPower P 0)).obj) :=
        MoritaHom.ext ((isZero_zero C).eq_of_tgt u.val 0)
      rw [hu, map_zero, map_zero]
    | succ n ih => exact hBip ih hSelf
  obtain ⟨n, ⟨r⟩⟩ := hQ
  refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
  · dsimp only at hf
    have hEq : r.r ≫ f₁ = r.r ≫ f₂ := (hPow n Y).1 (by
      change (moritaFunctor k P).map (r.r ≫ f₁) = (moritaFunctor k P).map (r.r ≫ f₂)
      rw [(moritaFunctor k P).map_comp, (moritaFunctor k P).map_comp, hf])
    calc f₁ = (r.i ≫ r.r) ≫ f₁ := by rw [r.retract, Category.id_comp]
      _ = r.i ≫ (r.r ≫ f₁) := Category.assoc _ _ _
      _ = r.i ≫ (r.r ≫ f₂) := by rw [hEq]
      _ = f₂ := by rw [← Category.assoc, r.retract, Category.id_comp]
  · obtain ⟨g, hg⟩ := (hPow n Y).2 ((moritaFunctor k P).map r.r ≫ φ)
    dsimp only at hg
    refine ⟨r.i ≫ g, ?_⟩
    dsimp only
    rw [(moritaFunctor k P).map_comp, hg, ← Category.assoc, ← (moritaFunctor k P).map_comp,
      r.retract, (moritaFunctor k P).map_id, Category.id_comp]

/-- **Proposition 2.2 (1)**: When `P` is a projective generator of `(C, E)`, `moritaFunctor k P`
is fully faithful on all of `C`. -/
theorem moritaFunctor_map_bijective (E : Statement.ExactStructure C) {P : C}
    (hGen : IsProjectiveGenerator E P) (X Y : C) :
    Function.Bijective (fun f : X ⟶ Y => (moritaFunctor k P).map f) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  obtain ⟨Q₀, p₀, hQ₀, ⟨K, i₀, hi₀, hS₀⟩⟩ := hGen.2 X
  obtain ⟨Q₁, p₁, hQ₁, hDefl₁⟩ := hGen.2 K
  obtain ⟨K₁, i₁, hi₁, hS₁⟩ := hDefl₁
  have hpair₀ := (exactStructureToTauCeti E).isKernelCokernelPair _ hS₀
  have : Epi p₀ := hpair₀.epi_g
  have : Epi p₁ := ((exactStructureToTauCeti E).isKernelCokernelPair _ hS₁).epi_g
  let d : Q₁ ⟶ Q₀ := p₁ ≫ i₀
  have hd0 : d ≫ p₀ = 0 := by dsimp only [d]; rw [Category.assoc, hi₀, Limits.comp_zero]
  have hF0 := moritaFunctor_exact (k := k) E hGen.1 _ hS₀
  have hF1 := moritaFunctor_exact (k := k) E hGen.1 _ hS₁
  have : Epi ((moritaFunctor k P).map p₀) := hF0.epi_g
  refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
  · dsimp only at hf
    apply (cancel_epi p₀).mp
    exact (moritaFunctor_map_bijective_inAdd (k := k) P hQ₀ Y).1 (by
      change (moritaFunctor k P).map (p₀ ≫ f₁) = (moritaFunctor k P).map (p₀ ≫ f₂)
      rw [(moritaFunctor k P).map_comp, (moritaFunctor k P).map_comp, hf])
  · obtain ⟨g, hg⟩ := (moritaFunctor_map_bijective_inAdd (k := k) P hQ₀ Y).2
      ((moritaFunctor k P).map p₀ ≫ φ)
    dsimp only at hg
    have hdg : d ≫ g = 0 := (moritaFunctor_map_bijective_inAdd (k := k) P hQ₁ Y).1 (by
      change (moritaFunctor k P).map (d ≫ g) = (moritaFunctor k P).map 0
      rw [(moritaFunctor k P).map_comp, hg, ← Category.assoc, ← (moritaFunctor k P).map_comp,
        hd0, (moritaFunctor k P).map_zero, Limits.zero_comp, (moritaFunctor k P).map_zero])
    have hi₀g : i₀ ≫ g = 0 := (cancel_epi p₁).mp (by rwa [← Category.assoc, Limits.comp_zero])
    let f : X ⟶ Y := hpair₀.desc g hi₀g
    have hf : p₀ ≫ f = g := hpair₀.g_desc g hi₀g
    refine ⟨f, (cancel_epi ((moritaFunctor k P).map p₀)).mp ?_⟩
    dsimp only
    rw [← (moritaFunctor k P).map_comp, hf, hg]

/-- **Proposition 2.2 (2)**: `MoritaImage P` is a resolving subcategory of `RightMod (End P)`,
and `moritaFunctor k P` reflects conflations! -/
theorem moritaImage_isResolving_and_reflects [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    IsResolving (MoritaImage P) ∧
    (∀ S : ShortComplex C, E.Conflation S ↔ (S.map (moritaFunctor k P)).ShortExact) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  let F := moritaFunctor k P
  have hFF : ∀ {X Y : C}, Function.Bijective (fun f : X ⟶ Y => F.map f) := fun {X Y} =>
    moritaFunctor_map_bijective (k := k) E hGen X Y
  -- Helper: reflecting an isomorphism along `F`.
  have hReflIso : ∀ {X Y : C}, Nonempty (F.obj X ≅ F.obj Y) → Nonempty (X ≅ Y) := by
    intro X Y ⟨e⟩
    obtain ⟨f, hf⟩ := hFF.2 e.hom
    obtain ⟨g, hg⟩ := hFF.2 e.inv
    exact ⟨{
      hom := f, inv := g,
      hom_inv_id := hFF.1 (by dsimp only at hf hg ⊢; rw [F.map_comp, hf, hg, e.hom_inv_id, F.map_id]),
      inv_hom_id := hFF.1 (by dsimp only at hf hg ⊢; rw [F.map_comp, hg, hf, e.inv_hom_id, F.map_id]) }⟩
  -- 1. Replete & contains zero
  have hIso : (MoritaImage P).IsClosedUnderIsomorphisms :=
    ⟨fun {M N} e hM => by
      obtain ⟨X, ⟨eX⟩⟩ := (moritaImage_iff (k := k) P M).mp hM
      exact (moritaImage_iff (k := k) P N).mpr ⟨X, ⟨e.symm ≪≫ eX⟩⟩⟩
  have hZero : (MoritaImage P).ContainsZero :=
    ⟨F.obj 0, F.map_isZero (isZero_zero C), moritaFunctor_mem_moritaImage P 0⟩
  -- 2. Closed under retracts (uses `[IsIdempotentComplete C]`).
  have hRet : (MoritaImage P).IsStableUnderRetracts :=
    ⟨fun {M N} r hN => by
      obtain ⟨X, ⟨eX⟩⟩ := (moritaImage_iff (k := k) P N).mp hN
      let idemF : F.obj X ⟶ F.obj X := eX.inv ≫ r.r ≫ r.i ≫ eX.hom
      have hidemF : idemF ≫ idemF = idemF := by
        dsimp only [idemF]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc r.i, r.retract, Category.id_comp]
      obtain ⟨idem, hidem⟩ := hFF.2 idemF
      dsimp only at hidem
      have hidem_sq : idem ≫ idem = idem := hFF.1 (by dsimp only; rw [F.map_comp, hidem, hidemF])
      obtain ⟨Y, iY, rY, hir, hri⟩ := IsIdempotentComplete.idempotents_split X idem hidem_sq
      have eYM : M ≅ F.obj Y :=
        { hom := r.i ≫ eX.hom ≫ F.map rY
          inv := F.map iY ≫ eX.inv ≫ r.r
          hom_inv_id := by
            rw [Category.assoc, Category.assoc, ← Category.assoc (F.map rY), ← F.map_comp,
              hri, hidem]
            dsimp only [idemF]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rw [← Category.assoc r.i, r.retract, Category.id_comp]
          inv_hom_id := by
            have hmid : eX.inv ≫ r.r ≫ r.i ≫ eX.hom ≫ F.map rY = idemF ≫ F.map rY := by
              simp only [idemF, Category.assoc]
            rw [Category.assoc, Category.assoc, hmid, ← hidem,
              ← F.map_comp, ← F.map_comp, ← hri,
              Category.assoc rY iY rY, ← Category.assoc iY rY, hir, Category.id_comp, F.map_id] }
      exact (moritaImage_iff (k := k) P M).mpr ⟨Y, ⟨eYM⟩⟩⟩
  -- 3. Contains all projectives (every projective right `End P`-module is a retract of `F(P^n)`).
  have hProj : ∀ Q : RightMod (End P), Projective Q → MoritaImage P Q := by
    intro Q hQ
    have : Projective Q := hQ
    have hQmod : Module.Projective (End P)ᵐᵒᵖ Q.obj :=
      FGModuleCat.moduleProjective_of_projective Q
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := (End P)ᵐᵒᵖ) (M := Q.obj)
    let n := s.card
    let eIdx : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let surj : (Fin n → (End P)ᵐᵒᵖ) →ₗ[(End P)ᵐᵒᵖ] Q.obj :=
      { toFun := fun v => ∑ i : Fin n, v i • (eIdx i).1
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    have hsurj : Function.Surjective surj := by
      intro x
      have hx : x ∈ Submodule.span (End P)ᵐᵒᵖ (s : Set Q.obj) := by rw [hs]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨c, rfl⟩ := hx
      refine ⟨fun i => c (eIdx i), ?_⟩
      change ∑ i : Fin n, c (eIdx i) • (eIdx i).1 = c.sum (fun x a => a • x.1)
      rw [Finsupp.sum_fintype c (fun x a => a • x.1) (fun _ => zero_smul _ _)]
      exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surj LinearMap.id hsurj
    let eFP := moritaHomFinPowerEquiv P n
    have : Module.Finite (End P)ᵐᵒᵖ (MoritaHom P (finPower P n)) := MoritaHom.finite k
    let rQ : Retract Q (F.obj (finPower P n)) :=
      { i := FGModuleCat.ofHom (eFP.symm.toLinearMap.comp sec)
        r := FGModuleCat.ofHom (surj.comp eFP.toLinearMap)
        retract := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          change surj (eFP (eFP.symm (sec x))) = x
          rw [eFP.apply_symm_apply]; exact LinearMap.congr_fun hsec x }
    exact hRet.of_retract rQ (moritaFunctor_mem_moritaImage P (finPower P n))
  -- 4. Closed under extensions (via pushout in `C` using axiom E2 + Short Five Lemma!).
  have hExt : (MoritaImage P).IsClosedUnderExtensions := by
    refine ⟨fun {S} hS h₁ h₃ => ?_⟩
    obtain ⟨X₁, ⟨e₁⟩⟩ := (moritaImage_iff (k := k) P S.X₁).mp h₁
    obtain ⟨X₃, ⟨e₃⟩⟩ := (moritaImage_iff (k := k) P S.X₃).mp h₃
    obtain ⟨Q, q, hQ, ⟨K, i, hi, hSQ⟩⟩ := hGen.2 X₃
    have : Projective (F.obj Q) := moritaFunctor_projective_of_inAdd (k := k) P hQ
    have : Epi S.g := hS.epi_g
    have : Mono S.f := hS.mono_f
    let liftQ : F.obj Q ⟶ S.X₂ := Projective.factorThru (F.map q ≫ e₃.inv) S.g
    have hliftQ : liftQ ≫ S.g = F.map q ≫ e₃.inv := Projective.factorThru_comp _ _
    have hzero : (F.map i ≫ liftQ) ≫ S.g = 0 := by
      rw [Category.assoc, hliftQ, ← Category.assoc, ← F.map_comp, hi, F.map_zero, Limits.zero_comp]
    let uF : F.obj K ⟶ F.obj X₁ := hS.exact.lift (F.map i ≫ liftQ) hzero ≫ e₁.hom
    have huF : uF ≫ e₁.inv ≫ S.f = F.map i ≫ liftQ := by
      dsimp only [uF]; rw [Category.assoc, Iso.hom_inv_id_assoc, hS.exact.lift_f]
    obtain ⟨u, hu⟩ := hFF.2 uF
    dsimp only at hu
    -- Pushout the conflation `K --i--> Q --q--> X₃` along `u : K ⟶ X₁` in `C`!
    obtain ⟨Y, i', g', hpo, _⟩ := E.pushout_inflation i u ⟨X₃, q, hi, hSQ⟩
    let SQ : ShortComplex C := ShortComplex.mk i q hi
    let π : Y ⟶ X₃ := TauCeti.cobaseChangeπ SQ hpo
    let S' : ShortComplex C := ShortComplex.mk i' π (TauCeti.inr_cobaseChangeπ SQ hpo)
    have hS' : E.Conflation S' := by
      have h1 : E.Conflation (TauCeti.cobaseChange SQ hpo) :=
        (exactStructureToTauCeti E).conflation_cobaseChange hSQ hpo
      rwa [TauCeti.cobaseChange_def] at h1
    have hFS' : (S'.map F).ShortExact := moritaFunctor_exact (k := k) E hGen.1 S' hS'
    have hSeqPush : (ShortComplex.mk (biprod.lift (F.map i) (-F.map u))
        (biprod.desc (F.map g') (F.map i')) (by
          rw [biprod.lift_desc, ← F.map_comp, Preadditive.neg_comp, ← F.map_comp, hpo.w,
            add_neg_cancel])).ShortExact := by
      have hFQ := moritaFunctor_exact (k := k) E hGen.1 SQ hSQ
      have : Mono (F.map i) := hFQ.mono_f
      have : Mono (F.map i') := hFS'.mono_f
      have : Epi (F.map q) := hFQ.epi_g
      have : Epi (F.map π) := hFS'.epi_g
      rw [shortExact_iff_fg]
      refine ⟨?_, ?_, ?_⟩
      · intro a b hEq
        have h1 := congrArg (biprod.fst : F.obj Q ⊞ F.obj X₁ ⟶ F.obj Q).hom.hom hEq
        have h2 : (F.map i).hom.hom a = (F.map i).hom.hom b := by
          have hfst : ∀ x, (biprod.fst : F.obj Q ⊞ F.obj X₁ ⟶ F.obj Q).hom.hom
              ((biprod.lift (F.map i) (-F.map u)).hom.hom x) = (F.map i).hom.hom x := fun x =>
            congrArg (fun τ : F.obj K ⟶ F.obj Q => τ.hom.hom x) (biprod.lift_fst _ _)
          exact (hfst a).symm.trans (h1.trans (hfst b))
        exact FGModuleCat.injective_of_mono (F.map i) h2
      · intro y
        obtain ⟨z, hz⟩ := surjective_of_epi_fg (F.map q) ((F.map π).hom.hom y)
        have hdiff : (F.map π).hom.hom (y - (F.map g').hom.hom z) = 0 := by
          rw [map_sub]
          have hcomp : (F.map π).hom.hom ((F.map g').hom.hom z) = (F.map q).hom.hom z := by
            have hc : F.map g' ≫ F.map π = F.map q := by
              rw [← F.map_comp]; exact congrArg F.map (TauCeti.inl_cobaseChangeπ SQ hpo)
            exact congrArg (fun τ : F.obj Q ⟶ F.obj X₃ => τ.hom.hom z) hc
          rw [hcomp, hz, sub_self]
        obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hFS').2.2 _ hdiff
        change (F.map i').hom.hom x₁ = y - (F.map g').hom.hom z at hx₁
        refine ⟨(biprod.inl : F.obj Q ⟶ F.obj Q ⊞ F.obj X₁).hom.hom z +
          (biprod.inr : F.obj X₁ ⟶ F.obj Q ⊞ F.obj X₁).hom.hom x₁, ?_⟩
        rw [map_add]
        have h1 := congrArg (fun τ : F.obj Q ⟶ F.obj Y => τ.hom.hom z) (biprod.inl_desc (F.map g') (F.map i'))
        have h2 := congrArg (fun τ : F.obj X₁ ⟶ F.obj Y => τ.hom.hom x₁) (biprod.inr_desc (F.map g') (F.map i'))
        change (biprod.inl ≫ biprod.desc (F.map g') (F.map i')).hom.hom z +
          (biprod.inr ≫ biprod.desc (F.map g') (F.map i')).hom.hom x₁ = y
        rw [h1, h2]
        rw [hx₁, add_sub_cancel]
      · intro w hw
        let z := (biprod.fst : F.obj Q ⊞ F.obj X₁ ⟶ F.obj Q).hom.hom w
        let x₁ := (biprod.snd : F.obj Q ⊞ F.obj X₁ ⟶ F.obj X₁).hom.hom w
        have hw_dec : w = (biprod.inl : F.obj Q ⟶ F.obj Q ⊞ F.obj X₁).hom.hom z +
            (biprod.inr : F.obj X₁ ⟶ F.obj Q ⊞ F.obj X₁).hom.hom x₁ :=
          (congrArg (fun τ : F.obj Q ⊞ F.obj X₁ ⟶ _ => τ.hom.hom w)
            (biprod.total (X := F.obj Q) (Y := F.obj X₁))).symm
        have hw_map : (F.map g').hom.hom z + (F.map i').hom.hom x₁ = 0 := by
          have h1 := congrArg (biprod.desc (F.map g') (F.map i')).hom.hom hw_dec
          rw [hw, map_add] at h1
          have ha := congrArg (fun τ : F.obj Q ⟶ F.obj Y => τ.hom.hom z) (biprod.inl_desc (F.map g') (F.map i'))
          have hb := congrArg (fun τ : F.obj X₁ ⟶ F.obj Y => τ.hom.hom x₁) (biprod.inr_desc (F.map g') (F.map i'))
          change 0 = (biprod.inl ≫ biprod.desc (F.map g') (F.map i')).hom.hom z +
            (biprod.inr ≫ biprod.desc (F.map g') (F.map i')).hom.hom x₁ at h1
          rw [ha, hb] at h1; exact h1.symm
        have hz0 : (F.map q).hom.hom z = 0 := by
          have hc1 : F.map g' ≫ F.map π = F.map q := by
            rw [← F.map_comp]; exact congrArg F.map (TauCeti.inl_cobaseChangeπ SQ hpo)
          have hc2 : F.map i' ≫ F.map π = 0 := by
            rw [← F.map_comp]; rw [show i' ≫ π = 0 from TauCeti.inr_cobaseChangeπ SQ hpo, F.map_zero]
          have h3 := congrArg (F.map π).hom.hom hw_map
          rw [map_add, map_zero] at h3
          have h4 := congrArg (fun τ : F.obj Q ⟶ F.obj X₃ => τ.hom.hom z) hc1
          have h5 := congrArg (fun τ : F.obj X₁ ⟶ F.obj X₃ => τ.hom.hom x₁) hc2
          change (F.map g' ≫ F.map π).hom.hom z + (F.map i' ≫ F.map π).hom.hom x₁ = 0 at h3
          rw [h4, h5] at h3
          simpa using h3
        obtain ⟨k₀, hk₀⟩ := ((shortExact_iff_fg _).mp hFQ).2.2 z hz0
        change (F.map i).hom.hom k₀ = z at hk₀
        have hx₁_eq : (F.map i').hom.hom (x₁ + (F.map u).hom.hom k₀) = 0 := by
          rw [map_add]
          have hc : F.map u ≫ F.map i' = F.map i ≫ F.map g' := by
            rw [← F.map_comp, ← F.map_comp, hpo.w]
          have h1 : (F.map i').hom.hom ((F.map u).hom.hom k₀) = (F.map g').hom.hom z := by
            rw [← hk₀]
            exact congrArg (fun τ : F.obj K ⟶ F.obj Y => τ.hom.hom k₀) hc
          rw [h1, add_comm, hw_map]
        have hx₁_neg : x₁ = -((F.map u).hom.hom k₀) := by
          have h0 := FGModuleCat.injective_of_mono (F.map i') (hx₁_eq.trans (map_zero _).symm)
          exact eq_neg_of_add_eq_zero_left h0
        refine ⟨k₀, ?_⟩
        rw [hw_dec, ← hk₀, hx₁_neg]
        have hlift : biprod.lift (F.map i) (-F.map u) =
            F.map i ≫ biprod.inl - F.map u ≫ biprod.inr := by
          rw [biprod.lift_eq, Preadditive.neg_comp, sub_eq_add_neg]
        have hl1 := congrArg (fun τ : F.obj K ⟶ F.obj Q ⊞ F.obj X₁ => τ.hom.hom k₀) hlift
        change (biprod.lift (F.map i) (-F.map u)).hom.hom k₀ =
          (F.map i ≫ biprod.inl).hom.hom k₀ - (F.map u ≫ biprod.inr).hom.hom k₀ at hl1
        rw [hl1, sub_eq_add_neg, map_neg]
        rfl
    -- Now descend `[liftQ, e₁.inv ≫ S.f] : F Q ⊞ F X₁ ⟶ S.X₂` through `F Y`!
    have hcomp0 : biprod.lift (F.map i) (-F.map u) ≫ biprod.desc liftQ (e₁.inv ≫ S.f) = 0 := by
      rw [biprod.lift_desc, Preadditive.neg_comp, hu, huF, add_neg_cancel]
    have : Epi (biprod.desc (F.map g') (F.map i')) := hSeqPush.epi_g
    let ψ : F.obj Y ⟶ S.X₂ := hSeqPush.exact.desc (biprod.desc liftQ (e₁.inv ≫ S.f)) hcomp0
    have hψ_desc : biprod.desc (F.map g') (F.map i') ≫ ψ = biprod.desc liftQ (e₁.inv ≫ S.f) :=
      hSeqPush.exact.g_desc _ hcomp0
    have hψ_comm₁₂ : F.map i' ≫ ψ = e₁.inv ≫ S.f := by
      have h1 := congrArg (biprod.inr ≫ ·) hψ_desc
      simpa only [biprod.inr_desc_assoc, biprod.inr_desc] using h1
    have hψ_comm₂₃ : ψ ≫ S.g = F.map π ≫ e₃.inv := by
      apply (cancel_epi (biprod.desc (F.map g') (F.map i'))).mp
      rw [← Category.assoc, hψ_desc]
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, hliftQ, biprod.inl_desc_assoc, ← Category.assoc, ← F.map_comp,
          show g' ≫ π = q from TauCeti.inl_cobaseChangeπ SQ hpo]
      · rw [biprod.inr_desc_assoc, Category.assoc, S.zero, Limits.comp_zero,
          biprod.inr_desc_assoc, ← Category.assoc, ← F.map_comp,
          show i' ≫ π = 0 from TauCeti.inr_cobaseChangeπ SQ hpo, F.map_zero, Limits.zero_comp]
    -- By the Short Five Lemma in `RightMod (End P)`, `ψ : F.obj Y ⟶ S.X₂` is an isomorphism!
    have hψ_mono : Mono ψ := by
      refine ConcreteCategory.mono_of_injective ψ fun y₁ y₂ hEq => ?_
      change ψ.hom.hom y₁ = ψ.hom.hom y₂ at hEq
      have hsub : ψ.hom.hom (y₁ - y₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hπ0 : (F.map π).hom.hom (y₁ - y₂) = 0 := by
        have h1 : (e₃.inv.hom.hom ((F.map π).hom.hom (y₁ - y₂))) = 0 := by
          have h2 := congrArg (fun τ : F.obj Y ⟶ S.X₃ => τ.hom.hom (y₁ - y₂)) hψ_comm₂₃
          change (S.g.hom.hom (ψ.hom.hom (y₁ - y₂))) = _ at h2
          rw [hsub, map_zero] at h2; exact h2.symm
        exact FGModuleCat.injective_of_mono e₃.inv (h1.trans (map_zero _).symm)
      obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hFS').2.2 _ hπ0
      change (F.map i').hom.hom x₁ = y₁ - y₂ at hx₁
      have hfx : (S.f.hom.hom (e₁.inv.hom.hom x₁)) = 0 := by
        have h1 := congrArg (fun τ : F.obj X₁ ⟶ S.X₂ => τ.hom.hom x₁) hψ_comm₁₂
        change ψ.hom.hom ((F.map i').hom.hom x₁) = _ at h1
        rw [hx₁, hsub] at h1; exact h1.symm
      have hx₁0 : x₁ = 0 :=
        FGModuleCat.injective_of_mono e₁.inv <|
          (FGModuleCat.injective_of_mono S.f (hfx.trans (map_zero S.f.hom.hom).symm)).trans
            (map_zero e₁.inv.hom.hom).symm
      rw [hx₁0, map_zero] at hx₁
      exact sub_eq_zero.mp hx₁.symm
    have hψ_epi : Epi ψ := by
      refine ConcreteCategory.epi_of_surjective ψ fun m => ?_
      have : Epi (F.map π) := hFS'.epi_g
      obtain ⟨y₀, hy₀⟩ := surjective_of_epi_fg (F.map π)
        (e₃.hom.hom.hom (S.g.hom.hom m))
      have hdiff : S.g.hom.hom (m - ψ.hom.hom y₀) = 0 := by
        rw [map_sub]
        have h1 := congrArg (fun τ : F.obj Y ⟶ S.X₃ => τ.hom.hom y₀) hψ_comm₂₃
        change S.g.hom.hom (ψ.hom.hom y₀) = e₃.inv.hom.hom ((F.map π).hom.hom y₀) at h1
        rw [h1, hy₀]
        have h2 := congrArg (fun τ : S.X₃ ⟶ S.X₃ => τ.hom.hom (S.g.hom.hom m)) e₃.hom_inv_id
        change S.g.hom.hom m - (e₃.hom ≫ e₃.inv).hom.hom (S.g.hom.hom m) = 0
        rw [h2]; exact sub_self _
      obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hS).2.2 _ hdiff
      refine ⟨y₀ + (F.map i').hom.hom (e₁.hom.hom.hom x₁), ?_⟩
      change ψ.hom.hom (y₀ + (F.map i').hom.hom (e₁.hom.hom.hom x₁)) = m
      rw [map_add]
      have h1 := congrArg (fun τ : F.obj X₁ ⟶ S.X₂ => τ.hom.hom (e₁.hom.hom.hom x₁)) hψ_comm₁₂
      change ψ.hom.hom ((F.map i').hom.hom (e₁.hom.hom.hom x₁)) =
        S.f.hom.hom ((e₁.hom ≫ e₁.inv).hom.hom x₁) at h1
      rw [h1, e₁.hom_inv_id]
      change ψ.hom.hom y₀ + S.f.hom.hom x₁ = m
      rw [hx₁, add_sub_cancel]
    have : IsIso ψ := isIso_of_mono_of_epi ψ
    exact (moritaImage_iff (k := k) P S.X₂).mpr ⟨Y, ⟨(asIso ψ).symm⟩⟩
  -- 5. Closed under kernels of epimorphisms (pullback along `F q : F Q ↠ F Y` + extension & retract closure!).
  have hKer : ∀ S : ShortComplex (RightMod (End P)), S.ShortExact →
      MoritaImage P S.X₂ → MoritaImage P S.X₃ → MoritaImage P S.X₁ := by
    intro S hS h₂ h₃
    obtain ⟨X, ⟨eX⟩⟩ := (moritaImage_iff (k := k) P S.X₂).mp h₂
    obtain ⟨Y, ⟨eY⟩⟩ := (moritaImage_iff (k := k) P S.X₃).mp h₃
    obtain ⟨Q, q, hQ, ⟨Z, j, hj, hSQ⟩⟩ := hGen.2 Y
    have : Projective (F.obj Q) := moritaFunctor_projective_of_inAdd (k := k) P hQ
    have : Epi S.g := hS.epi_g
    have : Mono S.f := hS.mono_f
    have hFQ := moritaFunctor_exact (k := k) E hGen.1 _ hSQ
    -- Lift `F q : F Q ⟶ F Y` along `S.g ≫ eY.hom : S.X₂ ↠ F Y` to `s : F Q ⟶ S.X₂`!
    let s : F.obj Q ⟶ S.X₂ := Projective.factorThru (F.map q ≫ eY.inv) S.g
    have hs : s ≫ S.g = F.map q ≫ eY.inv := Projective.factorThru_comp _ _
    -- Consider `φ : S.X₁ ⊞ F.obj Q ⟶ S.X₂ := biprod.desc S.f s`.
    -- We show `0 → F.obj Z --[α, F j]--> S.X₁ ⊞ F.obj Q --[S.f, s]--> S.X₂ → 0` is short exact!
    have hzs : (F.map j ≫ s) ≫ S.g = 0 := by
      rw [Category.assoc, hs, ← Category.assoc, ← F.map_comp, hj, F.map_zero, Limits.zero_comp]
    let α : F.obj Z ⟶ S.X₁ := hS.exact.lift (F.map j ≫ s) hzs
    have hα : α ≫ S.f = F.map j ≫ s := hS.exact.lift_f _ hzs
    let T : ShortComplex (RightMod (End P)) :=
      ShortComplex.mk (biprod.lift (-α) (F.map j)) (biprod.desc S.f s) (by
        rw [biprod.lift_desc, Preadditive.neg_comp, hα, neg_add_cancel])
    have hT : T.ShortExact := by
      have : Mono (F.map j) := hFQ.mono_f
      have : Epi (F.map q) := hFQ.epi_g
      rw [shortExact_iff_fg]
      refine ⟨?_, ?_, ?_⟩
      · intro a b hEq
        have h1 := congrArg (biprod.snd : S.X₁ ⊞ F.obj Q ⟶ F.obj Q).hom.hom hEq
        have hsnd : ∀ x, (biprod.snd : S.X₁ ⊞ F.obj Q ⟶ F.obj Q).hom.hom
            ((biprod.lift (-α) (F.map j)).hom.hom x) = (F.map j).hom.hom x := fun x =>
          congrArg (fun τ : F.obj Z ⟶ F.obj Q => τ.hom.hom x) (biprod.lift_snd _ _)
        exact FGModuleCat.injective_of_mono (F.map j)
          ((hsnd a).symm.trans (h1.trans (hsnd b)))
      · intro m
        obtain ⟨q₀, hq₀⟩ := surjective_of_epi_fg (F.map q) (eY.hom.hom.hom (S.g.hom.hom m))
        have hdiff : S.g.hom.hom (m - s.hom.hom q₀) = 0 := by
          rw [map_sub]
          have h1 := congrArg (fun τ : F.obj Q ⟶ S.X₃ => τ.hom.hom q₀) hs
          change S.g.hom.hom (s.hom.hom q₀) = eY.inv.hom.hom ((F.map q).hom.hom q₀) at h1
          rw [h1, hq₀]
          have h2 := congrArg (fun τ : S.X₃ ⟶ S.X₃ => τ.hom.hom (S.g.hom.hom m)) eY.hom_inv_id
          change S.g.hom.hom m - (eY.hom ≫ eY.inv).hom.hom (S.g.hom.hom m) = 0
          rw [h2]; exact sub_self _
        obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hS).2.2 _ hdiff
        refine ⟨(biprod.inl : S.X₁ ⟶ S.X₁ ⊞ F.obj Q).hom.hom x₁ +
          (biprod.inr : F.obj Q ⟶ S.X₁ ⊞ F.obj Q).hom.hom q₀, ?_⟩
        rw [map_add]
        have h1 := congrArg (fun τ : S.X₁ ⟶ S.X₂ => τ.hom.hom x₁) (biprod.inl_desc S.f s)
        have h2 := congrArg (fun τ : F.obj Q ⟶ S.X₂ => τ.hom.hom q₀) (biprod.inr_desc S.f s)
        change (biprod.inl ≫ biprod.desc S.f s).hom.hom x₁ +
          (biprod.inr ≫ biprod.desc S.f s).hom.hom q₀ = m
        rw [h1, h2]
        rw [hx₁, sub_add_cancel]
      · intro w hw
        let x₁ := (biprod.fst : S.X₁ ⊞ F.obj Q ⟶ S.X₁).hom.hom w
        let q₀ := (biprod.snd : S.X₁ ⊞ F.obj Q ⟶ F.obj Q).hom.hom w
        have hw_dec : w = (biprod.inl : S.X₁ ⟶ S.X₁ ⊞ F.obj Q).hom.hom x₁ +
            (biprod.inr : F.obj Q ⟶ S.X₁ ⊞ F.obj Q).hom.hom q₀ :=
          (congrArg (fun τ : S.X₁ ⊞ F.obj Q ⟶ _ => τ.hom.hom w)
            (biprod.total (X := S.X₁) (Y := F.obj Q))).symm
        have hw_map : S.f.hom.hom x₁ + s.hom.hom q₀ = 0 := by
          have h1 := congrArg (biprod.desc S.f s).hom.hom hw_dec
          rw [hw, map_add] at h1
          have ha := congrArg (fun τ : S.X₁ ⟶ S.X₂ => τ.hom.hom x₁) (biprod.inl_desc S.f s)
          have hb := congrArg (fun τ : F.obj Q ⟶ S.X₂ => τ.hom.hom q₀) (biprod.inr_desc S.f s)
          change 0 = (biprod.inl ≫ biprod.desc S.f s).hom.hom x₁ +
            (biprod.inr ≫ biprod.desc S.f s).hom.hom q₀ at h1
          rw [ha, hb] at h1; exact h1.symm
        have hq₀ : (F.map q).hom.hom q₀ = 0 := by
          have h1 := congrArg S.g.hom.hom hw_map
          rw [map_add, map_zero] at h1
          have hf0 : S.g.hom.hom (S.f.hom.hom x₁) = 0 :=
            congrArg (fun τ : S.X₁ ⟶ S.X₃ => τ.hom.hom x₁) S.zero
          rw [hf0, zero_add] at h1
          have h2 := congrArg (fun τ : F.obj Q ⟶ S.X₃ => τ.hom.hom q₀) hs
          change S.g.hom.hom (s.hom.hom q₀) = eY.inv.hom.hom ((F.map q).hom.hom q₀) at h2
          rw [h2] at h1
          exact FGModuleCat.injective_of_mono eY.inv (h1.trans (map_zero _).symm)
        obtain ⟨z₀, hz₀⟩ := ((shortExact_iff_fg _).mp hFQ).2.2 q₀ hq₀
        change (F.map j).hom.hom z₀ = q₀ at hz₀
        have hx₁_eq : x₁ = -(α.hom.hom z₀) := by
          apply FGModuleCat.injective_of_mono S.f
          rw [map_neg]
          have h1 := congrArg (fun τ : F.obj Z ⟶ S.X₂ => τ.hom.hom z₀) hα
          change S.f.hom.hom (α.hom.hom z₀) = s.hom.hom ((F.map j).hom.hom z₀) at h1
          rw [h1, hz₀]
          exact eq_neg_of_add_eq_zero_left hw_map
        refine ⟨z₀, ?_⟩
        rw [hw_dec, ← hz₀, hx₁_eq]
        have hlift : biprod.lift (-α) (F.map j) =
            -(α ≫ biprod.inl) + F.map j ≫ biprod.inr := by
          rw [biprod.lift_eq, Preadditive.neg_comp]
        have hl1 := congrArg (fun τ : F.obj Z ⟶ S.X₁ ⊞ F.obj Q => τ.hom.hom z₀) hlift
        change (biprod.lift (-α) (F.map j)).hom.hom z₀ =
          -((α ≫ biprod.inl).hom.hom z₀) + (F.map j ≫ biprod.inr).hom.hom z₀ at hl1
        rw [hl1, map_neg]
        rfl
    have hMid : MoritaImage P (S.X₁ ⊞ F.obj Q) :=
      hExt.prop_X₂_of_shortExact hT (moritaFunctor_mem_moritaImage (k := k) P Z) h₂
    let r₁ : Retract S.X₁ (S.X₁ ⊞ F.obj Q) :=
      { i := biprod.inl, r := biprod.fst, retract := biprod.inl_fst }
    exact hRet.of_retract r₁ hMid
  -- 6. Reflecting conflations: if `S.map F` is short exact, pushout `K ↪ Q ↠ S.X₃` along `u : K ⟶ S.X₁`
  -- gives a conflation `S'` in `C` with `S'.map F ≅ S.map F` via `(𝟙, F φ, 𝟙)`, so `φ` is iso!
  have hReflect : ∀ S : ShortComplex C, E.Conflation S ↔ (S.map F).ShortExact := by
    intro S
    refine ⟨moritaFunctor_exact (k := k) E hGen.1 S, fun hFS => ?_⟩
    obtain ⟨Q, q, hQ, ⟨K, i, hi, hSQ⟩⟩ := hGen.2 S.X₃
    have : Projective (F.obj Q) := moritaFunctor_projective_of_inAdd (k := k) P hQ
    have : Epi (F.map S.g) := hFS.epi_g
    have : Mono (S.map F).f := hFS.mono_f
    have : Mono (F.map S.f) := hFS.mono_f
    let liftF : F.obj Q ⟶ F.obj S.X₂ := Projective.factorThru (F.map q) (F.map S.g)
    have hliftF : liftF ≫ F.map S.g = F.map q := Projective.factorThru_comp _ _
    obtain ⟨h, hh⟩ := hFF.2 liftF
    dsimp only at hh
    have hhg : h ≫ S.g = q := hFF.1 (by dsimp only; rw [F.map_comp, hh, hliftF])
    have hzero : (F.map i ≫ F.map h) ≫ (S.map F).g = 0 := by
      change (F.map i ≫ F.map h) ≫ F.map S.g = 0
      rw [← F.map_comp, ← F.map_comp, Category.assoc, hhg, hi, F.map_zero]
    let uF : F.obj K ⟶ F.obj S.X₁ := hFS.exact.lift (F.map i ≫ F.map h) hzero
    have huF : uF ≫ F.map S.f = F.map i ≫ F.map h := hFS.exact.lift_f _ hzero
    obtain ⟨u, hu⟩ := hFF.2 uF
    dsimp only at hu
    have huf : u ≫ S.f = i ≫ h := hFF.1 (by dsimp only; rw [F.map_comp, F.map_comp, hu, huF])
    obtain ⟨Y, i', g', hpo, _⟩ := E.pushout_inflation i u ⟨S.X₃, q, hi, hSQ⟩
    let SQ : ShortComplex C := ShortComplex.mk i q hi
    let π : Y ⟶ S.X₃ := TauCeti.cobaseChangeπ SQ hpo
    let S' : ShortComplex C := ShortComplex.mk i' π (TauCeti.inr_cobaseChangeπ SQ hpo)
    have hS' : E.Conflation S' := by
      have h1 : E.Conflation (TauCeti.cobaseChange SQ hpo) :=
        (exactStructureToTauCeti E).conflation_cobaseChange hSQ hpo
      rwa [TauCeti.cobaseChange_def] at h1
    have hFS' : (S'.map F).ShortExact := moritaFunctor_exact (k := k) E hGen.1 S' hS'
    let φ : Y ⟶ S.X₂ := hpo.desc h S.f huf.symm
    have hφ_g' : g' ≫ φ = h := hpo.inl_desc _ _ _
    have hφ_i' : i' ≫ φ = S.f := hpo.inr_desc _ _ _
    have hφ_g : φ ≫ S.g = π := by
      refine hpo.hom_ext ?_ ?_
      · rw [← Category.assoc, hφ_g', hhg]
        exact (TauCeti.inl_cobaseChangeπ SQ hpo).symm
      · rw [← Category.assoc, hφ_i', S.zero]
        exact (TauCeti.inr_cobaseChangeπ SQ hpo).symm
    -- `F.map φ` sits between two short exact sequences with `𝟙` on left and right, so it is iso!
    have hFφ_mono : Mono (F.map φ) := by
      refine ConcreteCategory.mono_of_injective (F.map φ) fun y₁ y₂ hEq => ?_
      change (F.map φ).hom.hom y₁ = (F.map φ).hom.hom y₂ at hEq
      have hsub : (F.map φ).hom.hom (y₁ - y₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hπ0 : (F.map π).hom.hom (y₁ - y₂) = 0 := by
        have hc := congrArg (fun τ : F.obj Y ⟶ F.obj S.X₃ => τ.hom.hom (y₁ - y₂))
          (by rw [← F.map_comp, hφ_g] : F.map φ ≫ F.map S.g = F.map π)
        change (F.map S.g).hom.hom ((F.map φ).hom.hom (y₁ - y₂)) = _ at hc
        rw [hsub, map_zero] at hc; exact hc.symm
      obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hFS').2.2 _ hπ0
      change (F.map i').hom.hom x₁ = y₁ - y₂ at hx₁
      have hfx : (F.map S.f).hom.hom x₁ = 0 := by
        have hc := congrArg (fun τ : F.obj S.X₁ ⟶ F.obj S.X₂ => τ.hom.hom x₁)
          (by rw [← F.map_comp, hφ_i'] : F.map i' ≫ F.map φ = F.map S.f)
        change (F.map φ).hom.hom ((F.map i').hom.hom x₁) = _ at hc
        rw [hx₁, hsub] at hc; exact hc.symm
      have hx₁0 : x₁ = 0 := FGModuleCat.injective_of_mono (F.map S.f) (hfx.trans (map_zero _).symm)
      rw [hx₁0, map_zero] at hx₁
      exact sub_eq_zero.mp hx₁.symm
    have hFφ_epi : Epi (F.map φ) := by
      refine ConcreteCategory.epi_of_surjective (F.map φ) fun m => ?_
      have : Epi (F.map π) := hFS'.epi_g
      obtain ⟨y₀, hy₀⟩ := surjective_of_epi_fg (F.map π) ((F.map S.g).hom.hom m)
      have hdiff : (F.map S.g).hom.hom (m - (F.map φ).hom.hom y₀) = 0 := by
        rw [map_sub]
        have hc := congrArg (fun τ : F.obj Y ⟶ F.obj S.X₃ => τ.hom.hom y₀)
          (by rw [← F.map_comp, hφ_g] : F.map φ ≫ F.map S.g = F.map π)
        change (F.map S.g).hom.hom ((F.map φ).hom.hom y₀) = _ at hc
        rw [hc, hy₀, sub_self]
      obtain ⟨x₁, hx₁⟩ := ((shortExact_iff_fg _).mp hFS).2.2 _ hdiff
      change (F.map S.f).hom.hom x₁ = m - (F.map φ).hom.hom y₀ at hx₁
      refine ⟨y₀ + (F.map i').hom.hom x₁, ?_⟩
      change (F.map φ).hom.hom (y₀ + (F.map i').hom.hom x₁) = m
      rw [map_add]
      have hc := congrArg (fun τ : F.obj S.X₁ ⟶ F.obj S.X₂ => τ.hom.hom x₁)
        (by rw [← F.map_comp, hφ_i'] : F.map i' ≫ F.map φ = F.map S.f)
      change (F.map φ).hom.hom ((F.map i').hom.hom x₁) = (F.map S.f).hom.hom x₁ at hc
      rw [hc, hx₁, add_sub_cancel]
    have : IsIso (F.map φ) := isIso_of_mono_of_epi (F.map φ)
    obtain ⟨ψ, hψ⟩ := hFF.2 (inv (F.map φ))
    dsimp only at hψ
    let eφ : Y ≅ S.X₂ :=
      { hom := φ, inv := ψ,
        hom_inv_id := hFF.1 (by dsimp only; rw [F.map_comp, hψ, IsIso.hom_inv_id, F.map_id]),
        inv_hom_id := hFF.1 (by dsimp only; rw [F.map_comp, hψ, IsIso.inv_hom_id, F.map_id]) }
    let eS'S : S' ≅ S :=
      ShortComplex.isoMk (Iso.refl S.X₁) eφ (Iso.refl S.X₃)
        (by change 𝟙 S.X₁ ≫ S.f = i' ≫ φ; rw [hφ_i', Category.id_comp])
        (by change φ ≫ S.g = π ≫ 𝟙 S.X₃; rw [hφ_g, Category.comp_id])
    exact E.isClosedUnderIsomorphisms.of_iso eS'S hS'
  exact ⟨⟨⟨hIso, hZero, hExt, hRet⟩, hProj, hKer⟩, hReflect⟩

/-- **Proposition 2.2 (3)**: Construct the exact `k`-linear equivalence
`moritaEquiv : C ≌ (MoritaImage P).FullSubcategory`. -/
noncomputable def moritaEquiv [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) :
    C ≌ (MoritaImage P).FullSubcategory :=
  let F : C ⥤ (MoritaImage P).FullSubcategory :=
    ObjectProperty.lift (MoritaImage P) (moritaFunctor k P) (moritaFunctor_mem_moritaImage P)
  letI : F.Full :=
    { map_surjective := fun {X Y} φ => by
        obtain ⟨f, hf⟩ := (moritaFunctor_map_bijective (k := k) E hGen X Y).2 ((MoritaImage P).ι.map φ)
        exact ⟨f, (ObjectProperty.fullyFaithfulι _).map_injective hf⟩ }
  letI : F.Faithful :=
    { map_injective := fun {X Y} f g h =>
        (moritaFunctor_map_bijective (k := k) E hGen X Y).1 (congrArg (MoritaImage P).ι.map h) }
  letI : F.EssSurj :=
    { mem_essImage := fun M => by
        obtain ⟨X, ⟨e⟩⟩ := (moritaImage_iff (k := k) P M.obj).mp M.property
        exact ⟨X, ⟨(MoritaImage P).isoMk e.symm⟩⟩ }
  letI : F.IsEquivalence := {}
  F.asEquivalence

theorem moritaEquiv_functor_obj [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) (X : C) :
    ((moritaEquiv (k := k) E hGen).functor.obj X).obj = (moritaFunctor k P).obj X :=
  rfl

theorem moritaEquiv_functor_map [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P)
    {X Y : C} (f : X ⟶ Y) :
    ((moritaEquiv (k := k) E hGen).functor.map f).hom = (moritaFunctor k P).map f :=
  rfl

instance moritaEquiv_functor_additive [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) :
    (moritaEquiv (k := k) E hGen).functor.Additive where
  map_add := fun {X Y f g} => by
    apply ObjectProperty.hom_ext
    exact (moritaFunctor k P).map_add

/-- **Proposition 2.2**: `HasExactLinearEquiv k E (End P) (MoritaImage P)`. -/
theorem hasExactLinearEquiv_moritaImage [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    HasExactLinearEquiv k E (End P) (MoritaImage P) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  refine ⟨moritaEquiv (k := k) E hGen, moritaEquiv_functor_additive E hGen, fun c f => ?_, ?_⟩
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
    apply MoritaHom.ext
    change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
  · exact (moritaImage_isResolving_and_reflects (k := k) E hGen).2

/-- A `k`-linear structure on `𝒞.FullSubcategory` for any `𝒞 : ObjectProperty (RightMod Λ)`
over a `k`-algebra `Λ`. -/
@[instance_reducible]
noncomputable def linearFullSubcategoryRightMod {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (𝒞 : ObjectProperty (RightMod Λ)) : Linear k 𝒞.FullSubcategory where
  homModule X Y :=
    { smul := fun c f => ObjectProperty.homMk (c • f.hom)
      one_smul := fun f => by apply ObjectProperty.hom_ext; exact one_smul k f.hom
      mul_smul := fun a b f => by apply ObjectProperty.hom_ext; exact mul_smul a b f.hom
      smul_zero := fun c => by apply ObjectProperty.hom_ext; exact smul_zero c
      smul_add := fun c f g => by apply ObjectProperty.hom_ext; exact smul_add c f.hom g.hom
      add_smul := fun a b f => by apply ObjectProperty.hom_ext; exact add_smul a b f.hom
      zero_smul := fun f => by apply ObjectProperty.hom_ext; exact zero_smul k f.hom }
  smul_comp := fun _ _ _ c f g => by
    apply ObjectProperty.hom_ext; exact Linear.smul_comp _ _ _ c f.hom g.hom
  comp_smul := fun _ _ _ f c g => by
    apply ObjectProperty.hom_ext; exact Linear.comp_smul _ _ _ f.hom c g.hom

/-- `IsSplitEnd k X ↔ IsSplitEnd k ((moritaFunctor k P).obj X)`. -/
theorem isSplitEnd_moritaFunctor_iff (E : Statement.ExactStructure C) {P : C}
    (hGen : IsProjectiveGenerator E P) (X : C) :
    IsSplitEnd k X ↔ IsSplitEnd k ((moritaFunctor k P).obj X) := by
  have hFF := moritaFunctor_map_bijective (k := k) E hGen X X
  have hLin : ∀ (c : k) (f : X ⟶ X), (moritaFunctor k P).map (c • f) = c • (moritaFunctor k P).map f := by
    intro c f; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    apply MoritaHom.ext
    change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
  have hPow : ∀ (g : X ⟶ X) (n : ℕ),
      (moritaFunctor k P).map (End.of g ^ n).asHom = (End.of ((moritaFunctor k P).map g) ^ n).asHom := by
    intro g n
    induction n with
    | zero => exact (moritaFunctor k P).map_id X
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (moritaFunctor k P).map (g ≫ (End.of g ^ n).asHom) =
        (moritaFunctor k P).map g ≫ (End.of ((moritaFunctor k P).map g) ^ n).asHom
      rw [(moritaFunctor k P).map_comp, ih]
  constructor
  · intro h φ
    obtain ⟨f, rfl⟩ := hFF.2 φ
    obtain ⟨c, n, hn⟩ := h f
    refine ⟨c, n, ?_⟩
    apply End.ext
    have h1 : (moritaFunctor k P).map f - c • 𝟙 ((moritaFunctor k P).obj X) =
        (moritaFunctor k P).map (f - c • 𝟙 X) := by
      rw [(moritaFunctor k P).map_sub, hLin, (moritaFunctor k P).map_id]
    rw [h1, ← hPow, hn]
    exact (moritaFunctor k P).map_zero X X
  · intro h f
    obtain ⟨c, n, hn⟩ := h ((moritaFunctor k P).map f)
    refine ⟨c, n, ?_⟩
    apply End.ext
    apply hFF.1
    dsimp only
    rw [hPow]
    have h1 : (moritaFunctor k P).map (f - c • 𝟙 X) =
        (moritaFunctor k P).map f - c • 𝟙 ((moritaFunctor k P).obj X) := by
      rw [(moritaFunctor k P).map_sub, hLin, (moritaFunctor k P).map_id]
    rw [h1, hn]
    exact ((moritaFunctor k P).map_zero X X).symm

/-- If every `E`-projective indecomposable has split endomorphism ring, then `End P` is a split
`k`-algebra (using `isSplitAlgebra_end_of_isSplitEnd` from `DualityAndK0`!). -/
theorem isSplitAlgebra_end_of_projective_splitEnd [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P)
    (hSplitProj : ∀ Q : C, E.IsProjective Q → Statement.IsIndecomposable Q → IsSplitEnd k Q) :
    IsSplitAlgebra k (End P) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let _ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  -- Transport `End P ≃ₐ[k] End ((moritaFunctor k P).obj P)` and apply `isSplitAlgebra_end_of_isSplitEnd`!
  let FP := (moritaFunctor k P).obj P
  let hRes := (moritaImage_isResolving_and_reflects (k := k) E hGen).1
  have hSplitFP : ∀ Z : RightMod (End P), InAdd FP Z → Statement.IsIndecomposable Z → IsSplitEnd k Z := by
    intro Z hZ hInd
    have hZ_mem : MoritaImage P Z := by
      have : (MoritaImage P).IsClosedUnderIsomorphisms := hRes.1.1
      have : (MoritaImage P).ContainsZero := hRes.1.2.1
      have : (MoritaImage P).IsClosedUnderExtensions := hRes.1.2.2.1
      have : (MoritaImage P).IsStableUnderRetracts := hRes.1.2.2.2
      have hPow : ∀ n, MoritaImage P (finPower FP n) := by
        intro n
        induction n with
        | zero =>
          exact (MoritaImage P).prop_of_iso
            (((moritaFunctor k P).map_isZero (isZero_zero C)).iso (isZero_zero _))
            (moritaFunctor_mem_moritaImage (k := k) P 0)
        | succ n ih =>
          exact (MoritaImage P).prop_X₂_of_shortExact
            (ShortComplex.Splitting.shortExact
              (ShortComplex.Splitting.ofHasBinaryBiproduct (finPower FP n) FP))
            ih (moritaFunctor_mem_moritaImage (k := k) P P)
      obtain ⟨n, ⟨r⟩⟩ := hZ
      exact (MoritaImage P).prop_of_retract r (hPow n)
    obtain ⟨Q, ⟨eQ⟩⟩ := (moritaImage_iff (k := k) P Z).mp hZ_mem
    have hQ_proj : E.IsProjective Q := by
      have hInAddP : InAdd P P := ⟨1, ⟨{ i := biprod.inr, r := biprod.snd, retract := biprod.inr_snd }⟩⟩
      have : Projective FP := moritaFunctor_projective_of_inAdd (k := k) P hInAddP
      have hZ_proj : Projective Z := by
        have hPow : ∀ n, Projective (finPower FP n) := by
          intro n
          induction n with
          | zero => exact Projective.mk fun f e _ => ⟨0, (isZero_zero _).eq_of_src _ _⟩
          | succ n ih =>
            have : Projective (finPower FP n) := ih
            exact Projective.mk fun f e _ =>
              let f' : finPower FP n ⊞ FP ⟶ _ := f
              ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ f') e)
                (Projective.factorThru (biprod.inr ≫ f') e), by
                change biprod.desc _ _ ≫ e = f'
                apply biprod.hom_ext'
                · rw [biprod.inl_desc_assoc, Projective.factorThru_comp]
                · rw [biprod.inr_desc_assoc, Projective.factorThru_comp]⟩
        obtain ⟨n, ⟨r⟩⟩ := hZ
        have : Projective (finPower FP n) := hPow n
        exact Projective.mk fun {A B} f e _ =>
          ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by
            rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, r.retract,
              Category.id_comp]⟩
      have hFQ_proj : Projective ((moritaFunctor k P).obj Q) := Projective.of_iso eQ hZ_proj
      have hSubProj : IsSubcatProjective (MoritaImage P) ((moritaFunctor k P).obj Q) := by
        rw [isSubcatProjective_eq_isRightProj_of_isResolving hRes]
        exact hFQ_proj
      have : (MoritaImage P).IsClosedUnderIsomorphisms := hRes.1.1
      exact (isProjective_iff_of_exactEquiv (moritaEquiv (k := k) E hGen)
        (moritaImage_isResolving_and_reflects (k := k) E hGen).2 Q).mpr hSubProj
    have hFQ_ind : Statement.IsIndecomposable ((moritaFunctor k P).obj Q) :=
      ⟨fun h0 => hInd.1 (h0.of_iso eQ), fun A B ⟨iso⟩ => hInd.2 A B ⟨eQ ≪≫ iso⟩⟩
    have : (MoritaImage P).IsClosedUnderIsomorphisms := hRes.1.1
    have : (MoritaImage P).ContainsZero := hRes.1.2.1
    have : (MoritaImage P).IsStableUnderRetracts := hRes.1.2.2.2
    have : (MoritaImage P).IsClosedUnderBinaryProducts :=
      ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff (MoritaImage P)).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
    have hQ_ind : Statement.IsIndecomposable Q :=
      (isIndecomposable_iff_of_equiv (moritaEquiv (k := k) E hGen) Q).mpr hFQ_ind
    have hSplitFQ : IsSplitEnd k ((moritaFunctor k P).obj Q) :=
      (isSplitEnd_moritaFunctor_iff (k := k) E hGen Q).mp (hSplitProj Q hQ_proj hQ_ind)
    intro f
    obtain ⟨c, n, hn⟩ := hSplitFQ (eQ.inv ≫ f ≫ eQ.hom)
    refine ⟨c, n, ?_⟩
    have hconj : ∀ m : ℕ, (End.of (eQ.inv ≫ f ≫ eQ.hom - c • 𝟙 _) ^ m).asHom =
        eQ.inv ≫ (End.of (f - c • 𝟙 Z) ^ m).asHom ≫ eQ.hom := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        change (eQ.inv ≫ f ≫ eQ.hom - c • 𝟙 _) ≫ (End.of _ ^ m).asHom =
          eQ.inv ≫ ((f - c • 𝟙 Z) ≫ (End.of _ ^ m).asHom) ≫ eQ.hom
        rw [ih]
        have h1 : eQ.inv ≫ f ≫ eQ.hom - c • 𝟙 ((moritaFunctor k P).obj Q) =
            eQ.inv ≫ (f - c • 𝟙 Z) ≫ eQ.hom := by
          simp [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp]
        rw [h1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
    apply End.ext
    have h1 := hconj n
    rw [hn] at h1
    have h2 := congrArg (fun u => eQ.hom ≫ u ≫ eQ.inv) h1
    simpa [Category.assoc] using h2.symm
  have : IsArtinianRing (End P)ᵐᵒᵖ := isArtinian_of_tower k inferInstance
  obtain ⟨r, Xs, hXs_ind, ⟨eDec⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct FP
  have hXs_split : ∀ a : Fin r, IsSplitEnd k (Xs a) := fun a => by
    let i0 : FP ⟶ finPower FP 1 := biprod.inr
    let r0 : finPower FP 1 ⟶ FP := biprod.snd
    have h0 : i0 ≫ r0 = 𝟙 FP := biprod.inr_snd
    have hRet : InAdd FP (Xs a) :=
      ⟨1, ⟨{ i := biproduct.ι Xs a ≫ eDec.inv ≫ i0
             r := r0 ≫ eDec.hom ≫ biproduct.π Xs a
             retract := by
               rw [Category.assoc, Category.assoc, ← Category.assoc i0, h0, Category.id_comp,
                 Iso.inv_hom_id_assoc, biproduct.ι_π_self] }⟩⟩
    have : IsLocalRing (End (Xs a)) := hXs_ind a
    exact hSplitFP (Xs a) hRet
      ((isIndecomposable_iff_indecomposable (Xs a)).mpr TauCeti.indecomposable_of_isLocalRing_end)
  have hSplitEndFP : IsSplitAlgebra k (End FP) :=
    isSplitAlgebra_end_of_isSplitEnd Xs FP eDec hXs_split
  -- Transport `IsSplitAlgebra` along the `k`-algebra isomorphism `End P ≃ₐ[k] End FP`!
  let eAlg : End P ≃ₐ[k] End FP :=
    { toFun := fun a => End.of ((moritaFunctor k P).map a.asHom)
      invFun := fun b => End.of ((moritaFunctor_map_bijective (k := k) E hGen P P).2 b.asHom).choose
      left_inv := fun a => End.ext ((moritaFunctor_map_bijective (k := k) E hGen P P).1
        ((moritaFunctor_map_bijective (k := k) E hGen P P).2 ((moritaFunctor k P).map a.asHom)).choose_spec)
      right_inv := fun b => End.ext
        ((moritaFunctor_map_bijective (k := k) E hGen P P).2 b.asHom).choose_spec
      map_mul' := fun a b => End.ext (by
        change (moritaFunctor k P).map (b.asHom ≫ a.asHom) =
          (moritaFunctor k P).map b.asHom ≫ (moritaFunctor k P).map a.asHom
        exact (moritaFunctor k P).map_comp b.asHom a.asHom)
      map_add' := fun a b => End.ext (moritaFunctor k P).map_add
      map_smul' := fun c a => End.ext (by
        change (moritaFunctor k P).map (c • a.asHom) = c • (moritaFunctor k P).map a.asHom
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        apply MoritaHom.ext
        change u.val ≫ (c • a.asHom) = (c • 𝟙 P) ≫ (u.val ≫ a.asHom)
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]) }
  -- Transport `IsSplitAlgebra` along `eAlg : End P ≃ₐ[k] End FP` via `eAlg.op`!
  intro I hImax
  let eOp : (End P)ᵐᵒᵖ ≃ₐ[k] (End FP)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (eAlg x.unop)
      invFun := fun y => MulOpposite.op (eAlg.symm y.unop)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_mul' := fun x y => by simp [MulOpposite.op_mul]
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change MulOpposite.op (eAlg (c • x.unop)) = c • MulOpposite.op (eAlg x.unop)
        rw [map_smul]; rfl }
  let J : Ideal (End FP)ᵐᵒᵖ := I.comap eOp.symm.toRingHom
  have hJmax : J.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective eOp.symm.toRingHom eOp.symm.surjective
  have hBijJ := hSplitEndFP J hJmax
  -- Build an additive equivalence `((End P)ᵐᵒᵖ ⧸ I) ≃+ ((End FP)ᵐᵒᵖ ⧸ J)` intertwining `eOp`.
  let toQ : ((End P)ᵐᵒᵖ ⧸ I) →+ ((End FP)ᵐᵒᵖ ⧸ J) :=
    QuotientAddGroup.lift I.toAddSubgroup
      ((QuotientAddGroup.mk' J.toAddSubgroup).comp eOp.toAddMonoidHom)
      (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr (by
        change eOp.symm (eOp x) ∈ I; rwa [eOp.symm_apply_apply]))
  let invQ : ((End FP)ᵐᵒᵖ ⧸ J) →+ ((End P)ᵐᵒᵖ ⧸ I) :=
    QuotientAddGroup.lift J.toAddSubgroup
      ((QuotientAddGroup.mk' I.toAddSubgroup).comp eOp.symm.toAddMonoidHom)
      (fun y hy => (QuotientAddGroup.eq_zero_iff _).mpr hy)
  let eQ : ((End P)ᵐᵒᵖ ⧸ I) ≃+ ((End FP)ᵐᵒᵖ ⧸ J) :=
    { toFun := toQ
      invFun := invQ
      left_inv := fun q => Submodule.Quotient.induction_on I q fun x => by
        change Submodule.Quotient.mk (eOp.symm (eOp x)) = Submodule.Quotient.mk x
        rw [eOp.symm_apply_apply]
      right_inv := fun q => Submodule.Quotient.induction_on J q fun y => by
        change Submodule.Quotient.mk (eOp (eOp.symm y)) = Submodule.Quotient.mk y
        rw [eOp.apply_symm_apply]
      map_add' := toQ.map_add }
  have heQ_smul : ∀ (a : (End P)ᵐᵒᵖ) (q : (End P)ᵐᵒᵖ ⧸ I),
      eQ (a • q) = eOp a • eQ q := fun a q =>
    Submodule.Quotient.induction_on I q fun x => by
      change Submodule.Quotient.mk (eOp (a * x)) = Submodule.Quotient.mk (eOp a * eOp x)
      rw [map_mul]
  let φEnd : Module.End (End P)ᵐᵒᵖ ((End P)ᵐᵒᵖ ⧸ I) → Module.End (End FP)ᵐᵒᵖ ((End FP)ᵐᵒᵖ ⧸ J) :=
    fun f =>
      { toFun := fun y => eQ (f (eQ.symm y))
        map_add' := fun _ _ => by rw [map_add, map_add, map_add]
        map_smul' := fun b y => by
          rw [RingHom.id_apply]
          have hb : b = eOp (eOp.symm b) := (eOp.apply_symm_apply b).symm
          have h1 : eQ.symm (b • y) = eOp.symm b • eQ.symm y :=
            eQ.injective (by rw [eQ.apply_symm_apply, heQ_smul, eQ.apply_symm_apply, ← hb])
          rw [h1, f.map_smul, heQ_smul, ← hb] }
  let ψEnd : Module.End (End FP)ᵐᵒᵖ ((End FP)ᵐᵒᵖ ⧸ J) → Module.End (End P)ᵐᵒᵖ ((End P)ᵐᵒᵖ ⧸ I) :=
    fun g =>
      { toFun := fun x => eQ.symm (g (eQ x))
        map_add' := fun _ _ => by rw [map_add, map_add, map_add]
        map_smul' := fun a x => by
          rw [RingHom.id_apply, heQ_smul, g.map_smul]
          exact eQ.injective (by rw [eQ.apply_symm_apply, heQ_smul, eQ.apply_symm_apply]) }
  have hφ_bij : Function.Bijective φEnd := Function.bijective_iff_has_inverse.mpr
    ⟨ψEnd, fun f => LinearMap.ext fun x => by change eQ.symm (eQ (f (eQ.symm (eQ x)))) = f x; simp,
     fun g => LinearMap.ext fun y => by change eQ (eQ.symm (g (eQ (eQ.symm y)))) = g y; simp⟩
  have hcomm : φEnd ∘ algebraMap k (Module.End (End P)ᵐᵒᵖ ((End P)ᵐᵒᵖ ⧸ I)) =
      algebraMap k (Module.End (End FP)ᵐᵒᵖ ((End FP)ᵐᵒᵖ ⧸ J)) := by
    funext c; apply LinearMap.ext; intro y
    change eQ ((algebraMap k (Module.End (End P)ᵐᵒᵖ ((End P)ᵐᵒᵖ ⧸ I)) c) (eQ.symm y)) =
      (algebraMap k (Module.End (End FP)ᵐᵒᵖ ((End FP)ᵐᵒᵖ ⧸ J)) c) y
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← algebraMap_smul (End P)ᵐᵒᵖ c (eQ.symm y), ← algebraMap_smul (End FP)ᵐᵒᵖ c y,
      heQ_smul, eOp.commutes, eQ.apply_symm_apply]
  exact ⟨fun c₁ c₂ h => hBijJ.1 (by
      have := congrArg φEnd h
      exact (congrFun hcomm c₁).symm.trans (this.trans (congrFun hcomm c₂))),
    fun f => by
      obtain ⟨c, hc⟩ := hBijJ.2 (φEnd f)
      exact ⟨c, hφ_bij.1 ((congrFun hcomm c).trans hc)⟩⟩

end Morita

/-! ### 6. All-degree `Ext` comparison and unsplit simple-count comparison (Proposition 2.2) -/

section MoritaExtAndCounts

variable {k : Type u} [Field k]
variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Linear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- A projective resolution of `X` in an exact category `(C, E)`: a sequence of conflations
`0 → syz (n + 1) → proj n → syz n → 0` starting at `syz 0 = X` with every `proj n` projective. -/
structure ExactProjResolution (E : Statement.ExactStructure C) (X : C) where
  syz : ℕ → C
  proj : ℕ → C
  syz_zero : syz 0 = X
  proj_isProjective : ∀ n, E.IsProjective (proj n)
  infl : ∀ n, syz (n + 1) ⟶ proj n
  defl : ∀ n, proj n ⟶ syz n
  zero : ∀ n, infl n ≫ defl n = 0
  conflation : ∀ n, E.Conflation (ShortComplex.mk (infl n) (defl n) (zero n))

namespace ExactProjResolution

variable {E : Statement.ExactStructure C} {X : C}

/-- The `n`-th differential `d_n : proj (n + 1) ⟶ proj n` of an exact projective resolution. -/
def d (r : ExactProjResolution E X) (n : ℕ) : r.proj (n + 1) ⟶ r.proj n :=
  r.defl (n + 1) ≫ r.infl n

theorem d_comp_d (r : ExactProjResolution E X) (n : ℕ) :
    r.d (n + 1) ≫ r.d n = 0 := by
  dsimp only [d]
  rw [Category.assoc, ← Category.assoc (r.infl (n + 1)), r.zero (n + 1),
    Limits.zero_comp, Limits.comp_zero]

/-- Shift a projective resolution by one degree, yielding a projective resolution of `r.syz 1`. -/
def shift (r : ExactProjResolution E X) : ExactProjResolution E (r.syz 1) where
  syz n := r.syz (n + 1)
  proj n := r.proj (n + 1)
  syz_zero := rfl
  proj_isProjective n := r.proj_isProjective (n + 1)
  infl n := r.infl (n + 1)
  defl n := r.defl (n + 1)
  zero n := r.zero (n + 1)
  conflation n := r.conflation (n + 1)

/-- The `k`-linear cochain differential `Hom_C(proj n, Y) →ₗ[k] Hom_C(proj (n + 1), Y)`. -/
def precompD (k : Type u) [Field k] [Linear k C] (r : ExactProjResolution E X) (Y : C) (n : ℕ) :
    (r.proj n ⟶ Y) →ₗ[k] (r.proj (n + 1) ⟶ Y) where
  toFun f := r.d n ≫ f
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
theorem precompD_comp_precompD (r : ExactProjResolution E X) (Y : C) (n : ℕ) :
    (r.precompD k Y (n + 1)).comp (r.precompD k Y n) = 0 := by
  apply LinearMap.ext; intro f
  change r.d (n + 1) ≫ (r.d n ≫ f) = 0
  rw [← Category.assoc, r.d_comp_d n, Limits.zero_comp]

/-- The submodule of coboundaries inside the `(n + 1)`-cocycles `ker (precompD (n + 1))`. -/
def coboundarySubmodule (k : Type u) [Field k] [Linear k C]
    (r : ExactProjResolution E X) (Y : C) (n : ℕ) :
    Submodule k (LinearMap.ker (r.precompD k Y (n + 1))) :=
  LinearMap.range ((r.precompD k Y n).codRestrict (LinearMap.ker (r.precompD k Y (n + 1)))
    (fun f => by
      change r.d (n + 1) ≫ (r.d n ≫ f) = 0
      rw [← Category.assoc, r.d_comp_d n, Limits.zero_comp]))

/-- The `i`-th `Ext`-cohomology `H^i(Hom_C(P_•, Y))` computed from a projective resolution `r`
in `(C, E)`. -/
def extCohomology (k : Type u) [Field k] [Linear k C]
    (r : ExactProjResolution E X) (Y : C) : ℕ → Type u
  | 0 => LinearMap.ker (r.precompD k Y 0)
  | n + 1 => LinearMap.ker (r.precompD k Y (n + 1)) ⧸ r.coboundarySubmodule k Y n

instance extCohomologyAddCommGroup (r : ExactProjResolution E X) (Y : C) :
    ∀ i : ℕ, AddCommGroup (r.extCohomology k Y i)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (r.precompD k Y 0)))
  | n + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (r.precompD k Y (n + 1)) ⧸ r.coboundarySubmodule k Y n))

instance extCohomologyModule (r : ExactProjResolution E X) (Y : C) :
    ∀ i : ℕ, Module k (r.extCohomology k Y i)
  | 0 => inferInstanceAs (Module k (LinearMap.ker (r.precompD k Y 0)))
  | n + 1 => inferInstanceAs (Module k
      (LinearMap.ker (r.precompD k Y (n + 1)) ⧸ r.coboundarySubmodule k Y n))

/-- The `(n + 1)`-st cohomology of `r.shift` is definitionally identical to the `(n + 2)`-nd
cohomology of `r`. -/
def shiftExtCohomologyEquiv (r : ExactProjResolution E X) (Y : C) (n : ℕ) :
    r.extCohomology k Y (n + 2) ≃ₗ[k] r.shift.extCohomology k Y (n + 1) :=
  LinearEquiv.refl k _

/-- Helper: `ker (precompD n) ≃ₗ[k] (r.syz n ⟶ Y)` via precomposition with `r.defl n`. -/
noncomputable def kerPrecompDEquiv (r : ExactProjResolution E X) (Y : C) (n : ℕ) :
    LinearMap.ker (r.precompD k Y n) ≃ₗ[k] (r.syz n ⟶ Y) := by
  have hpair := (exactStructureToTauCeti E).isKernelCokernelPair _ (r.conflation n)
  have hpairNext := (exactStructureToTauCeti E).isKernelCokernelPair _ (r.conflation (n + 1))
  have : Epi (r.defl n) := hpair.epi_g
  have : Epi (r.defl (n + 1)) := hpairNext.epi_g
  let toFun : (r.syz n ⟶ Y) →ₗ[k] LinearMap.ker (r.precompD k Y n) :=
    { toFun := fun g => ⟨r.defl n ≫ g, by
        change (r.defl (n + 1) ≫ r.infl n) ≫ (r.defl n ≫ g) = 0
        rw [Category.assoc, ← Category.assoc (r.infl n), r.zero n, Limits.zero_comp, Limits.comp_zero]⟩
      map_add' := fun g₁ g₂ => Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun c g => Subtype.ext (Linear.comp_smul _ _ _ _ _ _) }
  have hBij : Function.Bijective toFun := by
    refine ⟨fun g₁ g₂ h => (cancel_epi (r.defl n)).mp (congrArg Subtype.val h), fun ⟨f, hf⟩ => ?_⟩
    have hif : r.infl n ≫ f = 0 := (cancel_epi (r.defl (n + 1))).mp (by
      rw [Limits.comp_zero, ← Category.assoc]; exact hf)
    exact ⟨hpair.desc f hif, Subtype.ext (hpair.g_desc f hif)⟩
  exact (LinearEquiv.ofBijective toFun hBij).symm

end ExactProjResolution

/-- Every object `X : C` admits an `ExactProjResolution E X` when `E` has a projective generator
`P`. -/
theorem exists_exactProjResolution (E : Statement.ExactStructure C) {P : C}
    (hGen : IsProjectiveGenerator E P) (X : C) :
    Nonempty (ExactProjResolution E X) := by
  have hstep : ∀ Z : C, ∃ (Q K : C) (i : K ⟶ Q) (p : Q ⟶ Z) (h : i ≫ p = 0),
      E.IsProjective Q ∧ E.Conflation (ShortComplex.mk i p h) := fun Z => by
    obtain ⟨Q, p, hQ, K, i, h, hConf⟩ := hGen.2 Z
    exact ⟨Q, K, i, p, h, isProjective_of_inAdd E hGen.1 hQ, hConf⟩
  choose Qstep Kstep istep pstep hstep0 hQproj hConf using hstep
  let syz : ℕ → C := fun n => Nat.rec X (fun _ Z => Kstep Z) n
  refine ⟨{
    syz := syz
    proj := fun n => Qstep (syz n)
    syz_zero := rfl
    proj_isProjective := fun n => hQproj (syz n)
    infl := fun n => istep (syz n)
    defl := fun n => pstep (syz n)
    zero := fun n => hstep0 (syz n)
    conflation := fun n => hConf (syz n) }⟩

/-- **Proposition 2.2 (1), all-degree `Ext` comparison**: for any projective resolution `r` of `X`
in `(C, E)` and every degree `i : ℕ`, the `i`-th `Ext`-cohomology `H^i(Hom_C(P_•, Y))` is
`k`-linearly isomorphic to `Abelian.Ext ((moritaFunctor k P).obj X) ((moritaFunctor k P).obj Y) i`.
In particular, `Ext_E^i(X, Y)` is independent of the choice of projective resolution and agrees
with `Ext_Λ^i(ℙ X, ℙ Y)` in every degree `i ≥ 0`. -/
theorem moritaFunctor_ext_equiv (E : Statement.ExactStructure C) {P : C}
    (hGen : IsProjectiveGenerator E P) (X Y : C) (r : ExactProjResolution E X) (i : ℕ) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    letI : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    letI : HasExt.{u} (RightMod (End P)) := hasExt_of_enoughProjectives _
    Nonempty (r.extCohomology k Y i ≃ₗ[k]
      Abelian.Ext.{u} ((moritaFunctor k P).obj X) ((moritaFunctor k P).obj Y) i) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  let : HasExt.{u} (RightMod (End P)) := hasExt_of_enoughProjectives _
  let F := moritaFunctor k P
  have hF_lin : ∀ {A B : C} (c : k) (f : A ⟶ B), F.map (c • f) = c • F.map f := by
    intro A B c f
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u; apply MoritaHom.ext
    change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
  have hHomEquiv : ∀ (A B : C), (A ⟶ B) ≃ₗ[k] (F.obj A ⟶ F.obj B) := fun A B =>
    LinearEquiv.ofBijective
      { toFun := fun f => F.map f
        map_add' := fun _ _ => F.map_add
        map_smul' := fun c f => hF_lin c f }
      (moritaFunctor_map_bijective (k := k) E hGen A B)
  have hFproj : ∀ Q : C, E.IsProjective Q → Projective (F.obj Q) := fun Q hQ => by
    obtain ⟨Q₀, p₀, hQ₀, hDefl⟩ := hGen.2 Q
    obtain ⟨s, hs⟩ := hQ hDefl (𝟙 Q)
    obtain ⟨n, ⟨rQ₀⟩⟩ := hQ₀
    have hInAddQ : InAdd P Q := ⟨n, ⟨{
      i := s ≫ rQ₀.i, r := rQ₀.r ≫ p₀,
      retract := by rw [Category.assoc, ← Category.assoc rQ₀.i, rQ₀.retract, Category.id_comp, hs] }⟩⟩
    exact moritaFunctor_projective_of_inAdd (k := k) P hInAddQ
  -- Induct on `i` uniformly over all `X` and `r : ExactProjResolution E X`.
  induction i generalizing X with
  | zero =>
    have hSyz0 : r.syz 0 = X := r.syz_zero
    let e0 : r.extCohomology k Y 0 ≃ₗ[k] (X ⟶ Y) :=
      (r.kerPrecompDEquiv Y 0).trans
        { toFun := fun g => eqToHom hSyz0.symm ≫ g
          invFun := fun g => eqToHom hSyz0 ≫ g
          left_inv := fun g => by dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          right_inv := fun g => by dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let eMk0 : (F.obj X ⟶ F.obj Y) ≃ₗ[k] Abelian.Ext.{u} (F.obj X) (F.obj Y) 0 :=
      LinearEquiv.ofBijective
        { toFun := Abelian.Ext.mk₀
          map_add' := fun _ _ => Abelian.Ext.mk₀_add _ _
          map_smul' := fun _ _ => Abelian.Ext.mk₀_smul _ _ }
        (Abelian.Ext.mk₀_bijective (F.obj X) (F.obj Y))
    exact ⟨e0.trans ((hHomEquiv X Y).trans eMk0)⟩
  | succ i ih =>
    let S0 : ShortComplex C := ShortComplex.mk (r.infl 0) (r.defl 0) (r.zero 0)
    have hFS0 : (S0.map F).ShortExact := moritaFunctor_exact (k := k) E hGen.1 S0 (r.conflation 0)
    have : Projective (S0.map F).X₂ := hFproj (r.proj 0) (r.proj_isProjective 0)
    have : Projective (F.obj (r.proj 0)) := hFproj (r.proj 0) (r.proj_isProjective 0)
    have hSyz0 : r.syz 0 = X := r.syz_zero
    let eX : F.obj (r.syz 0) ≅ F.obj X := eqToIso (congrArg F.obj hSyz0)
    cases i with
    | zero =>
      -- Degree 1: `ker(precompD 1) ⧸ im(precompD 0) ≃ₗ[k] Ext¹(F(syz 0), F(Y)) ≃ₗ[k] Ext¹(F X, F Y)`.
      let φ : LinearMap.ker (r.precompD k Y 1) →ₗ[k] Abelian.Ext.{u} (F.obj (r.syz 0)) (F.obj Y) 1 :=
        { toFun := fun z =>
            hFS0.extClass.comp (Abelian.Ext.mk₀ (F.map (r.kerPrecompDEquiv Y 1 z))) (add_zero 1)
          map_add' := fun z₁ z₂ => by
            rw [map_add, F.map_add, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
          map_smul' := fun c z => by
            rw [RingHom.id_apply, map_smul, hF_lin, Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul] }
      have hφ_surj : Function.Surjective φ := by
        intro e
        have hcomp0 : (Abelian.Ext.mk₀ (F.map (r.defl 0))).comp e (zero_add 1) = 0 :=
          Abelian.Ext.eq_zero_of_projective _
        obtain ⟨x, hx⟩ := Abelian.Ext.contravariant_sequence_exact₃ hFS0 (F.obj Y) e hcomp0
          (n₀ := 0) (zero_add 1)
        obtain ⟨gF, rfl⟩ := (Abelian.Ext.mk₀_bijective (F.obj (r.syz 1)) (F.obj Y)).surjective x
        obtain ⟨g, hg⟩ := (moritaFunctor_map_bijective (k := k) E hGen (r.syz 1) Y).2 gF
        dsimp only at hg
        refine ⟨(r.kerPrecompDEquiv Y 1).symm g, ?_⟩
        change hFS0.extClass.comp (Abelian.Ext.mk₀ (F.map (r.kerPrecompDEquiv Y 1
          ((r.kerPrecompDEquiv Y 1).symm g)))) (add_zero 1) = e
        rw [LinearEquiv.apply_symm_apply, hg]
        exact hx
      have hφ_ker : LinearMap.ker φ = r.coboundarySubmodule k Y 0 := by
        ext ⟨f, hf⟩
        rw [LinearMap.mem_ker]
        constructor
        · intro h0
          change hFS0.extClass.comp (Abelian.Ext.mk₀ (F.map (r.kerPrecompDEquiv Y 1 ⟨f, hf⟩)))
            (add_zero 1) = 0 at h0
          obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hFS0 (F.obj Y)
            (Abelian.Ext.mk₀ (F.map (r.kerPrecompDEquiv Y 1 ⟨f, hf⟩))) (add_zero 1) h0
          obtain ⟨hF, rfl⟩ := (Abelian.Ext.mk₀_bijective (F.obj (r.proj 0)) (F.obj Y)).surjective y
          obtain ⟨h, hh⟩ := (moritaFunctor_map_bijective (k := k) E hGen (r.proj 0) Y).2 hF
          dsimp only at hh
          have hEqF : F.map (r.infl 0 ≫ h) = F.map (r.kerPrecompDEquiv Y 1 ⟨f, hf⟩) := by
            apply (Abelian.Ext.mk₀_bijective _ _).injective
            rw [F.map_comp, ← Abelian.Ext.mk₀_comp_mk₀, hh]
            exact hy
          have hEq : r.infl 0 ≫ h = r.kerPrecompDEquiv Y 1 ⟨f, hf⟩ :=
            (moritaFunctor_map_bijective (k := k) E hGen _ _).1 hEqF
          refine ⟨h, Subtype.ext ?_⟩
          change r.d 0 ≫ h = f
          dsimp only [ExactProjResolution.d]
          rw [Category.assoc, hEq]
          exact congrArg Subtype.val ((r.kerPrecompDEquiv Y 1).symm_apply_apply ⟨f, hf⟩)
        · rintro ⟨h, hh⟩
          have hfh : r.defl 1 ≫ (r.infl 0 ≫ h) = f := by
            have := congrArg Subtype.val hh
            change r.d 0 ≫ h = f at this
            simpa only [ExactProjResolution.d, Category.assoc] using this
          have hke : r.kerPrecompDEquiv Y 1 ⟨f, hf⟩ = r.infl 0 ≫ h := by
            apply (r.kerPrecompDEquiv (k := k) Y 1).symm.injective
            rw [LinearEquiv.symm_apply_apply]
            exact Subtype.ext hfh.symm
          change hFS0.extClass.comp (Abelian.Ext.mk₀ (F.map (r.kerPrecompDEquiv Y 1 ⟨f, hf⟩)))
            (add_zero 1) = 0
          rw [hke, F.map_comp, ← Abelian.Ext.mk₀_comp_mk₀,
            ← Abelian.Ext.comp_assoc_of_second_deg_zero]
          have h0 : hFS0.extClass.comp (Abelian.Ext.mk₀ (F.map (r.infl 0))) (add_zero 1) = 0 :=
            hFS0.extClass_comp
          rw [h0, Abelian.Ext.zero_comp]
      let eQuot : (LinearMap.ker (r.precompD k Y 1) ⧸ r.coboundarySubmodule k Y 0) ≃ₗ[k]
          Abelian.Ext.{u} (F.obj (r.syz 0)) (F.obj Y) 1 :=
        (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
      let eCast : Abelian.Ext.{u} (F.obj (r.syz 0)) (F.obj Y) 1 ≃ₗ[k]
          Abelian.Ext.{u} (F.obj X) (F.obj Y) 1 :=
        { toFun := fun e => (Abelian.Ext.mk₀ eX.inv).comp e (zero_add 1)
          invFun := fun e => (Abelian.Ext.mk₀ eX.hom).comp e (zero_add 1)
          left_inv := fun e => by
            dsimp only
            rw [← Abelian.Ext.comp_assoc_of_first_deg_zero,
              Abelian.Ext.mk₀_comp_mk₀, eX.hom_inv_id, Abelian.Ext.mk₀_id_comp]
          right_inv := fun e => by
            dsimp only
            rw [← Abelian.Ext.comp_assoc_of_first_deg_zero,
              Abelian.Ext.mk₀_comp_mk₀, eX.inv_hom_id, Abelian.Ext.mk₀_id_comp]
          map_add' := fun _ _ => Abelian.Ext.comp_add _ _ _ _
          map_smul' := fun _ _ => Abelian.Ext.comp_smul _ _ _ _ }
      exact ⟨eQuot.trans eCast⟩
    | succ n =>
      -- Degree `n + 2`: shift `r` and use the connecting isomorphism `Ext^{n+1}(F(syz 1), FY) ≃ Ext^{n+2}(F(syz 0), FY)`.
      obtain ⟨eIH⟩ := ih (r.syz 1) r.shift
      let δ : Abelian.Ext.{u} (F.obj (r.syz 1)) (F.obj Y) (n + 1) →ₗ[k]
          Abelian.Ext.{u} (F.obj (r.syz 0)) (F.obj Y) (n + 2) :=
        { toFun := fun e => hFS0.extClass.comp e (by omega)
          map_add' := fun _ _ => Abelian.Ext.comp_add _ _ _ _
          map_smul' := fun _ _ => Abelian.Ext.comp_smul _ _ _ _ }
      have hδ_bij : Function.Bijective δ := by
        refine ⟨(injective_iff_map_eq_zero δ).mpr fun e he => ?_, fun e => ?_⟩
        · obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hFS0 (F.obj Y) e (by omega) he
          rw [Abelian.Ext.eq_zero_of_projective y, Abelian.Ext.comp_zero] at hy
          exact hy.symm
        · have h0 : (Abelian.Ext.mk₀ (F.map (r.defl 0))).comp e (zero_add (n + 2)) = 0 :=
            Abelian.Ext.eq_zero_of_projective _
          exact Abelian.Ext.contravariant_sequence_exact₃ hFS0 (F.obj Y) e h0 (n₀ := n + 1) (by omega)
      let eCast : Abelian.Ext.{u} (F.obj (r.syz 0)) (F.obj Y) (n + 2) ≃ₗ[k]
          Abelian.Ext.{u} (F.obj X) (F.obj Y) (n + 2) :=
        { toFun := fun e => (Abelian.Ext.mk₀ eX.inv).comp e (zero_add (n + 2))
          invFun := fun e => (Abelian.Ext.mk₀ eX.hom).comp e (zero_add (n + 2))
          left_inv := fun e => by
            dsimp only
            rw [← Abelian.Ext.comp_assoc_of_first_deg_zero,
              Abelian.Ext.mk₀_comp_mk₀, eX.hom_inv_id, Abelian.Ext.mk₀_id_comp]
          right_inv := fun e => by
            dsimp only
            rw [← Abelian.Ext.comp_assoc_of_first_deg_zero,
              Abelian.Ext.mk₀_comp_mk₀, eX.inv_hom_id, Abelian.Ext.mk₀_id_comp]
          map_add' := fun _ _ => Abelian.Ext.comp_add _ _ _ _
          map_smul' := fun _ _ => Abelian.Ext.comp_smul _ _ _ _ }
      exact ⟨(r.shiftExtCohomologyEquiv Y n).trans
        (eIH.trans ((LinearEquiv.ofBijective δ hδ_bij).trans eCast))⟩

/-- **Proposition 2.2 (1), Yoneda `Ext¹` comparison**: the Morita functor induces a `k`-linear
isomorphism from Yoneda `Ext¹_E(X, Y)` to derived `Abelian.Ext (ℙ X) (ℙ Y) 1`. -/
theorem moritaFunctor_ext1_equiv [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) (X Y : C) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    letI : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    letI : HasExt.{u} (RightMod (End P)) := hasExt_of_enoughProjectives _
    Nonempty ((exactStructureToTauCeti E).Ext1 X Y ≃ₗ[k]
      Abelian.Ext.{u} ((moritaFunctor k P).obj X) ((moritaFunctor k P).obj Y) 1) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  let : HasExt.{u} (RightMod (End P)) := hasExt_of_enoughProjectives _
  let F := moritaFunctor k P
  have hMor := moritaImage_isResolving_and_reflects (k := k) E hGen
  have hF_lin : F.Linear k :=
    { map_smul := fun {A B} f c => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u; apply MoritaHom.ext
        change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp] }
  let toExtFun : ∀ {A B : C}, (exactStructureToTauCeti E).Ext1 A B →
      Abelian.Ext.{u} (F.obj A) (F.obj B) 1 := fun {A B} =>
    TauCeti.ExactStructure.Ext1.lift
      (fun e => (moritaFunctor_exact (k := k) E hGen.1 e.shortComplex e.conflation).extClass)
      (fun e₁ e₂ h => by
        obtain ⟨φ, h₁, h₂⟩ := (e₁.rel_def e₂).mp h
        let ψ : e₁.shortComplex.map F ⟶ e₂.shortComplex.map F :=
          ⟨𝟙 (F.obj B), F.map φ, 𝟙 (F.obj A),
            by change 𝟙 (F.obj B) ≫ F.map e₂.f = F.map e₁.f ≫ F.map φ
               rw [← F.map_comp, h₁, Category.id_comp],
            by change F.map φ ≫ F.map e₂.g = F.map e₁.g ≫ 𝟙 (F.obj A)
               rw [← F.map_comp, h₂, Category.comp_id]⟩
        have hnat :=
          (moritaFunctor_exact (k := k) E hGen.1 e₁.shortComplex e₁.conflation).extClass_naturality
            (moritaFunctor_exact (k := k) E hGen.1 e₂.shortComplex e₂.conflation) ψ
        dsimp only [ψ] at hnat
        erw [Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp] at hnat
        exact hnat)
  have hPush : ∀ {Y' : C} (ξ : (exactStructureToTauCeti E).Ext1 X Y') (u : Y' ⟶ Y),
      toExtFun (ξ.pushout u) =
        (toExtFun ξ).comp (Abelian.Ext.mk₀ (F.map u)) (add_zero 1) := by
    intro Y' ξ u
    induction ξ using TauCeti.ExactStructure.Ext1.induction with
    | h e =>
      let ψ : e.shortComplex.map F ⟶ (e.pushout u).shortComplex.map F :=
        ⟨F.map u, F.map (e.pushoutInl u), 𝟙 (F.obj X),
          by change F.map u ≫ F.map (e.pushout u).f = F.map e.f ≫ F.map (e.pushoutInl u)
             rw [← F.map_comp, ← F.map_comp, e.f_pushoutInl u],
          by change F.map (e.pushoutInl u) ≫ F.map (e.pushout u).g = F.map e.g ≫ 𝟙 (F.obj X)
             rw [← F.map_comp, Category.comp_id]; exact congrArg F.map (e.pushoutInl_pushout_g u)⟩
      have hnat :=
        (moritaFunctor_exact (k := k) E hGen.1 e.shortComplex e.conflation).extClass_naturality
          (moritaFunctor_exact (k := k) E hGen.1 (e.pushout u).shortComplex (e.pushout u).conflation) ψ
      dsimp only [ψ] at hnat
      erw [Abelian.Ext.mk₀_id_comp] at hnat
      dsimp only [toExtFun]
      rw [TauCeti.ExactStructure.Ext1.pushout_mk, TauCeti.ExactStructure.Ext1.lift_mk,
        TauCeti.ExactStructure.Ext1.lift_mk]
      exact hnat.symm
  let mapExt1Lin : (exactStructureToTauCeti E).Ext1 X Y →ₗ[k]
      Abelian.Ext.{u} (F.obj X) (F.obj Y) 1 :=
    { toFun := toExtFun
      map_add' := fun ξ η => by
        obtain ⟨θ, rfl, rfl⟩ :=
          TauCeti.ExactStructure.Ext1.exists_pushout_fst_eq_and_pushout_snd_eq ξ η
        rw [← TauCeti.ExactStructure.Ext1.pushout_add, hPush, hPush, hPush,
          F.map_add, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
      map_smul' := fun c ξ => by
        rw [RingHom.id_apply, TauCeti.ExactStructure.Ext1.smul_eq_pushout, hPush,
          hF_lin.map_smul, F.map_id, Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul,
          Abelian.Ext.comp_mk₀_id] }
  have hBij : Function.Bijective mapExt1Lin := by
    have hFF := fun A B => moritaFunctor_map_bijective (k := k) E hGen A B
    refine ⟨fun ξ η hEq => ?_, fun α => ?_⟩
    · induction ξ using TauCeti.ExactStructure.Ext1.induction with
      | h e₁ =>
        induction η using TauCeti.ExactStructure.Ext1.induction with
        | h e₂ =>
          have h1 : (moritaFunctor_exact (k := k) E hGen.1 e₁.shortComplex e₁.conflation).extClass =
              (moritaFunctor_exact (k := k) E hGen.1 e₂.shortComplex e₂.conflation).extClass := by
            simpa [mapExt1Lin, toExtFun] using hEq
          obtain ⟨ψ, hψ₁, hψ₃⟩ :=
            ((moritaFunctor_exact (k := k) E hGen.1 e₁.shortComplex e₁.conflation).exists_hom_iff_extClass_comp_eq
              (moritaFunctor_exact (k := k) E hGen.1 e₂.shortComplex e₂.conflation)
              (𝟙 (F.obj Y)) (𝟙 (F.obj X))).mpr (by
                erw [Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]; exact h1)
          obtain ⟨φ, hφ⟩ := (hFF e₁.obj e₂.obj).2 ψ.τ₂
          dsimp only at hφ
          rw [TauCeti.ExactStructure.Ext1.mk_eq_mk_iff, e₁.rel_def e₂]
          refine ⟨φ, (hFF Y e₂.obj).1 ?_, (hFF e₁.obj X).1 ?_⟩
          · dsimp only
            rw [F.map_comp, hφ]
            have hc := ψ.comm₁₂
            change ψ.τ₁ ≫ F.map e₂.f = F.map e₁.f ≫ ψ.τ₂ at hc
            rw [hψ₁] at hc
            erw [Category.id_comp] at hc
            exact hc.symm
          · dsimp only
            rw [F.map_comp, hφ]
            have hc := ψ.comm₂₃
            change ψ.τ₂ ≫ F.map e₂.g = F.map e₁.g ≫ ψ.τ₃ at hc
            rw [hψ₃] at hc
            rw [Category.comp_id] at hc
            exact hc
    · obtain ⟨P_X⟩ := EnoughProjectives.presentation (F.obj X)
      have : Nonempty (CategoryTheory.ProjectivePresentation (F.obj X)) := ⟨P_X⟩
      obtain ⟨ξAb, hξAb⟩ := TauCeti.ExactStructure.Ext1.toExt_surjective (F.obj X) (F.obj Y) α
      induction ξAb using TauCeti.ExactStructure.Ext1.induction with
      | h eAb =>
        have hSE : eAb.shortComplex.ShortExact :=
          (TauCeti.ExactStructure.abelian_conflation _).mp eAb.conflation
        have hMid : MoritaImage P eAb.obj :=
          hMor.1.1.2.2.1.prop_X₂_of_shortExact hSE
            (moritaFunctor_mem_moritaImage (k := k) P Y)
            (moritaFunctor_mem_moritaImage (k := k) P X)
        obtain ⟨M, ⟨eM⟩⟩ := (moritaImage_iff (k := k) P eAb.obj).mp hMid
        obtain ⟨i, hi⟩ := (hFF Y M).2 (eAb.f ≫ eM.hom)
        obtain ⟨p, hp⟩ := (hFF M X).2 (eM.inv ≫ eAb.g)
        dsimp only at hi hp
        have hip : i ≫ p = 0 := (hFF Y X).1 (by
          dsimp only
          rw [F.map_comp, F.map_zero, hi, hp, Category.assoc, Iso.hom_inv_id_assoc, eAb.zero])
        have hConf : E.Conflation (ShortComplex.mk i p hip) := by
          rw [hMor.2]
          let eS : eAb.shortComplex ≅ (ShortComplex.mk i p hip).map F :=
            ShortComplex.isoMk (Iso.refl _) eM (Iso.refl _)
              (by change 𝟙 _ ≫ F.map i = eAb.f ≫ eM.hom; rw [hi, Category.id_comp])
              (by change eM.hom ≫ F.map p = eAb.g ≫ 𝟙 _; rw [hp, Iso.hom_inv_id_assoc, Category.comp_id])
          exact ShortComplex.shortExact_of_iso eS hSE
        refine ⟨TauCeti.ExactStructure.Ext1.mk ⟨M, i, p, hip, hConf⟩, ?_⟩
        rw [← hξAb, TauCeti.ExactStructure.Ext1.toExt_mk]
        dsimp only [mapExt1Lin, toExtFun, LinearMap.coe_mk, AddHom.coe_mk]
        rw [TauCeti.ExactStructure.Ext1.lift_mk]
        let ψ : eAb.shortComplex ⟶ (ShortComplex.mk i p hip).map F :=
          ⟨𝟙 (F.obj Y), eM.hom, 𝟙 (F.obj X),
            by change 𝟙 _ ≫ F.map i = eAb.f ≫ eM.hom; rw [hi, Category.id_comp],
            by change eM.hom ≫ F.map p = eAb.g ≫ 𝟙 _; rw [hp, Iso.hom_inv_id_assoc, Category.comp_id]⟩
        have hnat := hSE.extClass_naturality
          (moritaFunctor_exact (k := k) E hGen.1 (ShortComplex.mk i p hip) hConf) ψ
        dsimp only [ψ] at hnat
        erw [Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp] at hnat
        exact hnat.symm
  exact ⟨LinearEquiv.ofBijective mapExt1Lin hBij⟩

/-- Isomorphism classes of simple right `Λ`-modules (over an arbitrary field `k`, without
splitness). -/
abbrev SimpleClasses (Λ : Type u) [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ] : Type u :=
  { c : IsoClass (RightMod Λ) // ∃ S : RightMod Λ, isoClassOf S = c ∧ Simple S }

/-- **Proposition 2.2 (3), unsplit projective–simple bijection**: for any finite-dimensional
`k`-algebra `Λ` (without assuming splitness), `Q ↦ topObj Q` and `S ↦ projCover S` induce a
bijection `SubcatIndClasses (isRightProj Λ) ≃ SimpleClasses Λ`. -/
noncomputable def indecProj_equiv_simpleClasses {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ] :
    SubcatIndClasses (isRightProj Λ) ≃ SimpleClasses Λ := by
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  -- Helper: `Simple M` iff `IsSimpleModule Λᵐᵒᵖ M.obj`.
  have hSimple_iff : ∀ M : RightMod Λ, Simple M ↔ IsSimpleModule Λᵐᵒᵖ M.obj := fun M => by
    constructor
    · intro hM
      have hNt : Nontrivial (Submodule Λᵐᵒᵖ M.obj) := ⟨⟨⊥, ⊤, fun hEq => by
        have hZ : IsZero M := by
          rw [IsZero.iff_id_eq_zero]; ext x
          have hx : x ∈ (⊤ : Submodule Λᵐᵒᵖ M.obj) := trivial
          rw [← hEq, Submodule.mem_bot] at hx; exact hx
        exact Simple.not_isZero M hZ⟩⟩
      have : IsSimpleOrder (Submodule Λᵐᵒᵖ M.obj) := IsSimpleOrder.mk (α := Submodule Λᵐᵒᵖ M.obj) fun N => by
        have : Module.Finite Λᵐᵒᵖ N := finite_submodule N
        let iN : FGModuleCat.of Λᵐᵒᵖ N ⟶ M := FGModuleCat.ofHom N.subtype
        have : Mono iN := ConcreteCategory.mono_of_injective iN Subtype.val_injective
        by_cases h0 : iN = 0
        · left; ext x; constructor
          · intro hx
            exact congrArg (fun φ : FGModuleCat.of Λᵐᵒᵖ N ⟶ M => φ.hom.hom ⟨x, hx⟩) h0
          · intro hx; rw [(Submodule.mem_bot Λᵐᵒᵖ).mp hx]; exact N.zero_mem
        · right
          have : IsIso iN := (hM.mono_isIso_iff_nonzero iN).mpr h0
          have hsurj : Function.Surjective iN.hom.hom := surjective_of_epi_fg iN
          ext x; constructor
          · intro _; trivial
          · intro _; obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj x; exact hyx ▸ hy
      exact ⟨⟩
    · intro hM
      refine ⟨fun {Z} f _ => ⟨fun hf_iso hf0 => ?_, fun hf0 => ?_⟩⟩
      · have hZ : IsZero Z := by
          rw [IsZero.iff_id_eq_zero]
          apply (cancel_mono f).mp; rw [hf0, Limits.comp_zero, Limits.zero_comp]
        have hM0 : IsZero M := hZ.of_iso (asIso f).symm
        have hbot : (⊥ : Submodule Λᵐᵒᵖ M.obj) = ⊤ := by
          ext x; constructor
          · intro _; trivial
          · intro _
            exact congrArg (fun φ : M ⟶ M => φ.hom.hom x) (hM0.eq_of_src (𝟙 M) 0)
        exact bot_ne_top hbot
      · rcases eq_bot_or_eq_top (LinearMap.range f.hom.hom) with hbot | htop
        · exfalso; apply hf0; ext z
          have hz : f.hom.hom z ∈ LinearMap.range f.hom.hom := ⟨z, rfl⟩
          rw [hbot, Submodule.mem_bot] at hz; exact hz
        · have : Epi f := ConcreteCategory.epi_of_surjective f (LinearMap.range_eq_top.mp htop)
          exact isIso_of_mono_of_epi f
  -- Map `c : SubcatIndClasses (isRightProj Λ)` to `isoClassOf (topObj Q)` where `Q` represents `c`.
  have hTopSimple : ∀ (Q : RightMod Λ), isRightProj Λ Q → Statement.IsIndecomposable Q →
      Simple (topObj Q) := fun Q hQ hInd => by
    have : Projective Q := hQ
    have hInd' : CategoryTheory.Indecomposable Q := (isIndecomposable_iff_indecomposable Q).mp hInd
    exact (hSimple_iff (topObj Q)).mpr (isSimpleModule_top_of_indecProj hInd')
  let toFun : SubcatIndClasses (isRightProj Λ) → SimpleClasses Λ := fun c =>
    let Q := c.2.choose
    ⟨isoClassOf (topObj Q), ⟨topObj Q, rfl, hTopSimple Q c.2.choose_spec.2.1 c.2.choose_spec.2.2⟩⟩
  have htoFun_mk : ∀ (Q : RightMod Λ) (hQ : isRightProj Λ Q) (hInd : Statement.IsIndecomposable Q),
      (toFun ⟨isoClassOf Q, ⟨Q, rfl, hQ, hInd⟩⟩).1 = isoClassOf (topObj Q) := by
    intro Q hQ hInd
    let c : SubcatIndClasses (isRightProj Λ) := ⟨isoClassOf Q, ⟨Q, rfl, hQ, hInd⟩⟩
    obtain ⟨eQ⟩ := isoClassOf_eq_iff.mp c.2.choose_spec.1.symm
    exact isoClassOf_eq_iff.mpr ⟨{
      hom := topMap eQ.hom, inv := topMap eQ.inv,
      hom_inv_id := (cancel_epi (topProj c.2.choose)).mp (by
        rw [← Category.assoc, topProj_comp_topMap, Category.assoc, topProj_comp_topMap,
          ← Category.assoc, eQ.hom_inv_id, Category.id_comp, Category.comp_id]),
      inv_hom_id := (cancel_epi (topProj Q)).mp (by
        rw [← Category.assoc, topProj_comp_topMap, Category.assoc, topProj_comp_topMap,
          ← Category.assoc, eQ.inv_hom_id, Category.id_comp, Category.comp_id]) }⟩
  -- Inverse: map simple `S` to its projective cover `P_S` (which is indecomposable projective!).
  have hCoverInd : ∀ (S : RightMod Λ), Simple S →
      ∃ (Q : RightMod Λ) (p : Q ⟶ S),
        isRightProj Λ Q ∧ Statement.IsIndecomposable Q ∧ Epi p ∧
        LinearMap.ker p.hom.hom ≤ moduleRad Q ∧ IsIso (topMap p) := by
    intro S hS
    obtain ⟨Q, p, hQproj, hpepi, hker, htopIso⟩ := exists_projectiveCover_fg S
    have htopQ_iso : topObj Q ≅ S := by
      have hradS : moduleRad S = ⊥ := by
        have hSsimp : IsSimpleModule Λᵐᵒᵖ S.obj := (hSimple_iff S).mp hS
        rcases eq_bot_or_eq_top (moduleRad S) with hbot | htop
        · exact hbot
        · exfalso
          exact (moduleRad_lt_top (hM := Simple.not_isZero S)).ne htop
      let eS : S ≅ topObj S :=
        { hom := topProj S
          inv := FGModuleCat.ofHom (Submodule.liftQ (moduleRad S) LinearMap.id
            (by rw [hradS]; exact bot_le))
          hom_inv_id := by ext x; rfl
          inv_hom_id := (cancel_epi (topProj S)).mp (by ext x; rfl) }
      exact asIso (topMap p) ≪≫ eS.symm
    have hQind : Statement.IsIndecomposable Q := by
      refine ⟨fun hQ0 => Simple.not_isZero S (IsZero.of_iso ?_ htopQ_iso.symm), fun A B ⟨eAB⟩ => ?_⟩
      · rw [IsZero.iff_id_eq_zero]
        apply (cancel_epi (topProj Q)).mp
        rw [Limits.comp_zero, Category.comp_id, ← Category.id_comp (topProj Q),
          hQ0.eq_of_src (𝟙 Q) 0, Limits.zero_comp]
      · -- `topObj Q ≅ topObj A ⊞ topObj B`; since `topObj Q ≅ S` is simple, one of `topObj A, topObj B` is zero!
        let eTop : topObj Q ≅ topObj A ⊞ topObj B :=
          { hom := biprod.lift (topMap (eAB.hom ≫ biprod.fst)) (topMap (eAB.hom ≫ biprod.snd))
            inv := biprod.desc (topMap (biprod.inl ≫ eAB.inv)) (topMap (biprod.inr ≫ eAB.inv))
            hom_inv_id := (cancel_epi (topProj Q)).mp (by
              rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add,
                ← Category.assoc, ← Category.assoc,
                topProj_comp_topMap, Category.assoc (eAB.hom ≫ biprod.fst), topProj_comp_topMap,
                topProj_comp_topMap, Category.assoc (eAB.hom ≫ biprod.snd), topProj_comp_topMap]
              have htot : (eAB.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eAB.inv) +
                  (eAB.hom ≫ biprod.snd) ≫ (biprod.inr ≫ eAB.inv) = 𝟙 Q := by
                calc (eAB.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eAB.inv) +
                      (eAB.hom ≫ biprod.snd) ≫ (biprod.inr ≫ eAB.inv)
                    = eAB.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ eAB.inv := by
                        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
                  _ = 𝟙 Q := by rw [biprod.total, Category.id_comp, eAB.hom_inv_id]
              calc (eAB.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eAB.inv) ≫ topProj Q +
                    (eAB.hom ≫ biprod.snd) ≫ (biprod.inr ≫ eAB.inv) ≫ topProj Q
                  = ((eAB.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eAB.inv) +
                      (eAB.hom ≫ biprod.snd) ≫ (biprod.inr ≫ eAB.inv)) ≫ topProj Q := by
                        simp only [Preadditive.add_comp, Category.assoc]
                _ = topProj Q := by rw [htot, Category.id_comp])
            inv_hom_id := by
              apply biprod.hom_ext'
              · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
                · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                  apply (cancel_epi (topProj A)).mp
                  rw [Category.comp_id, ← Category.assoc, topProj_comp_topMap, Category.assoc,
                    topProj_comp_topMap, ← Category.assoc, Category.assoc biprod.inl,
                    eAB.inv_hom_id_assoc, biprod.inl_fst, Category.id_comp]
                · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                  apply (cancel_epi (topProj A)).mp
                  rw [Limits.comp_zero, ← Category.assoc, topProj_comp_topMap, Category.assoc,
                    topProj_comp_topMap, ← Category.assoc, Category.assoc biprod.inl,
                    eAB.inv_hom_id_assoc, biprod.inl_snd, Limits.zero_comp]
              · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
                · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                  apply (cancel_epi (topProj B)).mp
                  rw [Limits.comp_zero, ← Category.assoc, topProj_comp_topMap, Category.assoc,
                    topProj_comp_topMap, ← Category.assoc, Category.assoc biprod.inr,
                    eAB.inv_hom_id_assoc, biprod.inr_fst, Limits.zero_comp]
                · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                  apply (cancel_epi (topProj B)).mp
                  rw [Category.comp_id, ← Category.assoc, topProj_comp_topMap, Category.assoc,
                    topProj_comp_topMap, ← Category.assoc, Category.assoc biprod.inr,
                    eAB.inv_hom_id_assoc, biprod.inr_snd, Category.id_comp] }
        have hIndS : CategoryTheory.Indecomposable (topObj Q) := by
          refine ⟨fun h0 => Simple.not_isZero S (h0.of_iso htopQ_iso.symm), fun U V eUV => ?_⟩
          have hTopS : Simple (topObj Q) := Simple.of_iso htopQ_iso
          let ιU : U ⟶ topObj Q := biprod.inl ≫ eUV.inv
          have : Mono ιU := mono_comp _ _
          by_cases hιU : ιU = 0
          · left
            have : IsZero U := by
              rw [IsZero.iff_id_eq_zero]; apply (cancel_mono ιU).mp
              rw [hιU, Limits.comp_zero, Limits.zero_comp]
            exact this
          · right
            have : IsIso ιU := (hTopS.mono_isIso_iff_nonzero ιU).mpr hιU
            have hEpiInl : Epi (biprod.inl : U ⟶ U ⊞ V) := by
              have : Epi (biprod.inl ≫ eUV.inv) := inferInstanceAs (Epi ιU)
              exact ⟨fun {W} g₁ g₂ hg => (cancel_mono (𝟙 W)).mp (by
                rw [Category.comp_id, Category.comp_id]
                have h1 : (biprod.inl ≫ eUV.inv) ≫ (eUV.hom ≫ g₁) =
                    (biprod.inl ≫ eUV.inv) ≫ (eUV.hom ≫ g₂) := by
                  simp only [Category.assoc, Iso.inv_hom_id_assoc, hg]
                have h2 := (cancel_epi (biprod.inl ≫ eUV.inv)).mp h1
                have h3 := congrArg (eUV.inv ≫ ·) h2
                simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h3)⟩
            have hsnd0 : (biprod.snd : U ⊞ V ⟶ V) = 0 :=
              (cancel_epi (biprod.inl : U ⟶ U ⊞ V)).mp (by rw [biprod.inl_snd, Limits.comp_zero])
            rw [IsZero.iff_id_eq_zero, ← biprod.inr_snd, hsnd0, Limits.comp_zero]
        rcases hIndS.2 (topObj A) (topObj B) eTop with hA0 | hB0
        · left
          by_contra hAne
          have hlt := moduleRad_lt_top (hM := hAne)
          apply hlt.ne; rw [eq_top_iff]; intro x _
          have hx0 : (Submodule.Quotient.mk x : (topObj A).obj) = 0 :=
            congrArg (fun φ : topObj A ⟶ topObj A => φ.hom.hom (Submodule.Quotient.mk x))
              (hA0.eq_of_src (𝟙 _) 0)
          exact (Submodule.Quotient.mk_eq_zero (moduleRad A)).mp hx0
        · right
          by_contra hBne
          have hlt := moduleRad_lt_top (hM := hBne)
          apply hlt.ne; rw [eq_top_iff]; intro x _
          have hx0 : (Submodule.Quotient.mk x : (topObj B).obj) = 0 :=
            congrArg (fun φ : topObj B ⟶ topObj B => φ.hom.hom (Submodule.Quotient.mk x))
              (hB0.eq_of_src (𝟙 _) 0)
          exact (Submodule.Quotient.mk_eq_zero (moduleRad B)).mp hx0
    exact ⟨Q, p, hQproj, hQind, hpepi, hker, htopIso⟩
  let invFun : SimpleClasses Λ → SubcatIndClasses (isRightProj Λ) := fun c =>
    let S := c.2.choose
    let hCov := hCoverInd S c.2.choose_spec.2
    ⟨isoClassOf hCov.choose, ⟨hCov.choose, rfl, hCov.choose_spec.choose_spec.1,
      hCov.choose_spec.choose_spec.2.1⟩⟩
  -- Helper: two indecomposable projectives with isomorphic tops are isomorphic!
  have hProj_iso_of_top_iso : ∀ {Q₁ Q₂ : RightMod Λ},
      isRightProj Λ Q₁ → Statement.IsIndecomposable Q₁ →
      isRightProj Λ Q₂ → Statement.IsIndecomposable Q₂ →
      Nonempty (topObj Q₁ ≅ topObj Q₂) → Nonempty (Q₁ ≅ Q₂) := by
    intro Q₁ Q₂ hQ₁ hInd₁ hQ₂ hInd₂ ⟨eT⟩
    have : Projective Q₁ := hQ₁
    have : Projective Q₂ := hQ₂
    have hInd₁' : CategoryTheory.Indecomposable Q₁ := (isIndecomposable_iff_indecomposable Q₁).mp hInd₁
    have hInd₂' : CategoryTheory.Indecomposable Q₂ := (isIndecomposable_iff_indecomposable Q₂).mp hInd₂
    let f : Q₁ ⟶ Q₂ := Projective.factorThru (topProj Q₁ ≫ eT.hom) (topProj Q₂)
    have hf : f ≫ topProj Q₂ = topProj Q₁ ≫ eT.hom := Projective.factorThru_comp _ _
    have hnot : ¬ LinearMap.range f.hom.hom ≤ moduleRad Q₂ := by
      intro hle
      have h0 : f ≫ topProj Q₂ = 0 := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero (moduleRad Q₂)).mpr (hle ⟨x, rfl⟩)
      rw [hf] at h0
      have htop0 : topProj Q₁ = 0 := (cancel_mono eT.hom).mp (by rw [h0, Limits.zero_comp])
      have hZ : IsZero (topObj Q₁) := by
        rw [IsZero.iff_id_eq_zero]; apply (cancel_epi (topProj Q₁)).mp
        rw [htop0, Limits.zero_comp, Limits.comp_zero]
      have : Simple (topObj Q₁) := hTopSimple Q₁ hQ₁ hInd₁
      exact Simple.not_isZero (topObj Q₁) hZ
    rcases range_le_rad_or_isSplitEpi_of_indecProj hInd₂' f with hle | ⟨s, hs⟩
    · exact absurd hle hnot
    · -- `f` is split epi, so `Q₁ ≅ Q₂ ⊞ ker f`, hence `ker f = 0` since `Q₁` is indecomposable!
      have : Epi f := ⟨fun {W} g₁ g₂ hg => by
        have := congrArg (s ≫ ·) hg
        simpa only [← Category.assoc, hs, Category.id_comp] using this⟩
      have hKS := TauCeti.kernelSequence_shortExact f
      let sp := ShortComplex.Splitting.ofExactOfSection _ hKS.exact s hs hKS.mono_f
      let r0 : Q₁ ⟶ kernel f := sp.r
      let eBip : Q₁ ≅ kernel f ⊞ Q₂ :=
        { hom := biprod.lift r0 f
          inv := biprod.desc (kernel.ι f) s
          hom_inv_id := by
            rw [biprod.lift_desc]
            exact sp.id
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]; exact sp.f_r
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]; exact kernel.condition f
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]; exact sp.s_r
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]; exact sp.s_g }
      rcases hInd₁.2 (kernel f) Q₂ ⟨eBip⟩ with hK0 | hQ₂0
      · have : Mono f := ⟨fun {W} g₁ g₂ hg => by
          have hsub : (g₁ - g₂) ≫ f = 0 := by rw [Preadditive.sub_comp, hg, sub_self]
          have hlift := kernel.lift_ι f (g₁ - g₂) hsub
          rw [hK0.eq_of_src (kernel.ι f) 0, Limits.comp_zero] at hlift
          exact sub_eq_zero.mp hlift.symm⟩
        have : IsIso f := isIso_of_mono_of_epi f
        exact ⟨asIso f⟩
      · exact absurd hQ₂0 hInd₂.1
  refine {
    toFun := toFun
    invFun := invFun
    left_inv := fun c => by
      apply Subtype.ext
      let Q := c.2.choose
      have hQc : isoClassOf Q = c.1 := c.2.choose_spec.1.symm
      have hQproj : isRightProj Λ Q := c.2.choose_spec.2.1
      have hQind : Statement.IsIndecomposable Q := c.2.choose_spec.2.2
      let tc := toFun c
      let S := tc.2.choose
      have hStc : isoClassOf S = isoClassOf (topObj Q) := tc.2.choose_spec.1
      obtain ⟨eSQ⟩ := isoClassOf_eq_iff.mp hStc
      let hCov := hCoverInd S tc.2.choose_spec.2
      let Q' := hCov.choose
      let p' := hCov.choose_spec.choose
      have hQ'proj : isRightProj Λ Q' := hCov.choose_spec.choose_spec.1
      have hQ'ind : Statement.IsIndecomposable Q' := hCov.choose_spec.choose_spec.2.1
      have : IsIso (topMap p') := hCov.choose_spec.choose_spec.2.2.2.2
      have hS_simp : Simple S := tc.2.choose_spec.2
      have hradS : moduleRad S = ⊥ := by
        have : IsSimpleModule Λᵐᵒᵖ S.obj := (hSimple_iff S).mp hS_simp
        rcases eq_bot_or_eq_top (moduleRad S) with hbot | htop
        · exact hbot
        · exact absurd htop (moduleRad_lt_top (hM := Simple.not_isZero S)).ne
      let eS : S ≅ topObj S :=
        { hom := topProj S
          inv := FGModuleCat.ofHom (Submodule.liftQ (moduleRad S) LinearMap.id
            (by rw [hradS]; exact bot_le))
          hom_inv_id := by ext x; rfl
          inv_hom_id := (cancel_epi (topProj S)).mp (by ext x; rfl) }
      have hTopIso : Nonempty (topObj Q' ≅ topObj Q) :=
        ⟨asIso (topMap p') ≪≫ eS.symm ≪≫ eSQ⟩
      obtain ⟨eQQ'⟩ := hProj_iso_of_top_iso hQ'proj hQ'ind hQproj hQind hTopIso
      change isoClassOf Q' = c.1
      exact (isoClassOf_eq_iff.mpr ⟨eQQ'⟩).trans hQc
    right_inv := fun c => by
      apply Subtype.ext
      let S := c.2.choose
      have hSc : isoClassOf S = c.1 := c.2.choose_spec.1
      have hSsimp : Simple S := c.2.choose_spec.2
      let hCov := hCoverInd S hSsimp
      let Q := hCov.choose
      let p := hCov.choose_spec.choose
      have hQproj : isRightProj Λ Q := hCov.choose_spec.choose_spec.1
      have hQind : Statement.IsIndecomposable Q := hCov.choose_spec.choose_spec.2.1
      have : IsIso (topMap p) := hCov.choose_spec.choose_spec.2.2.2.2
      have hradS : moduleRad S = ⊥ := by
        have : IsSimpleModule Λᵐᵒᵖ S.obj := (hSimple_iff S).mp hSsimp
        rcases eq_bot_or_eq_top (moduleRad S) with hbot | htop
        · exact hbot
        · exact absurd htop (moduleRad_lt_top (hM := Simple.not_isZero S)).ne
      let eS : S ≅ topObj S :=
        { hom := topProj S
          inv := FGModuleCat.ofHom (Submodule.liftQ (moduleRad S) LinearMap.id
            (by rw [hradS]; exact bot_le))
          hom_inv_id := by ext x; rfl
          inv_hom_id := (cancel_epi (topProj S)).mp (by ext x; rfl) }
      change (toFun ⟨isoClassOf Q, ⟨Q, rfl, hQproj, hQind⟩⟩).1 = c.1
      rw [htoFun_mk Q hQproj hQind]
      exact (isoClassOf_eq_iff.mpr ⟨asIso (topMap p) ≪≫ eS.symm⟩).trans hSc }

/-- **Proposition 2.2 (3), full arbitrary-field count equality**: over any field `k` (without
splitness), `|P| = |Λ| = # simples(mod Λ)` and all three sets of isomorphism classes are finite. -/
theorem morita_proj_simple_card_eq [EssentiallySmall.{u} C] [IsIdempotentComplete C]
    (E : Statement.ExactStructure C) {P : C} (hGen : IsProjectiveGenerator E P) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    letI : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    Finite (IndClasses E.IsProjective) ∧
    Finite (SubcatIndClasses (isRightProj (End P))) ∧
    Finite (SimpleClasses (End P)) ∧
    Nat.card (IndClasses E.IsProjective) = Nat.card (SubcatIndClasses (isRightProj (End P))) ∧
    Nat.card (SubcatIndClasses (isRightProj (End P))) = Nat.card (SimpleClasses (End P)) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  have : IsArtinianRing (End P)ᵐᵒᵖ := IsArtinianRing.of_finite k (End P)ᵐᵒᵖ
  let hMor := moritaImage_isResolving_and_reflects (k := k) E hGen
  have : (MoritaImage P).IsClosedUnderIsomorphisms := hMor.1.1.1
  have : (MoritaImage P).ContainsZero := hMor.1.1.2.1
  have : (MoritaImage P).IsStableUnderRetracts := hMor.1.1.2.2.2
  have : (MoritaImage P).IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff (MoritaImage P)).mpr hMor.1.1.2.2.1).isClosedUnderBinaryProducts
  let eqv := moritaEquiv (k := k) E hGen
  have : eqv.functor.Additive := moritaEquiv_functor_additive E hGen
  let e1 : IndClasses E.IsProjective ≃ SubcatIndClasses (IsSubcatProjective (MoritaImage P)) :=
    indClassesEquivOfEquiv eqv (fun _ hM => hM.1) isSubcatProjective_closedUnderIso
      (isProjective_iff_of_exactEquiv eqv hMor.2)
  have hSubProjEq : IsSubcatProjective (MoritaImage P) = isRightProj (End P) :=
    isSubcatProjective_eq_isRightProj_of_isResolving hMor.1
  let e2 : SubcatIndClasses (IsSubcatProjective (MoritaImage P)) ≃
      SubcatIndClasses (isRightProj (End P)) :=
    Equiv.subtypeEquivRight (fun c => by rw [hSubProjEq])
  let e3 : SubcatIndClasses (isRightProj (End P)) ≃ SimpleClasses (End P) :=
    indecProj_equiv_simpleClasses (k := k) (Λ := End P)
  -- Finiteness of `SubcatIndClasses (isRightProj (End P))` via Krull–Schmidt decomposition of `Λ_Λ`!
  let ΛMod : RightMod (End P) := FGModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ
  have hProjEq : isRightProj (End P) = InAdd ΛMod := by
    ext Q; constructor
    · intro hQ
      have : Projective Q := hQ
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := (End P)ᵐᵒᵖ) (M := Q.obj)
      let n := s.card
      let eIdx : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let surj : (Fin n → (End P)ᵐᵒᵖ) →ₗ[(End P)ᵐᵒᵖ] Q.obj :=
        { toFun := fun v => ∑ i : Fin n, v i • (eIdx i).1
          map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
      have hsurj : Function.Surjective surj := by
        intro x
        have hx : x ∈ Submodule.span (End P)ᵐᵒᵖ (s : Set Q.obj) := by rw [hs]; trivial
        rw [Finsupp.mem_span_iff_linearCombination] at hx
        obtain ⟨c, rfl⟩ := hx
        refine ⟨fun i => c (eIdx i), ?_⟩
        change ∑ i : Fin n, c (eIdx i) • (eIdx i).1 = c.sum (fun x a => a • x.1)
        rw [Finsupp.sum_fintype c (fun x a => a • x.1) (fun _ => zero_smul _ _)]
        exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
      let p0 : FGModuleCat.of (End P)ᵐᵒᵖ (Fin n → (End P)ᵐᵒᵖ) ⟶ Q := FGModuleCat.ofHom surj
      have : Epi p0 := ConcreteCategory.epi_of_surjective p0 hsurj
      have hFinIso : ∀ m : ℕ, Nonempty (finPower ΛMod m ≅
          FGModuleCat.of (End P)ᵐᵒᵖ (Fin m → (End P)ᵐᵒᵖ)) := by
        intro m
        induction m with
        | zero =>
          exact ⟨(isZero_zero _).iso (by
            rw [IsZero.iff_id_eq_zero]; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
            funext i; exact Fin.elim0 i)⟩
        | succ m ih =>
          obtain ⟨em⟩ := ih
          let eStep : FGModuleCat.of (End P)ᵐᵒᵖ (Fin m → (End P)ᵐᵒᵖ) ⊞ ΛMod ≅
              FGModuleCat.of (End P)ᵐᵒᵖ (Fin (m + 1) → (End P)ᵐᵒᵖ) :=
            { hom := biprod.desc
                (FGModuleCat.ofHom
                  { toFun := fun v i => Fin.lastCases 0 v i
                    map_add' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
                    map_smul' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i })
                (FGModuleCat.ofHom
                  { toFun := fun a i => Fin.lastCases a (fun _ => 0) i
                    map_add' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
                    map_smul' := fun _ _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i })
              inv := biprod.lift
                (FGModuleCat.ofHom
                  { toFun := fun v j => v j.castSucc
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl })
                (FGModuleCat.ofHom
                  { toFun := fun v => v (Fin.last m)
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl })
              hom_inv_id := by
                apply biprod.hom_ext'
                · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
                  · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j; simp
                  · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; simp
                · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
                  · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a; funext j; simp; rfl
                  · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a; simp
              inv_hom_id := by
                rw [biprod.lift_desc]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; funext i
                refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
            }
          exact ⟨biprod.mapIso em (Iso.refl ΛMod) ≪≫ eStep⟩
      obtain ⟨eF⟩ := hFinIso n
      let p : finPower ΛMod n ⟶ Q := eF.hom ≫ p0
      have : Epi p := epi_comp _ _
      let retQ : Retract Q (finPower ΛMod n) :=
        { i := Projective.factorThru (𝟙 Q) p
          r := p
          retract := Projective.factorThru_comp (𝟙 Q) p }
      exact ⟨n, ⟨retQ⟩⟩
    · rintro ⟨n, ⟨r⟩⟩
      have hPow : ∀ m : ℕ, Projective (finPower ΛMod m) := by
        intro m
        induction m with
        | zero => exact Projective.mk fun f e _ => ⟨0, (isZero_zero _).eq_of_src _ _⟩
        | succ m ih =>
          have : Projective (finPower ΛMod m) := ih
          have : Projective ΛMod := FGModuleCat.projective_of_moduleProjective (R := (End P)ᵐᵒᵖ) ΛMod
          exact Projective.mk fun f e _ =>
            let f' : finPower ΛMod m ⊞ ΛMod ⟶ _ := f
            ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ f') e)
              (Projective.factorThru (biprod.inr ≫ f') e), by
              change biprod.desc _ _ ≫ e = f'
              apply biprod.hom_ext'
              · rw [biprod.inl_desc_assoc, Projective.factorThru_comp]
              · rw [biprod.inr_desc_assoc, Projective.factorThru_comp]⟩
      have : Projective (finPower ΛMod n) := hPow n
      exact Projective.mk fun {A B} f e _ =>
        ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by
          rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, r.retract, Category.id_comp]⟩
  let Ndata := buildInAddSplitK0Data (k := k) ΛMod
  have hFinΛ : Finite (SubcatIndClasses (isRightProj (End P))) := by
    rw [hProjEq]
    exact Ndata.finInd
  have hFinE : Finite (IndClasses E.IsProjective) := Finite.of_equiv _ (e1.trans e2).symm
  have hFinS : Finite (SimpleClasses (End P)) := Finite.of_equiv _ e3
  exact ⟨hFinE, hFinΛ, hFinS, Nat.card_congr (e1.trans e2), Nat.card_congr e3⟩

end MoritaExtAndCounts

end ExactCategoriesProjectiveInjective.Exact
