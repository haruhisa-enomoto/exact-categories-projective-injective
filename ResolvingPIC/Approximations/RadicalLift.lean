module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.HopkinsLevitzki
public import ResolvingPIC.Approximations.AppCategory
public import ResolvingPIC.Approximations.RadicalCriteria
public import ResolvingPIC.Modules.RadicalAndCover
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

/-!
# Lemma 3.5 and Theorem 3.2: Lifting exact functors along full `Ext¹`-bijective exact functors

This file proves:
1. **Lemma 3.5** (`adjoin_proj`): Extending an exact `k`-linear lift on
   `𝒟 = annPowRadProp A (m - 1)` to `𝒞 = add(𝒟 ∪ proj A)` so that radical sequences of
   indecomposable projectives map to conflations.
2. **Theorem 3.2** (`exists_exact_lift`): Over a split finite-dimensional `k`-algebra `A`, any
   exact `k`-linear functor `Ψ : FGModuleCat A ⥤ ℬ` lifts along a full, exact, `k`-linear,
   `Ext¹`-bijective functor `F : 𝒜 ⥤ ℬ` (whose essential image meets `Ψ`) to an exact `k`-linear
   functor `Φ : FGModuleCat A ⥤ 𝒜` with `Φ ⋙ F ≅ Ψ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure
open ResolvingPIC.Modules
open scoped ZeroObject

namespace ResolvingPIC.Approximations

universe u v w

/-! ### 1. Isomorphism classes of indecomposable projectives outside `annPowRadProp A r` -/

section Generators

variable (A : Type u) [Ring A]

/-- Indecomposable projective modules in `FGModuleCat A` not annihilated by `J(A)^r`. -/
abbrev IndProjOutside (r : ℕ) :=
  { Q : FGModuleCat.{u} A // Projective Q ∧ Indecomposable Q ∧ ¬ annPowRadProp A r Q }

/-- Isomorphism equivalence on `IndProjOutside A r`. -/
def indProjOutsideSetoid (r : ℕ) : Setoid (IndProjOutside A r) where
  r Q₁ Q₂ := Nonempty (Q₁.1 ≅ Q₂.1)
  iseqv :=
    { refl := fun Q => ⟨Iso.refl Q.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ≪≫ e₂⟩ }

/-- Isomorphism classes of indecomposable projectives outside `annPowRadProp A r`. -/
def IndProjClass (r : ℕ) := Quotient (indProjOutsideSetoid A r)

/-- Chosen representative for each class `c : IndProjClass A r`. -/
noncomputable def indProjRep {r : ℕ} (c : IndProjClass A r) : IndProjOutside A r :=
  @Quotient.out _ (indProjOutsideSetoid A r) c

theorem indProjRep_isEmpty_iso {r : ℕ} {c₁ c₂ : IndProjClass A r} (hne : c₁ ≠ c₂) :
    IsEmpty ((indProjRep A c₁).1 ≅ (indProjRep A c₂).1) :=
  ⟨fun e => hne <| by
    rw [← @Quotient.out_eq _ (indProjOutsideSetoid A r) c₁,
        ← @Quotient.out_eq _ (indProjOutsideSetoid A r) c₂]
    exact @Quotient.sound _ (indProjOutsideSetoid A r) _ _ ⟨e⟩⟩

/-- Disjoint generator index `𝒮 = 𝒟 ⊔ IndProjClass A r` for Lemma 3.5. -/
inductive SObj (r : ℕ) : Type (u + 1)
  | ofD (D : (annPowRadProp A r).FullSubcategory)
  | ofRep (c : IndProjClass A r)

/-- Underlying `FGModuleCat A` object of a generator `X : SObj A r`. -/
noncomputable def SObj.val {r : ℕ} : SObj A r → FGModuleCat.{u} A
  | .ofD D => D.obj
  | .ofRep c => (indProjRep A c).1

theorem SObj.mem_addDProj {r : ℕ} (X : SObj A r) : addDProjProp A r X.val := by
  cases X with
  | ofD D => exact annPowRad_le_addDProj r D.obj D.property
  | ofRep c =>
    have : Projective (indProjRep A c).1 := (indProjRep A c).2.1
    exact projective_mem_addDProj r (indProjRep A c).1

/-- Every object of `addDProjProp A r` decomposes into a finite biproduct of generators in
`SObj A r`. -/
theorem addDProj_decomp_SObj [IsArtinianRing A] (r : ℕ)
    (M : (addDProjProp A r).FullSubcategory) :
    ∃ (n : ℕ) (L : Fin n → SObj A r), Nonempty (M.obj ≅ ⨁ fun i => (L i).val) := by
  obtain ⟨D, P, hD, hP, ⟨eM⟩⟩ := M.property
  obtain ⟨m, Qs, hQs_ind, ⟨eP⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct P
  have hQs_proj : ∀ i : Fin m, Projective (Qs i) := fun i =>
    projective_of_retract (biproduct.ι Qs i ≫ eP.inv) (eP.hom ≫ biproduct.π Qs i) (by
      rw [Category.assoc, eP.inv_hom_id_assoc, biproduct.ι_π_self])
  have hQs_ind' : ∀ i : Fin m, Indecomposable (Qs i) := fun i =>
    (FGModuleCat.indecomposable_obj_iff (Qs i)).mp (hQs_ind i)
  classical
  let sQ (i : Fin m) : SObj A r :=
    if h : annPowRadProp A r (Qs i) then
      SObj.ofD ⟨Qs i, h⟩
    else
      SObj.ofRep (@Quotient.mk _ (indProjOutsideSetoid A r) ⟨Qs i, hQs_proj i, hQs_ind' i, h⟩)
  let eQ (i : Fin m) : Qs i ≅ (sQ i).val :=
    if h : annPowRadProp A r (Qs i) then
      by simp only [sQ, dite_eq_left, h, SObj.val]; exact Iso.refl _
    else
      by
        simp only [sQ, h, SObj.val]
        have hrel : (indProjOutsideSetoid A r).r
            ⟨Qs i, hQs_proj i, hQs_ind' i, h⟩
            (indProjRep A (@Quotient.mk _ (indProjOutsideSetoid A r) ⟨Qs i, hQs_proj i, hQs_ind' i, h⟩)) :=
          @Quotient.exact _ (indProjOutsideSetoid A r) _ _
            (@Quotient.out_eq _ (indProjOutsideSetoid A r) _).symm
        exact Classical.choice hrel
  let L : Fin (m + 1) → SObj A r := Fin.cases (SObj.ofD ⟨D, hD⟩) sQ
  let fL : Fin (m + 1) → FGModuleCat.{u} A := fun j => (L j).val
  let eBip : D ⊞ (⨁ Qs) ≅ ⨁ fL :=
    { hom := biprod.desc
        (biproduct.ι fL 0 : D ⟶ ⨁ fL)
        (biproduct.desc fun i : Fin m => (eQ i).hom ≫ biproduct.ι fL i.succ)
      inv := biproduct.desc (Fin.cases biprod.inl fun i => (eQ i).inv ≫ biproduct.ι Qs i ≫ biprod.inr)
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc]
          erw [biprod.inl_desc, biproduct.ι_desc]
          exact (Category.comp_id _).symm
        · rw [← Category.assoc]
          erw [biprod.inr_desc]
          apply biproduct.hom_ext'; intro i
          rw [← Category.assoc, biproduct.ι_desc]
          erw [Category.assoc, biproduct.ι_desc]
          change (eQ i).hom ≫ (eQ i).inv ≫ biproduct.ι Qs i ≫ biprod.inr =
            biproduct.ι Qs i ≫ biprod.inr ≫ 𝟙 _
          rw [Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [← Category.assoc, biproduct.ι_desc]
          change biprod.inl ≫ biprod.desc _ _ = biproduct.ι fL 0 ≫ 𝟙 _
          erw [biprod.inl_desc]
          exact (Category.comp_id _).symm
        · rw [← Category.assoc, biproduct.ι_desc]
          change ((eQ i).inv ≫ biproduct.ι Qs i ≫ biprod.inr) ≫ biprod.desc _ _ =
            biproduct.ι fL i.succ ≫ 𝟙 _
          rw [Category.assoc, Category.assoc]
          erw [biprod.inr_desc]
          rw [biproduct.ι_desc]
          erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  exact ⟨m + 1, L, ⟨eM ≪≫ biprod.mapIso (Iso.refl D) eP ≪≫ eBip⟩⟩

end Generators

/-! ### 2. Per-representative lift helper and Lemma 3.5 -/

section Lemma35

/-- Helper data for lifting a single indecomposable projective `Q` in Lemma 3.5. -/
private structure RepLiftData
    {k : Type u} [Field k] {A : Type u} [Ring A] [IsArtinianRing A]
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ]
    (E_A : TauCeti.ExactStructure 𝒜)
    (F : 𝒜 ⥤ ℬ) (Ψ : FGModuleCat.{u} A ⥤ ℬ)
    (Φ₀ : (annPowRadProp A (m - 1)).FullSubcategory ⥤ 𝒜)
    (β₀ : Φ₀ ⋙ F ≅ (annPowRadProp A (m - 1)).ι ⋙ Ψ)
    (Q : FGModuleCat.{u} A) where
  obj : 𝒜
  i : Φ₀.obj ⟨radObj Q, radObj_mem_annPowRad A hm hpow Q⟩ ⟶ obj
  s : obj ⟶ Φ₀.obj ⟨topObj Q, topObj_mem_annPowRad (by omega) Q⟩
  zero : i ≫ s = 0
  π : obj ⟶ Φ₀.obj ⟨truncObj A (m - 1) Q, truncObj_mem_annPowRad A (m - 1) Q⟩
  β : F.obj obj ≅ Ψ.obj Q
  conf : E_A.Conflation (ShortComplex.mk i s zero)
  i_π : i ≫ π = Φ₀.map (ObjectProperty.homMk (radIncl Q ≫ truncProj A (m - 1) Q) :
    (⟨radObj Q, radObj_mem_annPowRad A hm hpow Q⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶
      ⟨truncObj A (m - 1) Q, truncObj_mem_annPowRad A (m - 1) Q⟩)
  π_s : π ≫ Φ₀.map (ObjectProperty.homMk
    (topProj (truncObj A (m - 1) Q) ≫
      (@asIso _ _ _ _ (topMap (truncProj A (m - 1) Q))
        (isIso_topMap_mkQ_of_le_rad Q (Submodule.smul_mono_left (pow_jacobson_le_jacobson A (by omega))))).inv) :
    (⟨truncObj A (m - 1) Q, truncObj_mem_annPowRad A (m - 1) Q⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶
      ⟨topObj Q, topObj_mem_annPowRad (by omega) Q⟩) = s
  β_i : F.map i ≫ β.hom = (β₀.app ⟨radObj Q, radObj_mem_annPowRad A hm hpow Q⟩).hom ≫ Ψ.map (radIncl Q)
  β_π : F.map π ≫ (β₀.app ⟨truncObj A (m - 1) Q, truncObj_mem_annPowRad A (m - 1) Q⟩).hom =
    β.hom ≫ Ψ.map (truncProj A (m - 1) Q)
  β_s : β.hom ≫ Ψ.map (topProj Q) =
    F.map s ≫ (β₀.app ⟨topObj Q, topObj_mem_annPowRad (by omega) Q⟩).hom

/-- Construct `RepLiftData` for any single `Q : FGModuleCat A`. -/
private theorem exists_repLiftData
    {k : Type u} [Field k] {A : Type u} [Ring A] [IsArtinianRing A]
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ]
    (E_A : TauCeti.ExactStructure 𝒜) (E_B : TauCeti.ExactStructure ℬ)
    (F : 𝒜 ⥤ ℬ) [F.Additive]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    (hFull : ∀ X Y : 𝒜, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))
    (hExt : ∀ Z X : 𝒜, Function.Bijective (mapExt1 (E_A := E_A) (E_B := E_B) F hF (Z := Z) (X := X)))
    (Ψ : FGModuleCat.{u} A ⥤ ℬ) [Ψ.Additive]
    (hΨ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E_B.Conflation (S.map Ψ))
    (Φ₀ : (annPowRadProp A (m - 1)).FullSubcategory ⥤ 𝒜) [Φ₀.Additive]
    (hΦ₀ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
      (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
      (h3 : annPowRadProp A (m - 1) S.X₃) →
      E_A.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, h1⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶ ⟨S.X₂, h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, h2⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶ ⟨S.X₃, h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map Φ₀))
    (β₀ : Φ₀ ⋙ F ≅ (annPowRadProp A (m - 1)).ι ⋙ Ψ)
    (Q : FGModuleCat.{u} A) :
    Nonempty (RepLiftData (k := k) hm hpow E_A F Ψ Φ₀ β₀ Q) := by
  have h1m : 1 ≤ m - 1 := by omega
  let dRad (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨radObj X, radObj_mem_annPowRad A hm hpow X⟩
  let dTop (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨topObj X, topObj_mem_annPowRad h1m X⟩
  let dTrunc (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨truncObj A (m - 1) X, truncObj_mem_annPowRad A (m - 1) X⟩
  let β₀_hom (D : (annPowRadProp A (m - 1)).FullSubcategory) : F.obj (Φ₀.obj D) ⟶ Ψ.obj D.obj :=
    (β₀.app D).hom
  let β₀_inv (D : (annPowRadProp A (m - 1)).FullSubcategory) : Ψ.obj D.obj ⟶ F.obj (Φ₀.obj D) :=
    (β₀.app D).inv
  have hβ₀_hi : ∀ D, β₀_hom D ≫ β₀_inv D = 𝟙 (F.obj (Φ₀.obj D)) := fun D => (β₀.app D).hom_inv_id
  have hβ₀_ih : ∀ D, β₀_inv D ≫ β₀_hom D = 𝟙 (Ψ.obj D.obj) := fun D => (β₀.app D).inv_hom_id
  let Q₀ := truncObj A (m - 1) Q
  let qQ : Q ⟶ Q₀ := truncProj A (m - 1) Q
  have hTopTruncIso : IsIso (topMap qQ) :=
    isIso_topMap_mkQ_of_le_rad Q (Submodule.smul_mono_left (pow_jacobson_le_jacobson A h1m))
  let eTopQ : topObj Q ≅ topObj Q₀ := @asIso _ _ _ _ (topMap qQ) hTopTruncIso
  let t₀ : Q₀ ⟶ topObj Q := topProj Q₀ ≫ eTopQ.inv
  have hqQ_t₀ : qQ ≫ t₀ = topProj Q := by
    dsimp only [t₀]
    rw [← Category.assoc, ← topProj_comp_topMap qQ, Category.assoc]
    change topProj Q ≫ eTopQ.hom ≫ eTopQ.inv = topProj Q
    rw [eTopQ.hom_inv_id, Category.comp_id]
  have hrad0_t₀ : radIncl Q₀ ≫ t₀ = 0 := by
    dsimp only [t₀]
    rw [radIncl_comp_topProj_assoc, Limits.zero_comp]
  let j'Q : Φ₀.obj (dRad Q₀) ⟶ Φ₀.obj (dTrunc Q) :=
    Φ₀.map (ObjectProperty.homMk (radIncl Q₀) : dRad Q₀ ⟶ dTrunc Q)
  let s'Q : Φ₀.obj (dTrunc Q) ⟶ Φ₀.obj (dTop Q) :=
    Φ₀.map (ObjectProperty.homMk t₀ : dTrunc Q ⟶ dTop Q)
  have hj's' : j'Q ≫ s'Q = 0 := by
    dsimp only [j'Q, s'Q]
    have h0 : (ObjectProperty.homMk (radIncl Q₀) : dRad Q₀ ⟶ dTrunc Q) ≫
        (ObjectProperty.homMk t₀ : dTrunc Q ⟶ dTop Q) = 0 := by
      apply ObjectProperty.hom_ext; exact hrad0_t₀
    rw [← Φ₀.map_comp, h0, Φ₀.map_zero]
  have hSeq0 : (ShortComplex.mk (radIncl Q₀) t₀ hrad0_t₀).ShortExact := by
    let isoT : radShortComplex Q₀ ≅ ShortComplex.mk (radIncl Q₀) t₀ hrad0_t₀ :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eTopQ.symm
        (by change 𝟙 _ ≫ radIncl Q₀ = radIncl Q₀ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
        (by change 𝟙 _ ≫ t₀ = topProj Q₀ ≫ eTopQ.inv; rw [Category.id_comp])
    exact ShortComplex.shortExact_of_iso isoT (radShortComplex_shortExact Q₀)
  have hConf0 : E_A.Conflation (ShortComplex.mk j'Q s'Q hj's') :=
    hΦ₀ (ShortComplex.mk (radIncl Q₀) t₀ hrad0_t₀) hSeq0
      (radObj_mem_annPowRad A hm hpow Q₀) (truncObj_mem_annPowRad A (m - 1) Q)
      (topObj_mem_annPowRad h1m Q)
  let e0 : E_A.Extension (Φ₀.obj (dTop Q)) (Φ₀.obj (dRad Q₀)) :=
    ⟨Φ₀.obj (dTrunc Q), j'Q, s'Q, hj's', hConf0⟩
  have hΨRadQ : E_B.Conflation ((radShortComplex Q).map Ψ) :=
    hΨ (radShortComplex Q) (radShortComplex_shortExact Q)
  let fΨ : F.obj (Φ₀.obj (dRad Q)) ⟶ Ψ.obj Q := β₀_hom (dRad Q) ≫ Ψ.map (radIncl Q)
  let gΨ : Ψ.obj Q ⟶ F.obj (Φ₀.obj (dTop Q)) := Ψ.map (topProj Q) ≫ β₀_inv (dTop Q)
  have hfgΨ : fΨ ≫ gΨ = 0 := by
    dsimp only [fΨ, gΨ]
    rw [Category.assoc, ← Category.assoc (Ψ.map _), ← Ψ.map_comp, radIncl_comp_topProj,
      Ψ.map_zero, Limits.zero_comp, Limits.comp_zero]
  have hConfΨ : E_B.Conflation (ShortComplex.mk fΨ gΨ hfgΨ) := by
    let isoΨ : (radShortComplex Q).map Ψ ≅ ShortComplex.mk fΨ gΨ hfgΨ :=
      ShortComplex.isoMk (β₀.app (dRad Q)).symm (Iso.refl _) (β₀.app (dTop Q)).symm
        (by
          change β₀_inv (dRad Q) ≫ β₀_hom (dRad Q) ≫ Ψ.map (radIncl Q) = Ψ.map (radIncl Q) ≫ 𝟙 _
          rw [← Category.assoc, hβ₀_ih, Category.id_comp, Category.comp_id])
        (by
          change 𝟙 _ ≫ Ψ.map (topProj Q) ≫ β₀_inv (dTop Q) = Ψ.map (topProj Q) ≫ β₀_inv (dTop Q)
          rw [Category.id_comp])
    exact E_B.conflation_of_iso isoΨ hΨRadQ
  let eΨ : E_B.Extension (F.obj (Φ₀.obj (dTop Q))) (F.obj (Φ₀.obj (dRad Q))) :=
    ⟨Ψ.obj Q, fΨ, gΨ, hfgΨ, hConfΨ⟩
  obtain ⟨ξA, hξA⟩ := (hExt (Φ₀.obj (dTop Q)) (Φ₀.obj (dRad Q))).2 (Ext1.mk eΨ)
  induction ξA using Ext1.induction with | h eA =>
  rw [mapExt1_mk] at hξA
  obtain ⟨β_hom, hβ₁, hβ₂⟩ := (Extension.rel_def _ _).mp ((Ext1.mk_eq_mk_iff _ _).mp hξA)
  let φβ : (mapExtension F hF eA).shortComplex ⟶ eΨ.shortComplex :=
    ⟨𝟙 _, β_hom, 𝟙 _,
      by change 𝟙 _ ≫ fΨ = F.map eA.f ≫ β_hom; rw [Category.id_comp]; exact hβ₁.symm,
      by change β_hom ≫ gΨ = F.map eA.g ≫ 𝟙 _; rw [Category.comp_id]; exact hβ₂⟩
  have : IsIso φβ.τ₁ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso φβ.τ₃ := inferInstanceAs (IsIso (𝟙 _))
  have hβ_iso : IsIso β_hom :=
    E_B.isIso₂_of_conflation_of_isIso₁₃ φβ (mapExtension F hF eA).conflation eΨ.conflation
  let β_Q : F.obj eA.obj ≅ Ψ.obj Q := @asIso _ _ _ _ β_hom hβ_iso
  have hβ_f : F.map eA.f ≫ β_Q.hom = β₀_hom (dRad Q) ≫ Ψ.map (radIncl Q) := hβ₁
  have hβ_g : β_Q.hom ≫ Ψ.map (topProj Q) = F.map eA.g ≫ β₀_hom (dTop Q) := by
    have h1 : β_Q.hom ≫ Ψ.map (topProj Q) ≫ β₀_inv (dTop Q) = F.map eA.g := hβ₂
    calc β_Q.hom ≫ Ψ.map (topProj Q)
        = (β_Q.hom ≫ Ψ.map (topProj Q) ≫ β₀_inv (dTop Q)) ≫ β₀_hom (dTop Q) := by
          rw [Category.assoc, Category.assoc, hβ₀_ih, Category.comp_id]
      _ = F.map eA.g ≫ β₀_hom (dTop Q) := by rw [h1]
  let uQ : Φ₀.obj (dRad Q) ⟶ Φ₀.obj (dRad Q₀) :=
    Φ₀.map (ObjectProperty.homMk (radMap qQ) : dRad Q ⟶ dRad Q₀)
  have hnat1 : F.map uQ ≫ β₀_hom (dRad Q₀) = β₀_hom (dRad Q) ≫ Ψ.map (radMap qQ) :=
    β₀.hom.naturality (ObjectProperty.homMk (radMap qQ) : dRad Q ⟶ dRad Q₀)
  have hnat2 : F.map j'Q ≫ β₀_hom (dTrunc Q) = β₀_hom (dRad Q₀) ≫ Ψ.map (radIncl Q₀) :=
    β₀.hom.naturality (ObjectProperty.homMk (radIncl Q₀) : dRad Q₀ ⟶ dTrunc Q)
  have hnat3 : Ψ.map t₀ ≫ β₀_inv (dTop Q) = β₀_inv (dTrunc Q) ≫ F.map s'Q :=
    β₀.inv.naturality (ObjectProperty.homMk t₀ : dTrunc Q ⟶ dTop Q)
  have hcomp_left : F.map eA.f ≫ β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q) = F.map uQ ≫ F.map j'Q := by
    calc F.map eA.f ≫ β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)
        = (F.map eA.f ≫ β_Q.hom) ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q) := by rw [Category.assoc]
      _ = (β₀_hom (dRad Q) ≫ Ψ.map (radIncl Q)) ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q) := by rw [hβ_f]
      _ = β₀_hom (dRad Q) ≫ (Ψ.map (radIncl Q) ≫ Ψ.map qQ) ≫ β₀_inv (dTrunc Q) := by
          simp only [Category.assoc]
      _ = β₀_hom (dRad Q) ≫ (Ψ.map (radMap qQ) ≫ Ψ.map (radIncl Q₀)) ≫ β₀_inv (dTrunc Q) := by
          rw [← Ψ.map_comp, ← radMap_comp_radIncl qQ, Ψ.map_comp]
      _ = (β₀_hom (dRad Q) ≫ Ψ.map (radMap qQ)) ≫ Ψ.map (radIncl Q₀) ≫ β₀_inv (dTrunc Q) := by
          simp only [Category.assoc]
      _ = (F.map uQ ≫ β₀_hom (dRad Q₀)) ≫ Ψ.map (radIncl Q₀) ≫ β₀_inv (dTrunc Q) := by rw [← hnat1]
      _ = F.map uQ ≫ (β₀_hom (dRad Q₀) ≫ Ψ.map (radIncl Q₀)) ≫ β₀_inv (dTrunc Q) := by
          simp only [Category.assoc]
      _ = F.map uQ ≫ (F.map j'Q ≫ β₀_hom (dTrunc Q)) ≫ β₀_inv (dTrunc Q) := by rw [← hnat2]
      _ = F.map uQ ≫ F.map j'Q := by rw [Category.assoc, hβ₀_hi, Category.comp_id]
  have hcomp_right : (β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)) ≫ F.map s'Q = F.map eA.g := by
    calc (β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)) ≫ F.map s'Q
        = β_Q.hom ≫ Ψ.map qQ ≫ (β₀_inv (dTrunc Q) ≫ F.map s'Q) := by simp only [Category.assoc]
      _ = β_Q.hom ≫ Ψ.map qQ ≫ (Ψ.map t₀ ≫ β₀_inv (dTop Q)) := by rw [← hnat3]
      _ = β_Q.hom ≫ (Ψ.map qQ ≫ Ψ.map t₀) ≫ β₀_inv (dTop Q) := by simp only [Category.assoc]
      _ = β_Q.hom ≫ Ψ.map (topProj Q) ≫ β₀_inv (dTop Q) := by rw [← Ψ.map_comp, hqQ_t₀]
      _ = F.map eA.g := hβ₂
  have hPushEq : mapExt1 F hF ((Ext1.mk eA).pushout uQ) = mapExt1 F hF (Ext1.mk e0) := by
    rw [mapExt1_pushout, mapExt1_mk, mapExt1_mk]
    let cB : F.obj eA.obj ⟶ F.obj (Φ₀.obj (dTrunc Q)) := β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)
    have hEq := Ext1.pushout_mk_eq_pullback_mk
      (e := mapExtension F hF eA) (e' := mapExtension F hF e0) cB hcomp_left
      (hcomp_right.trans (Category.comp_id _).symm)
    rw [Ext1.pullback_id] at hEq
    exact hEq
  have hPushA : (Ext1.mk eA).pushout uQ = Ext1.mk e0 :=
    (hExt (Φ₀.obj (dTop Q)) (Φ₀.obj (dRad Q₀))).1 hPushEq
  rw [Ext1.pushout_mk] at hPushA
  obtain ⟨ψ, hψ₁, hψ₂⟩ := (Extension.rel_def _ _).mp ((Ext1.mk_eq_mk_iff _ _).mp hPushA)
  let π'Q : eA.obj ⟶ Φ₀.obj (dTrunc Q) := eA.pushoutInl uQ ≫ ψ
  have hπ'1 : eA.f ≫ π'Q = uQ ≫ j'Q := by
    dsimp only [π'Q]
    rw [← Category.assoc, eA.f_pushoutInl uQ, Category.assoc, hψ₁]
  have hπ'2 : π'Q ≫ s'Q = eA.g := by
    dsimp only [π'Q]
    rw [Category.assoc, hψ₂, eA.pushoutInl_pushout_g uQ]
  let δ : F.obj eA.obj ⟶ F.obj (Φ₀.obj (dTrunc Q)) :=
    F.map π'Q - β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)
  have hδ_left : F.map eA.f ≫ δ = 0 := by
    dsimp only [δ]
    rw [Preadditive.comp_sub, ← F.map_comp, hπ'1, F.map_comp, hcomp_left, sub_self]
  have hδ_right : δ ≫ F.map s'Q = 0 := by
    dsimp only [δ]
    rw [Preadditive.sub_comp, ← F.map_comp, hπ'2, hcomp_right, sub_self]
  have hpFA := E_B.isKernelCokernelPair _ (hF _ eA.conflation)
  have hpF0 := E_B.isKernelCokernelPair _ (hF _ hConf0)
  have hEpiFA : Epi (F.map eA.g) := hpFA.epi_g
  let d1 : F.obj (Φ₀.obj (dTop Q)) ⟶ F.obj (Φ₀.obj (dTrunc Q)) := hpFA.desc δ hδ_left
  have hd1 : F.map eA.g ≫ d1 = δ := hpFA.g_desc δ hδ_left
  have hd1_zero : d1 ≫ F.map s'Q = 0 := by
    apply (cancel_epi (F.map eA.g)).mp
    rw [← Category.assoc, hd1, hδ_right, Limits.comp_zero]
  let h : F.obj (Φ₀.obj (dTop Q)) ⟶ F.obj (Φ₀.obj (dRad Q₀)) := hpF0.lift d1 hd1_zero
  have hh : h ≫ F.map j'Q = d1 := hpF0.lift_f d1 hd1_zero
  obtain ⟨htilde, hhtilde⟩ := hFull (Φ₀.obj (dTop Q)) (Φ₀.obj (dRad Q₀)) h
  let π_Q : eA.obj ⟶ Φ₀.obj (dTrunc Q) := π'Q - eA.g ≫ htilde ≫ j'Q
  refine ⟨⟨eA.obj, eA.f, eA.g, eA.zero, π_Q, β_Q, eA.conflation, ?_, ?_, hβ_f, ?_, hβ_g⟩⟩
  · dsimp only [π_Q]
    rw [Preadditive.comp_sub, reassoc_of% eA.zero, Limits.zero_comp, sub_zero, hπ'1]
    dsimp only [uQ, j'Q]
    rw [← Φ₀.map_comp]
    congr 1
  · dsimp only [π_Q]
    rw [Preadditive.sub_comp, Category.assoc eA.g, Category.assoc htilde, hj's',
      Limits.comp_zero, Limits.comp_zero, sub_zero, hπ'2]
  · dsimp only [π_Q]
    have hFπ : F.map (π'Q - eA.g ≫ htilde ≫ j'Q) = β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q) := by
      rw [F.map_sub, F.map_comp eA.g (htilde ≫ j'Q), F.map_comp htilde j'Q, hhtilde, hh, hd1]
      dsimp only [δ]; abel
    rw [hFπ]
    change (β_Q.hom ≫ Ψ.map qQ ≫ β₀_inv (dTrunc Q)) ≫ β₀_hom (dTrunc Q) = β_Q.hom ≫ Ψ.map qQ
    rw [Category.assoc, Category.assoc, hβ₀_ih, Category.comp_id]

/-- **Lemma 3.5**: Under Loewy length `m ≥ 2` (`J(A)^m = 0`) and splitness of `A`, given a full,
exact, `k`-linear, `Ext¹`-bijective functor `F : 𝒜 ⥤ ℬ`, an exact `k`-linear functor
`Ψ : FGModuleCat A ⥤ ℬ`, and an exact `k`-linear lift `Φ₀ : 𝒟 ⥤ 𝒜` with `Φ₀ ⋙ F ≅ 𝒟.ι ⋙ Ψ`,
there exists a `k`-linear additive functor `H : 𝒞 ⥤ 𝒜` on `𝒞 = addDProjProp A (m - 1)` which is
exact on `𝒟`, sends the radical sequence of every indecomposable projective to a conflation, and
admits a natural isomorphism `H ⋙ F ≅ 𝒞.ι ⋙ Ψ`. -/
theorem adjoin_proj
    {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    [IsArtinianRing A]
    (hsplit : ∀ (I : Ideal A), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End A (A ⧸ I))))
    {m : ℕ} (hm : 2 ≤ m) (hpow : (Ring.jacobson A) ^ m = 0)
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] [Linear k 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ] [Linear k ℬ]
    (E_A : TauCeti.ExactStructure 𝒜) (E_B : TauCeti.ExactStructure ℬ)
    (F : 𝒜 ⥤ ℬ) [F.Additive] [F.Linear k]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    (hFull : ∀ X Y : 𝒜, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))
    (hExt : ∀ Z X : 𝒜, Function.Bijective (mapExt1 (E_A := E_A) (E_B := E_B) F hF (Z := Z) (X := X)))
    (Ψ : FGModuleCat.{u} A ⥤ ℬ) [Ψ.Additive] [Ψ.Linear k]
    (hΨ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E_B.Conflation (S.map Ψ))
    (Φ₀ : (annPowRadProp A (m - 1)).FullSubcategory ⥤ 𝒜) [Φ₀.Additive] [Φ₀.Linear k]
    (hΦ₀ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
      (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
      (h3 : annPowRadProp A (m - 1) S.X₃) →
      E_A.Conflation ((ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, h1⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶ ⟨S.X₂, h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, h2⟩ : (annPowRadProp A (m - 1)).FullSubcategory) ⟶ ⟨S.X₃, h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map Φ₀))
    (β₀ : Φ₀ ⋙ F ≅ (annPowRadProp A (m - 1)).ι ⋙ Ψ) :
    ∃ (H : (addDProjProp A (m - 1)).FullSubcategory ⥤ 𝒜) (_ : H.Additive) (_ : H.Linear k),
      (∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact →
        (h1 : annPowRadProp A (m - 1) S.X₁) → (h2 : annPowRadProp A (m - 1) S.X₂) →
        (h3 : annPowRadProp A (m - 1) S.X₃) →
        E_A.Conflation ((ShortComplex.mk
          (ObjectProperty.homMk S.f : (⟨S.X₁, annPowRad_le_addDProj (m - 1) _ h1⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩)
          (ObjectProperty.homMk S.g : (⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨S.X₃, annPowRad_le_addDProj (m - 1) _ h3⟩)
          (by apply ObjectProperty.hom_ext; exact S.zero)).map H)) ∧
      (∀ (Q : FGModuleCat.{u} A) [Projective Q], Indecomposable Q →
        E_A.Conflation ((ShortComplex.mk
          (ObjectProperty.homMk (radIncl Q) :
            (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
          (ObjectProperty.homMk (topProj Q) :
            (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad (by omega) Q)⟩)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map H)) ∧
      Nonempty (H ⋙ F ≅ (addDProjProp A (m - 1)).ι ⋙ Ψ) := by
  have : HasFiniteProducts 𝒜 := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts 𝒜 := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteProducts ℬ := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts ℬ := HasFiniteBiproducts.of_hasFiniteProducts
  have h1m : 1 ≤ m - 1 := by omega
  let dRad (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨radObj X, radObj_mem_annPowRad A hm hpow X⟩
  let dTop (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨topObj X, topObj_mem_annPowRad h1m X⟩
  let dTrunc (X : FGModuleCat.{u} A) : (annPowRadProp A (m - 1)).FullSubcategory :=
    ⟨truncObj A (m - 1) X, truncObj_mem_annPowRad A (m - 1) X⟩
  -- Pick `RepLiftData` for every `c : IndProjClass A (m - 1)`.
  let repData (c : IndProjClass A (m - 1)) :
      RepLiftData (k := k) hm hpow E_A F Ψ Φ₀ β₀ (indProjRep A c).1 :=
    Classical.choice (exists_repLiftData hm hpow E_A E_B F hF hFull hExt Ψ hΨ Φ₀ hΦ₀ β₀ (indProjRep A c).1)
  -- Assemble data on `SObj A (m - 1)`.
  let H_obj : SObj A (m - 1) → 𝒜
    | .ofD D => Φ₀.obj D
    | .ofRep c => (repData c).obj
  let R_obj : SObj A (m - 1) → (annPowRadProp A (m - 1)).FullSubcategory
    | .ofD D => D
    | .ofRep c => dRad (indProjRep A c).1
  let X₀_obj : SObj A (m - 1) → (annPowRadProp A (m - 1)).FullSubcategory
    | .ofD D => D
    | .ofRep c => dTrunc (indProjRep A c).1
  let j_mor : ∀ X : SObj A (m - 1), (R_obj X).obj ⟶ X.val
    | .ofD D => 𝟙 D.obj
    | .ofRep c => radIncl (indProjRep A c).1
  let q_mor : ∀ X : SObj A (m - 1), X.val ⟶ (X₀_obj X).obj
    | .ofD D => 𝟙 D.obj
    | .ofRep c => truncProj A (m - 1) (indProjRep A c).1
  let i_mor : ∀ X : SObj A (m - 1), Φ₀.obj (R_obj X) ⟶ H_obj X
    | .ofD D => 𝟙 (Φ₀.obj D)
    | .ofRep c => (repData c).i
  let π_mor : ∀ X : SObj A (m - 1), H_obj X ⟶ Φ₀.obj (X₀_obj X)
    | .ofD D => 𝟙 (Φ₀.obj D)
    | .ofRep c => (repData c).π
  let β_S : ∀ X : SObj A (m - 1), F.obj (H_obj X) ≅ Ψ.obj X.val
    | .ofD D => β₀.app D
    | .ofRep c => (repData c).β
  have hj_mono : ∀ X : SObj A (m - 1), Mono (j_mor X) := fun X => by
    cases X with
    | ofD D => exact inferInstanceAs (Mono (𝟙 D.obj))
    | ofRep c => exact inferInstanceAs (Mono (radIncl _))
  have hq_epi : ∀ X : SObj A (m - 1), Epi (q_mor X) := fun X => by
    cases X with
    | ofD D => exact inferInstanceAs (Epi (𝟙 D.obj))
    | ofRep c => exact inferInstanceAs (Epi (truncProj _ _ _))
  have hiπ_all : ∀ X : SObj A (m - 1),
      i_mor X ≫ π_mor X = Φ₀.map (ObjectProperty.homMk (j_mor X ≫ q_mor X) : R_obj X ⟶ X₀_obj X) := fun X => by
    cases X with
    | ofD D =>
      change 𝟙 (Φ₀.obj D) ≫ 𝟙 (Φ₀.obj D) = Φ₀.map (ObjectProperty.homMk (𝟙 D.obj ≫ 𝟙 D.obj) : D ⟶ D)
      have h1 : (ObjectProperty.homMk (𝟙 D.obj ≫ 𝟙 D.obj) : D ⟶ D) = 𝟙 D := by
        apply ObjectProperty.hom_ext; exact Category.id_comp _
      rw [Category.id_comp, h1, Φ₀.map_id]
    | ofRep c => exact (repData c).i_π
  have hβi_all : ∀ X : SObj A (m - 1),
      F.map (i_mor X) ≫ (β_S X).hom = (β₀.app (R_obj X)).hom ≫ Ψ.map (j_mor X) := fun X => by
    cases X with
    | ofD D =>
      change F.map (𝟙 (Φ₀.obj D)) ≫ (β₀.app D).hom = (β₀.app D).hom ≫ Ψ.map (𝟙 D.obj)
      erw [F.map_id, Ψ.map_id, Category.id_comp, Category.comp_id]
    | ofRep c => exact (repData c).β_i
  have hβπ_all : ∀ X : SObj A (m - 1),
      F.map (π_mor X) ≫ (β₀.app (X₀_obj X)).hom = (β_S X).hom ≫ Ψ.map (q_mor X) := fun X => by
    cases X with
    | ofD D =>
      change F.map (𝟙 (Φ₀.obj D)) ≫ (β₀.app D).hom = (β₀.app D).hom ≫ Ψ.map (𝟙 D.obj)
      erw [F.map_id, Ψ.map_id, Category.id_comp, Category.comp_id]
    | ofRep c => exact (repData c).β_π
  have hFacUniq : ∀ {X Y : SObj A (m - 1)} {g₁ g₂ : X₀_obj X ⟶ R_obj Y},
      q_mor X ≫ g₁.hom ≫ j_mor Y = q_mor X ≫ g₂.hom ≫ j_mor Y → g₁ = g₂ := by
    intro X Y g₁ g₂ h
    have : Epi (q_mor X) := hq_epi X
    have : Mono (j_mor Y) := hj_mono Y
    apply ObjectProperty.hom_ext
    exact (cancel_mono (j_mor Y)).mp ((cancel_epi (q_mor X)).mp h)
  have hFacExists : ∀ {X Y : SObj A (m - 1)} (f : X.val ⟶ Y.val),
      (∃ u : X.val ⟶ (R_obj Y).obj, u ≫ j_mor Y = f) →
      ∃ g : X₀_obj X ⟶ R_obj Y, q_mor X ≫ g.hom ≫ j_mor Y = f := by
    intro X Y f ⟨u, hu⟩
    cases X with
    | ofD D =>
      exact ⟨ObjectProperty.homMk u, by change 𝟙 D.obj ≫ u ≫ j_mor Y = f; rw [Category.id_comp]; exact hu⟩
    | ofRep c =>
      obtain ⟨g, hg, _⟩ := exists_unique_factor_truncProj A (m - 1) (R_obj Y).property u
      exact ⟨ObjectProperty.homMk g, by
        change truncProj A (m - 1) _ ≫ g ≫ j_mor Y = f
        rw [← Category.assoc, hg, hu]⟩
  have hFacOffDiag : ∀ {X Y : SObj A (m - 1)}, X ≠ Y →
      ∀ f : X.val ⟶ Y.val, ∃ g : X₀_obj X ⟶ R_obj Y, q_mor X ≫ g.hom ≫ j_mor Y = f := by
    intro X Y hne f
    apply hFacExists f
    cases Y with
    | ofD D' => exact ⟨f, by change f ≫ 𝟙 D'.obj = f; exact Category.comp_id f⟩
    | ofRep c₂ =>
      cases X with
      | ofD D =>
        have : Projective (indProjRep A c₂).1 := (indProjRep A c₂).2.1
        have hle := range_le_rad_of_annPowRad_to_indecProj (indProjRep A c₂).2.2.1
          D.property (indProjRep A c₂).2.2.2 f
        obtain ⟨u, hu, _⟩ := exists_unique_factor_radIncl f hle
        exact ⟨u, hu⟩
      | ofRep c₁ =>
        have hne' : c₁ ≠ c₂ := fun h => hne (congrArg SObj.ofRep h)
        have : Projective (indProjRep A c₁).1 := (indProjRep A c₁).2.1
        have : Projective (indProjRep A c₂).1 := (indProjRep A c₂).2.1
        have hle := range_le_rad_of_not_iso_indecProj
          (indProjRep A c₁).2.2.1 (indProjRep A c₂).2.2.1 (indProjRep_isEmpty_iso A hne') f
        obtain ⟨u, hu, _⟩ := exists_unique_factor_radIncl f hle
        exact ⟨u, hu⟩
  have hRepDecomp : ∀ (c : IndProjClass A (m - 1)) (f : (indProjRep A c).1 ⟶ (indProjRep A c).1),
      ∃! p : k × (dTrunc (indProjRep A c).1 ⟶ dRad (indProjRep A c).1),
        p.1 • 𝟙 (indProjRep A c).1 +
          truncProj A (m - 1) (indProjRep A c).1 ≫ p.2.hom ≫ radIncl (indProjRep A c).1 = f := by
    intro c f
    let Q := (indProjRep A c).1
    have : Projective Q := (indProjRep A c).2.1
    obtain ⟨lam, hlam, hlam_u⟩ := split_end_indecProj_decomp hsplit (indProjRep A c).2.2.1 f
    obtain ⟨u, hu, _⟩ := exists_unique_factor_radIncl (f - lam • 𝟙 Q) hlam
    obtain ⟨g, hg⟩ := hFacExists (X := SObj.ofRep c) (Y := SObj.ofRep c) (f - lam • 𝟙 Q) ⟨u, hu⟩
    refine ⟨(lam, g), ?_, ?_⟩
    · change lam • 𝟙 Q + truncProj A (m - 1) Q ≫ g.hom ≫ radIncl Q = f
      have hg' : truncProj A (m - 1) Q ≫ g.hom ≫ radIncl Q = f - lam • 𝟙 Q := hg
      rw [hg']; abel
    · rintro ⟨lam', g'⟩ hp'
      have hsub : f - lam' • 𝟙 Q = truncProj A (m - 1) Q ≫ g'.hom ≫ radIncl Q := by
        rw [← hp']; abel
      have hle' : LinearMap.range (f - lam' • 𝟙 Q).hom.hom ≤ moduleRad Q := by
        rw [hsub]
        rintro _ ⟨x, rfl⟩
        exact ((truncProj A (m - 1) Q ≫ g'.hom).hom.hom x).2
      have hlam_eq : lam' = lam := hlam_u lam' hle'
      subst hlam_eq
      have hg' : truncProj A (m - 1) Q ≫ g'.hom ≫ radIncl Q =
          truncProj A (m - 1) Q ≫ g.hom ≫ radIncl Q := hsub.symm.trans hg.symm
      have hg_eq : g' = g := hFacUniq (X := SObj.ofRep c) (Y := SObj.ofRep c) hg'
      exact Prod.ext rfl hg_eq
  classical
  let H_map_fun (X Y : SObj A (m - 1)) (f : X.val ⟶ Y.val) : H_obj X ⟶ H_obj Y :=
    if h : X = Y then
      match X, Y, h with
      | .ofD D, _, rfl => Φ₀.map (ObjectProperty.homMk f : D ⟶ D)
      | .ofRep c, _, rfl =>
        let p := (hRepDecomp c f).choose
        p.1 • 𝟙 (repData c).obj + (repData c).π ≫ Φ₀.map p.2 ≫ (repData c).i
    else
      let g := (hFacOffDiag h f).choose
      π_mor X ≫ Φ₀.map g ≫ i_mor Y
  have hH_map_of_factor : ∀ {X Y : SObj A (m - 1)} (f : X.val ⟶ Y.val) (g : X₀_obj X ⟶ R_obj Y),
      q_mor X ≫ g.hom ≫ j_mor Y = f → H_map_fun X Y f = π_mor X ≫ Φ₀.map g ≫ i_mor Y := by
    intro X Y f g hg
    dsimp only [H_map_fun]
    split_ifs with h
    · subst h
      cases X with
      | ofD D =>
        change Φ₀.map (ObjectProperty.homMk f : D ⟶ D) = 𝟙 _ ≫ Φ₀.map g ≫ 𝟙 _
        have hg' : g.hom = f := by
          have := hg; change 𝟙 D.obj ≫ g.hom ≫ 𝟙 D.obj = f at this
          exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans this
        rw [Category.id_comp, Category.comp_id]
        congr 1; apply ObjectProperty.hom_ext; exact hg'.symm
      | ofRep c =>
        have hpair : (hRepDecomp c f).choose = (0, g) :=
          ((hRepDecomp c f).choose_spec.2 (0, g) (by
            change (0 : k) • 𝟙 _ + truncProj A (m - 1) _ ≫ g.hom ≫ radIncl _ = f
            rw [zero_smul]
            exact (zero_add _).trans hg)).symm
        change (hRepDecomp c f).choose.1 • 𝟙 (repData c).obj +
          (repData c).π ≫ Φ₀.map (hRepDecomp c f).choose.2 ≫ (repData c).i =
          (repData c).π ≫ Φ₀.map g ≫ (repData c).i
        rw [hpair, zero_smul, zero_add]
    · have hgeq : (hFacOffDiag h f).choose = g :=
        hFacUniq ((hFacOffDiag h f).choose_spec.trans hg.symm)
      rw [hgeq]
  have hH_map_of_rep : ∀ (c : IndProjClass A (m - 1)) (lam : k)
      (g : dTrunc (indProjRep A c).1 ⟶ dRad (indProjRep A c).1),
      H_map_fun (SObj.ofRep c) (SObj.ofRep c)
        (lam • 𝟙 (indProjRep A c).1 +
          truncProj A (m - 1) (indProjRep A c).1 ≫ g.hom ≫ radIncl (indProjRep A c).1) =
      lam • 𝟙 (repData c).obj + (repData c).π ≫ Φ₀.map g ≫ (repData c).i := by
    intro c lam g
    dsimp only [H_map_fun]
    rw [dite_eq_left rfl]
    have hpair : (hRepDecomp c _).choose = (lam, g) :=
      ((hRepDecomp c _).choose_spec.2 (lam, g) rfl).symm
    change (hRepDecomp c _).choose.1 • 𝟙 (repData c).obj +
      (repData c).π ≫ Φ₀.map (hRepDecomp c _).choose.2 ≫ (repData c).i = _
    rw [hpair]
  have hofD_fac : ∀ (D : (annPowRadProp A (m - 1)).FullSubcategory) (f : D.obj ⟶ D.obj),
      q_mor (SObj.ofD D) ≫ (ObjectProperty.homMk f : X₀_obj (SObj.ofD D) ⟶ R_obj (SObj.ofD D)).hom ≫
        j_mor (SObj.ofD D) = f := fun D f =>
    (Category.id_comp _).trans (Category.comp_id f)
  let H_map (X Y : SObj A (m - 1)) : (X.val ⟶ Y.val) →ₗ[k] (H_obj X ⟶ H_obj Y) :=
    { toFun := H_map_fun X Y
      map_add' := fun f₁ f₂ => by
        by_cases h : X = Y
        · subst h
          cases X with
          | ofD D =>
            have h1 := hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) f₁ (ObjectProperty.homMk f₁) (hofD_fac D f₁)
            have h2 := hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) f₂ (ObjectProperty.homMk f₂) (hofD_fac D f₂)
            have h12 := hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) (f₁ + f₂) (ObjectProperty.homMk (f₁ + f₂)) (hofD_fac D (f₁ + f₂))
            rw [h1, h2, h12]
            change 𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk f₁ + ObjectProperty.homMk f₂ : D ⟶ D) ≫ 𝟙 _ =
              (𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk f₁ : D ⟶ D) ≫ 𝟙 _) +
              (𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk f₂ : D ⟶ D) ≫ 𝟙 _)
            simp only [Category.id_comp, Category.comp_id, Φ₀.map_add]
          | ofRep c =>
            dsimp only [SObj.val] at f₁ f₂ ⊢
            obtain ⟨⟨lam₁, g₁⟩, h₁, _⟩ := hRepDecomp c f₁
            obtain ⟨⟨lam₂, g₂⟩, h₂, _⟩ := hRepDecomp c f₂
            dsimp only at h₁ h₂
            rw [← h₁, ← h₂]
            have hsum : (lam₁ • 𝟙 (indProjRep A c).1 + truncProj A (m - 1) _ ≫ g₁.hom ≫ radIncl _) +
                (lam₂ • 𝟙 (indProjRep A c).1 + truncProj A (m - 1) _ ≫ g₂.hom ≫ radIncl _) =
                (lam₁ + lam₂) • 𝟙 (indProjRep A c).1 + truncProj A (m - 1) _ ≫ (g₁ + g₂).hom ≫ radIncl _ := by
              rw [add_smul]; change _ = _ + truncProj _ _ _ ≫ (g₁.hom + g₂.hom) ≫ radIncl _
              simp only [Preadditive.add_comp, Preadditive.comp_add]; abel
            erw [hsum, hH_map_of_rep, hH_map_of_rep, hH_map_of_rep]
            rw [add_smul, Φ₀.map_add, Preadditive.add_comp, Preadditive.comp_add]
            abel
        · obtain ⟨g₁, hg₁⟩ := hFacOffDiag h f₁
          obtain ⟨g₂, hg₂⟩ := hFacOffDiag h f₂
          rw [hH_map_of_factor f₁ g₁ hg₁, hH_map_of_factor f₂ g₂ hg₂,
            hH_map_of_factor (f₁ + f₂) (g₁ + g₂) (by
              change q_mor X ≫ (g₁.hom + g₂.hom) ≫ j_mor Y = f₁ + f₂
              rw [Preadditive.add_comp, Preadditive.comp_add, hg₁, hg₂]),
            Φ₀.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f => by
        dsimp only [RingHom.id_apply]
        by_cases h : X = Y
        · subst h
          cases X with
          | ofD D =>
            have h1 := hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) f (ObjectProperty.homMk f) (hofD_fac D f)
            have hr := hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) (r • f) (ObjectProperty.homMk (r • f)) (hofD_fac D (r • f))
            rw [h1, hr]
            change 𝟙 _ ≫ Φ₀.map (r • (ObjectProperty.homMk f : D ⟶ D)) ≫ 𝟙 _ =
              r • (𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk f : D ⟶ D) ≫ 𝟙 _)
            simp only [Category.id_comp, Category.comp_id, Φ₀.map_smul]
          | ofRep c =>
            dsimp only [SObj.val] at f ⊢
            obtain ⟨⟨lam, g⟩, h₁, _⟩ := hRepDecomp c f
            dsimp only at h₁
            rw [← h₁]
            have hsm : r • (lam • 𝟙 (indProjRep A c).1 + truncProj A (m - 1) _ ≫ g.hom ≫ radIncl _) =
                (r * lam) • 𝟙 (indProjRep A c).1 + truncProj A (m - 1) _ ≫ (r • g).hom ≫ radIncl _ := by
              rw [smul_add, smul_smul]; change _ = _ + truncProj _ _ _ ≫ (r • g.hom) ≫ radIncl _
              simp only [Linear.smul_comp, Linear.comp_smul]
            erw [hsm, hH_map_of_rep, hH_map_of_rep]
            rw [smul_add, smul_smul, Φ₀.map_smul, Linear.smul_comp, Linear.comp_smul]
        · obtain ⟨g, hg⟩ := hFacOffDiag h f
          rw [hH_map_of_factor f g hg, hH_map_of_factor (r • f) (r • g) (by
              change q_mor X ≫ (r • g.hom) ≫ j_mor Y = r • f
              rw [Linear.smul_comp, Linear.comp_smul, hg]),
            Φ₀.map_smul, Linear.smul_comp, Linear.comp_smul] }
  have hH_id : ∀ X : SObj A (m - 1), H_map X X (𝟙 X.val) = 𝟙 (H_obj X) := fun X => by
    cases X with
    | ofD D =>
      change H_map_fun (SObj.ofD D) (SObj.ofD D) (𝟙 D.obj) = 𝟙 (Φ₀.obj D)
      rw [hH_map_of_factor (X := SObj.ofD D) (Y := SObj.ofD D) (𝟙 D.obj) (𝟙 D) (by
        change 𝟙 D.obj ≫ 𝟙 D.obj ≫ 𝟙 D.obj = 𝟙 D.obj; simp)]
      change 𝟙 _ ≫ Φ₀.map (𝟙 D) ≫ 𝟙 _ = 𝟙 _
      rw [Φ₀.map_id, Category.id_comp, Category.comp_id]
    | ofRep c =>
      change H_map_fun (SObj.ofRep c) (SObj.ofRep c) (𝟙 (indProjRep A c).1) = 𝟙 (repData c).obj
      have h1 : 𝟙 (indProjRep A c).1 =
          (1 : k) • 𝟙 (indProjRep A c).1 +
            truncProj A (m - 1) (indProjRep A c).1 ≫
              (0 : dTrunc (indProjRep A c).1 ⟶ dRad (indProjRep A c).1).hom ≫
                radIncl (indProjRep A c).1 := by
        change _ = (1 : k) • 𝟙 _ + truncProj _ _ _ ≫ 0 ≫ radIncl _
        simp
      rw [h1, hH_map_of_rep, Φ₀.map_zero, Limits.zero_comp, Limits.comp_zero, add_zero, one_smul]
  have hCompFac : ∀ {X Y Z : SObj A (m - 1)} (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val)
      (fb : X₀_obj X ⟶ R_obj Y) (gb : X₀_obj Y ⟶ R_obj Z),
      q_mor X ≫ fb.hom ≫ j_mor Y = f → q_mor Y ≫ gb.hom ≫ j_mor Z = g →
      H_map X Z (f ≫ g) = H_map X Y f ≫ H_map Y Z g := by
    intro X Y Z f g fb gb hfb hgb
    change H_map_fun X Z (f ≫ g) = H_map_fun X Y f ≫ H_map_fun Y Z g
    rw [hH_map_of_factor f fb hfb, hH_map_of_factor g gb hgb]
    let compMid : X₀_obj X ⟶ R_obj Z :=
      fb ≫ (ObjectProperty.homMk (j_mor Y ≫ q_mor Y) : R_obj Y ⟶ X₀_obj Y) ≫ gb
    have hcomp : q_mor X ≫ compMid.hom ≫ j_mor Z = f ≫ g := by
      change q_mor X ≫ (fb.hom ≫ (j_mor Y ≫ q_mor Y) ≫ gb.hom) ≫ j_mor Z = f ≫ g
      rw [← hfb, ← hgb]; simp only [Category.assoc]
    rw [hH_map_of_factor (f ≫ g) compMid hcomp]
    dsimp only [compMid]
    rw [Φ₀.map_comp, Φ₀.map_comp, ← hiπ_all Y]
    simp only [Category.assoc]
  have hH_comp : ∀ (X Y Z : SObj A (m - 1)) (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val),
      H_map X Z (f ≫ g) = H_map X Y f ≫ H_map Y Z g := by
    intro X Y Z f g
    by_cases hXY : X = Y
    · subst hXY
      cases X with
      | ofD D =>
        by_cases hYZ : SObj.ofD D = Z
        · subst hYZ
          exact hCompFac f g (ObjectProperty.homMk f) (ObjectProperty.homMk g)
            (hofD_fac D f) (hofD_fac D g)
        · obtain ⟨gb, hgb⟩ := hFacOffDiag hYZ g
          exact hCompFac f g (ObjectProperty.homMk f) gb (hofD_fac D f) hgb
      | ofRep c =>
        obtain ⟨⟨lam₁, fb⟩, hf₁, _⟩ := hRepDecomp c f
        dsimp only at hf₁
        have hf₁' : (f : (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) =
            lam₁ • 𝟙 (SObj.ofRep c).val +
              (truncProj A (m - 1) (indProjRep A c).1 ≫ fb.hom ≫ radIncl (indProjRep A c).1 :
                (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) := hf₁.symm
        rw [hf₁', Preadditive.add_comp, Linear.smul_comp, Category.id_comp,
          map_add, map_smul, map_add, map_smul, Preadditive.add_comp, Linear.smul_comp,
          hH_id, Category.id_comp]
        congr 1
        by_cases hYZ : SObj.ofRep c = Z
        · subst hYZ
          obtain ⟨⟨lam₂, gb⟩, hg₂, _⟩ := hRepDecomp c g
          dsimp only at hg₂
          have hg₂' : (g : (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) =
              lam₂ • 𝟙 (SObj.ofRep c).val +
                (truncProj A (m - 1) (indProjRep A c).1 ≫ gb.hom ≫ radIncl (indProjRep A c).1 :
                  (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) := hg₂.symm
          rw [hg₂', Preadditive.comp_add, Linear.comp_smul, Category.comp_id,
            map_add, map_smul, map_add, map_smul, Preadditive.comp_add, Linear.comp_smul,
            hH_id, Category.comp_id]
          congr 1
          exact hCompFac _ _ fb gb rfl rfl
        · obtain ⟨gb, hgb⟩ := hFacOffDiag hYZ g
          exact hCompFac _ g fb gb rfl hgb
    · obtain ⟨fb, hfb⟩ := hFacOffDiag hXY f
      by_cases hYZ : Y = Z
      · subst hYZ
        cases Y with
        | ofD D =>
          exact hCompFac f g fb (ObjectProperty.homMk g) hfb (hofD_fac D g)
        | ofRep c =>
          obtain ⟨⟨lam₂, gb⟩, hg₂, _⟩ := hRepDecomp c g
          dsimp only at hg₂
          have hg₂' : (g : (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) =
              lam₂ • 𝟙 (SObj.ofRep c).val +
                (truncProj A (m - 1) (indProjRep A c).1 ≫ gb.hom ≫ radIncl (indProjRep A c).1 :
                  (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) := hg₂.symm
          rw [hg₂', Preadditive.comp_add, Linear.comp_smul, Category.comp_id,
            map_add, map_smul, map_add, map_smul, Preadditive.comp_add, Linear.comp_smul,
            hH_id, Category.comp_id]
          congr 1
          exact hCompFac f _ fb gb hfb rfl
      · obtain ⟨gb, hgb⟩ := hFacOffDiag hYZ g
        exact hCompFac f g fb gb hfb hgb
  have hβ_nat : ∀ (X Y : SObj A (m - 1)) (f : X.val ⟶ Y.val),
      F.map (H_map X Y f) ≫ (β_S Y).hom = (β_S X).hom ≫ Ψ.map f := by
    intro X Y f
    have hFacNat : ∀ (f' : X.val ⟶ Y.val) (fb : X₀_obj X ⟶ R_obj Y),
        q_mor X ≫ fb.hom ≫ j_mor Y = f' →
        F.map (H_map X Y f') ≫ (β_S Y).hom = (β_S X).hom ≫ Ψ.map f' := fun f' fb hfb => by
      change F.map (H_map_fun X Y f') ≫ (β_S Y).hom = (β_S X).hom ≫ Ψ.map f'
      rw [hH_map_of_factor f' fb hfb, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
        hβi_all Y]
      have hnat : F.map (Φ₀.map fb) ≫ (β₀.app (R_obj Y)).hom =
          (β₀.app (X₀_obj X)).hom ≫ Ψ.map fb.hom := β₀.hom.naturality fb
      rw [← Category.assoc (F.map (Φ₀.map fb)), hnat, Category.assoc,
        ← Category.assoc (F.map (π_mor X)), hβπ_all X, Category.assoc,
        ← Ψ.map_comp, ← Ψ.map_comp, hfb]
    by_cases hXY : X = Y
    · subst hXY
      cases X with
      | ofD D =>
        exact hFacNat f (ObjectProperty.homMk f) (hofD_fac D f)
      | ofRep c =>
        obtain ⟨⟨lam, fb⟩, hf, _⟩ := hRepDecomp c f
        dsimp only at hf
        have hf' : (f : (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) =
            lam • 𝟙 (SObj.ofRep c).val +
              (truncProj A (m - 1) (indProjRep A c).1 ≫ fb.hom ≫ radIncl (indProjRep A c).1 :
                (SObj.ofRep c).val ⟶ (SObj.ofRep c).val) := hf.symm
        rw [hf', map_add, map_smul, F.map_add, F.map_smul, Preadditive.add_comp, Linear.smul_comp,
          hH_id, F.map_id, Category.id_comp, Ψ.map_add, Ψ.map_smul, Preadditive.comp_add,
          Linear.comp_smul, Ψ.map_id, Category.comp_id]
        congr 1
        exact hFacNat _ fb rfl
    · obtain ⟨fb, hfb⟩ := hFacOffDiag hXY f
      exact hFacNat f fb hfb
  -- Step 4: Extend from `SObj A (m - 1)` to `(addDProjProp A (m - 1)).FullSubcategory`!
  obtain ⟨H, hH_add, hH_lin, β, e, he_map, _⟩ :=
    extendFromAdditiveGenerators F Ψ (SObj.val A) H_obj H_map hH_id hH_comp β_S hβ_nat
      (addDProjProp A (m - 1)) (addDProj_decomp_SObj A (m - 1))
  refine ⟨H, hH_add, hH_lin, ?_, ?_, ⟨β⟩⟩
  · -- Exactness of `H` on `𝒟 = annPowRadProp A (m - 1)`
    intro S hS h1 h2 h3
    let d1 : (annPowRadProp A (m - 1)).FullSubcategory := ⟨S.X₁, h1⟩
    let d2 : (annPowRadProp A (m - 1)).FullSubcategory := ⟨S.X₂, h2⟩
    let d3 : (annPowRadProp A (m - 1)).FullSubcategory := ⟨S.X₃, h3⟩
    let isoS : (ShortComplex.mk
        (ObjectProperty.homMk S.f : (⟨S.X₁, annPowRad_le_addDProj (m - 1) _ h1⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩)
        (ObjectProperty.homMk S.g : (⟨S.X₂, annPowRad_le_addDProj (m - 1) _ h2⟩ :
            (addDProjProp A (m - 1)).FullSubcategory) ⟶
          ⟨S.X₃, annPowRad_le_addDProj (m - 1) _ h3⟩)
        (by apply ObjectProperty.hom_ext; exact S.zero)).map H ≅
        (ShortComplex.mk
          (ObjectProperty.homMk S.f : d1 ⟶ d2) (ObjectProperty.homMk S.g : d2 ⟶ d3)
          (by apply ObjectProperty.hom_ext; exact S.zero)).map Φ₀ :=
      ShortComplex.isoMk
        (e (SObj.ofD d1) (annPowRad_le_addDProj (m - 1) _ h1))
        (e (SObj.ofD d2) (annPowRad_le_addDProj (m - 1) _ h2))
        (e (SObj.ofD d3) (annPowRad_le_addDProj (m - 1) _ h3))
        (by
          have hm1 := he_map (SObj.ofD d1) (SObj.ofD d2)
            (annPowRad_le_addDProj (m - 1) _ h1) (annPowRad_le_addDProj (m - 1) _ h2) S.f
          have hfac := hH_map_of_factor (X := SObj.ofD d1) (Y := SObj.ofD d2) S.f
            (ObjectProperty.homMk S.f)
            ((Category.id_comp _).trans (Category.comp_id S.f))
          change H_map_fun (SObj.ofD d1) (SObj.ofD d2) S.f =
            𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk S.f : d1 ⟶ d2) ≫ 𝟙 _ at hfac
          rw [Category.id_comp, Category.comp_id] at hfac
          change H_map (SObj.ofD d1) (SObj.ofD d2) S.f = _ at hfac
          rw [hfac] at hm1
          exact hm1.symm)
        (by
          have hm2 := he_map (SObj.ofD d2) (SObj.ofD d3)
            (annPowRad_le_addDProj (m - 1) _ h2) (annPowRad_le_addDProj (m - 1) _ h3) S.g
          have hfac := hH_map_of_factor (X := SObj.ofD d2) (Y := SObj.ofD d3) S.g
            (ObjectProperty.homMk S.g)
            ((Category.id_comp _).trans (Category.comp_id S.g))
          change H_map_fun (SObj.ofD d2) (SObj.ofD d3) S.g =
            𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk S.g : d2 ⟶ d3) ≫ 𝟙 _ at hfac
          rw [Category.id_comp, Category.comp_id] at hfac
          change H_map (SObj.ofD d2) (SObj.ofD d3) S.g = _ at hfac
          rw [hfac] at hm2
          exact hm2.symm)
    exact E_A.conflation_of_iso isoS.symm (hΦ₀ S hS h1 h2 h3)
  · -- Radical sequence of every indecomposable projective `Q` maps to a conflation!
    intro Q hProjQ hIndQ
    by_cases hQD : annPowRadProp A (m - 1) Q
    · let d1 := dRad Q
      let d2 : (annPowRadProp A (m - 1)).FullSubcategory := ⟨Q, hQD⟩
      let d3 := dTop Q
      let isoQ : (ShortComplex.mk
          (ObjectProperty.homMk (radIncl Q) :
            (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
          (ObjectProperty.homMk (topProj Q) :
            (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q)⟩)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map H ≅
          (ShortComplex.mk (ObjectProperty.homMk (radIncl Q) : d1 ⟶ d2)
            (ObjectProperty.homMk (topProj Q) : d2 ⟶ d3)
            (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)).map Φ₀ :=
        ShortComplex.isoMk
          (e (SObj.ofD d1) (annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)))
          (e (SObj.ofD d2) (projective_mem_addDProj (m - 1) Q))
          (e (SObj.ofD d3) (annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q)))
          (by
            have hm1 := he_map (SObj.ofD d1) (SObj.ofD d2)
              (annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q))
              (projective_mem_addDProj (m - 1) Q) (radIncl Q)
            have hfac := hH_map_of_factor (X := SObj.ofD d1) (Y := SObj.ofD d2) (radIncl Q)
              (ObjectProperty.homMk (radIncl Q))
              ((Category.id_comp _).trans (Category.comp_id (radIncl Q)))
            change H_map_fun (SObj.ofD d1) (SObj.ofD d2) (radIncl Q) =
              𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk (radIncl Q) : d1 ⟶ d2) ≫ 𝟙 _ at hfac
            rw [Category.id_comp, Category.comp_id] at hfac
            change H_map (SObj.ofD d1) (SObj.ofD d2) (radIncl Q) = _ at hfac
            rw [hfac] at hm1
            exact hm1.symm)
          (by
            have hm2 := he_map (SObj.ofD d2) (SObj.ofD d3)
              (projective_mem_addDProj (m - 1) Q)
              (annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q)) (topProj Q)
            have hfac := hH_map_of_factor (X := SObj.ofD d2) (Y := SObj.ofD d3) (topProj Q)
              (ObjectProperty.homMk (topProj Q))
              ((Category.id_comp _).trans (Category.comp_id (topProj Q)))
            change H_map_fun (SObj.ofD d2) (SObj.ofD d3) (topProj Q) =
              𝟙 _ ≫ Φ₀.map (ObjectProperty.homMk (topProj Q) : d2 ⟶ d3) ≫ 𝟙 _ at hfac
            rw [Category.id_comp, Category.comp_id] at hfac
            change H_map (SObj.ofD d2) (SObj.ofD d3) (topProj Q) = _ at hfac
            rw [hfac] at hm2
            exact hm2.symm)
      exact E_A.conflation_of_iso isoQ.symm
        (hΦ₀ (radShortComplex Q) (radShortComplex_shortExact Q)
          (radObj_mem_annPowRad A hm hpow Q) hQD (topObj_mem_annPowRad h1m Q))
    · let c : IndProjClass A (m - 1) :=
        @Quotient.mk _ (indProjOutsideSetoid A (m - 1)) ⟨Q, hProjQ, hIndQ, hQD⟩
      let Q' := (indProjRep A c).1
      have : Projective Q' := (indProjRep A c).2.1
      have hrel : (indProjOutsideSetoid A (m - 1)).r ⟨Q, hProjQ, hIndQ, hQD⟩ (indProjRep A c) :=
        @Quotient.exact _ (indProjOutsideSetoid A (m - 1)) _ _
          (@Quotient.out_eq _ (indProjOutsideSetoid A (m - 1)) c).symm
      let eQQ' : Q ≅ Q' := Classical.choice hrel
      let isoObj : (ShortComplex.mk
          (ObjectProperty.homMk (radIncl Q) :
            (⟨radObj Q, annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q)⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨Q, projective_mem_addDProj (m - 1) Q⟩)
          (ObjectProperty.homMk (topProj Q) :
            (⟨Q, projective_mem_addDProj (m - 1) Q⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨topObj Q, annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q)⟩)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q)) ≅
          ShortComplex.mk
          (ObjectProperty.homMk (radIncl Q') :
            (⟨radObj Q', annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q')⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨Q', projective_mem_addDProj (m - 1) Q'⟩)
          (ObjectProperty.homMk (topProj Q') :
            (⟨Q', projective_mem_addDProj (m - 1) Q'⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨topObj Q', annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q')⟩)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q') :=
        ShortComplex.isoMk
          { hom := ObjectProperty.homMk (radMap eQQ'.hom)
            inv := ObjectProperty.homMk (radMap eQQ'.inv)
            hom_inv_id := by apply ObjectProperty.hom_ext; change radMap eQQ'.hom ≫ radMap eQQ'.inv = 𝟙 _; rw [← radMap_comp, eQQ'.hom_inv_id, radMap_id]
            inv_hom_id := by apply ObjectProperty.hom_ext; change radMap eQQ'.inv ≫ radMap eQQ'.hom = 𝟙 _; rw [← radMap_comp, eQQ'.inv_hom_id, radMap_id] }
          { hom := ObjectProperty.homMk eQQ'.hom
            inv := ObjectProperty.homMk eQQ'.inv
            hom_inv_id := by apply ObjectProperty.hom_ext; exact eQQ'.hom_inv_id
            inv_hom_id := by apply ObjectProperty.hom_ext; exact eQQ'.inv_hom_id }
          { hom := ObjectProperty.homMk (topMap eQQ'.hom)
            inv := ObjectProperty.homMk (topMap eQQ'.inv)
            hom_inv_id := by apply ObjectProperty.hom_ext; change topMap eQQ'.hom ≫ topMap eQQ'.inv = 𝟙 _; rw [← topMap_comp, eQQ'.hom_inv_id, topMap_id]
            inv_hom_id := by apply ObjectProperty.hom_ext; change topMap eQQ'.inv ≫ topMap eQQ'.hom = 𝟙 _; rw [← topMap_comp, eQQ'.inv_hom_id, topMap_id] }
          (by apply ObjectProperty.hom_ext; exact (radMap_comp_radIncl eQQ'.hom).symm)
          (by apply ObjectProperty.hom_ext; exact (topProj_comp_topMap eQQ'.hom).symm)
      let isoRep : (ShortComplex.mk
          (ObjectProperty.homMk (radIncl Q') :
            (⟨radObj Q', annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q')⟩ :
              (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨Q', projective_mem_addDProj (m - 1) Q'⟩)
          (ObjectProperty.homMk (topProj Q') :
            (⟨Q', projective_mem_addDProj (m - 1) Q'⟩ : (addDProjProp A (m - 1)).FullSubcategory) ⟶
            ⟨topObj Q', annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q')⟩)
          (by apply ObjectProperty.hom_ext; exact radIncl_comp_topProj Q')).map H ≅
          ShortComplex.mk (repData c).i (repData c).s (repData c).zero :=
        ShortComplex.isoMk
          (e (SObj.ofD (dRad Q')) (annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q')))
          (e (SObj.ofRep c) (projective_mem_addDProj (m - 1) Q'))
          (e (SObj.ofD (dTop Q')) (annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q')))
          (by
            have hm1 := he_map (SObj.ofD (dRad Q')) (SObj.ofRep c)
              (annPowRad_le_addDProj (m - 1) _ (radObj_mem_annPowRad A hm hpow Q'))
              (projective_mem_addDProj (m - 1) Q') (radIncl Q')
            have hfac := hH_map_of_factor (X := SObj.ofD (dRad Q')) (Y := SObj.ofRep c)
              (radIncl Q') (𝟙 (dRad Q'))
              (by change 𝟙 _ ≫ 𝟙 _ ≫ radIncl Q' = radIncl Q'; rw [Category.id_comp, Category.id_comp])
            change H_map_fun (SObj.ofD (dRad Q')) (SObj.ofRep c) (radIncl Q') =
              𝟙 _ ≫ Φ₀.map (𝟙 (dRad Q')) ≫ (repData c).i at hfac
            rw [Φ₀.map_id, Category.id_comp, Category.id_comp] at hfac
            change H_map (SObj.ofD (dRad Q')) (SObj.ofRep c) (radIncl Q') = _ at hfac
            rw [hfac] at hm1
            exact hm1.symm)
          (by
            have hm2 := he_map (SObj.ofRep c) (SObj.ofD (dTop Q'))
              (projective_mem_addDProj (m - 1) Q')
              (annPowRad_le_addDProj (m - 1) _ (topObj_mem_annPowRad h1m Q')) (topProj Q')
            have hTopIso : IsIso (topMap (truncProj A (m - 1) Q')) :=
              isIso_topMap_mkQ_of_le_rad Q' (Submodule.smul_mono_left (pow_jacobson_le_jacobson A h1m))
            let t₀ : dTrunc Q' ⟶ dTop Q' := ObjectProperty.homMk
              (topProj (truncObj A (m - 1) Q') ≫ (@asIso _ _ _ _ (topMap (truncProj A (m - 1) Q')) hTopIso).inv)
            have ht₀_eq : q_mor (SObj.ofRep c) ≫ t₀.hom ≫ j_mor (SObj.ofD (dTop Q')) = topProj Q' := by
              change truncProj A (m - 1) Q' ≫
                (topProj (truncObj A (m - 1) Q') ≫
                  (@asIso _ _ _ _ (topMap (truncProj A (m - 1) Q')) hTopIso).inv) ≫ 𝟙 _ = topProj Q'
              rw [Category.comp_id, ← Category.assoc, ← topProj_comp_topMap, Category.assoc]
              change topProj Q' ≫ (@asIso _ _ _ _ (topMap (truncProj A (m - 1) Q')) hTopIso).hom ≫
                (@asIso _ _ _ _ (topMap (truncProj A (m - 1) Q')) hTopIso).inv = topProj Q'
              rw [Iso.hom_inv_id, Category.comp_id]
            have hfac := hH_map_of_factor (X := SObj.ofRep c) (Y := SObj.ofD (dTop Q'))
              (topProj Q') t₀ ht₀_eq
            change H_map_fun (SObj.ofRep c) (SObj.ofD (dTop Q')) (topProj Q') =
              (repData c).π ≫ Φ₀.map t₀ ≫ 𝟙 _ at hfac
            rw [Category.comp_id, (repData c).π_s] at hfac
            change H_map (SObj.ofRep c) (SObj.ofD (dTop Q')) (topProj Q') = _ at hfac
            rw [hfac] at hm2
            exact hm2.symm)
      exact E_A.conflation_of_iso (H.mapShortComplex.mapIso isoObj ≪≫ isoRep).symm (repData c).conf

end Lemma35

/-! ### 3. Theorem 3.2: Exact functor lifting by induction on Loewy length -/

section Theorem32

/-- Over a semisimple ring, every object of `FGModuleCat A` is projective. -/
private theorem projective_of_isSemisimpleRing
    {A : Type u} [Ring A] [IsNoetherianRing A] [IsSemisimpleRing A]
    (M : FGModuleCat.{u} A) : Projective M := by
  refine ⟨fun {E Z} f e he => ?_⟩
  have hsurj : Function.Surjective e.hom.hom := surjective_of_epi_fg e
  obtain ⟨W, hW⟩ := exists_isCompl (LinearMap.ker e.hom.hom)
  let eW : W ≃ₗ[A] Z.obj :=
    LinearEquiv.ofBijective (e.hom.hom.comp W.subtype)
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => Subtype.ext <| by
        have hxy' : e.hom.hom x = e.hom.hom y := hxy
        have hker : x - y ∈ LinearMap.ker e.hom.hom := by
          rw [LinearMap.mem_ker, map_sub, hxy', sub_self]
        have hbot : x - y ∈ (⊥ : Submodule A E.obj) := hW.disjoint.le_bot ⟨hker, W.sub_mem hx hy⟩
        exact sub_eq_zero.mp hbot,
       fun z => by
        obtain ⟨x, rfl⟩ := hsurj z
        have hx : x ∈ LinearMap.ker e.hom.hom ⊔ W := by rw [hW.sup_eq_top]; trivial
        obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
        exact ⟨⟨w, hw⟩, by simp [LinearMap.mem_ker.mp ha]⟩⟩
  let s : Z ⟶ E := FGModuleCat.ofHom (W.subtype.comp eW.symm.toLinearMap)
  refine ⟨f ≫ s, ?_⟩
  rw [Category.assoc]
  have hse : s ≫ e = 𝟙 Z := by
    ext z
    exact eW.apply_symm_apply z
  rw [hse, Category.comp_id]

/-- Base case (`IsSemisimpleRing A`): every short exact sequence splits and every indecomposable
module is projective with trivial radical, so `extendFromAdditiveGenerators` lifts `Ψ` directly. -/
private theorem exists_exact_lift_semisimple
    {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    [IsArtinianRing A] [IsSemisimpleRing A]
    (hsplit : ∀ (I : Ideal A), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End A (A ⧸ I))))
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] [Linear k 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ] [Linear k ℬ]
    (E_A : TauCeti.ExactStructure 𝒜)
    (F : 𝒜 ⥤ ℬ) [F.Additive] [F.Linear k]
    (Ψ : FGModuleCat.{u} A ⥤ ℬ) [Ψ.Additive] [Ψ.Linear k]
    (hEss : ∀ M : FGModuleCat.{u} A, ∃ X : 𝒜, Nonempty (F.obj X ≅ Ψ.obj M)) :
    ∃ (Φ : FGModuleCat.{u} A ⥤ 𝒜) (_ : Φ.Additive) (_ : Φ.Linear k),
      (∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E_A.Conflation (S.map Φ)) ∧
      Nonempty (Φ ⋙ F ≅ Ψ) := by
  have : HasFiniteProducts 𝒜 := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts 𝒜 := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteProducts ℬ := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts ℬ := HasFiniteBiproducts.of_hasFiniteProducts
  have hAllProj : ∀ M : FGModuleCat.{u} A, Projective M := projective_of_isSemisimpleRing
  have hRadBot : ∀ M : FGModuleCat.{u} A, moduleRad M = ⊥ := fun M => by
    change Ring.jacobson A • (⊤ : Submodule A M.obj) = ⊥
    rw [IsSemisimpleRing.jacobson_eq_bot A, Submodule.bot_smul]
  let indSetoid : Setoid { Q : FGModuleCat.{u} A // Indecomposable Q } :=
    { r := fun Q₁ Q₂ => Nonempty (Q₁.1 ≅ Q₂.1)
      iseqv :=
        { refl := fun Q => ⟨Iso.refl Q.1⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ≪≫ e₂⟩ } }
  let S := Quotient indSetoid
  let val (c : S) : FGModuleCat.{u} A := (@Quotient.out _ indSetoid c).1
  have hval_ind : ∀ c : S, Indecomposable (val c) := fun c => (@Quotient.out _ indSetoid c).2
  have hval_proj : ∀ c : S, Projective (val c) := fun c => hAllProj (val c)
  have hval_neq : ∀ {c₁ c₂ : S}, c₁ ≠ c₂ → IsEmpty (val c₁ ≅ val c₂) := fun {c₁ c₂} hne =>
    ⟨fun e => hne <| by
      rw [← @Quotient.out_eq _ indSetoid c₁, ← @Quotient.out_eq _ indSetoid c₂]
      exact @Quotient.sound _ indSetoid _ _ ⟨e⟩⟩
  have hOffZero : ∀ {c₁ c₂ : S}, c₁ ≠ c₂ → ∀ f : val c₁ ⟶ val c₂, f = 0 := by
    intro c₁ c₂ hne f
    have : Projective (val c₁) := hval_proj c₁
    have : Projective (val c₂) := hval_proj c₂
    have hle := range_le_rad_of_not_iso_indecProj (hval_ind c₁) (hval_ind c₂) (hval_neq hne) f
    rw [hRadBot] at hle
    ext x
    exact hle ⟨x, rfl⟩
  have hEndScalar : ∀ (c : S) (f : val c ⟶ val c), ∃! lam : k, f = lam • 𝟙 (val c) := by
    intro c f
    have : Projective (val c) := hval_proj c
    obtain ⟨lam, hlam, hlam_u⟩ := split_end_indecProj_decomp hsplit (hval_ind c) f
    refine ⟨lam, ?_, fun lam' hlam' => ?_⟩
    · rw [hRadBot] at hlam
      apply sub_eq_zero.mp
      ext x
      exact hlam ⟨x, rfl⟩
    · apply hlam_u lam'
      rw [hlam', sub_self]
      rintro _ ⟨x, rfl⟩
      exact (moduleRad (val c)).zero_mem
  choose H_obj hβ_S using fun c : S => hEss (val c)
  let β_S (c : S) : F.obj (H_obj c) ≅ Ψ.obj (val c) := Classical.choice (hβ_S c)
  classical
  let H_map_fun (c₁ c₂ : S) (f : val c₁ ⟶ val c₂) : H_obj c₁ ⟶ H_obj c₂ :=
    if h : c₁ = c₂ then
      match c₁, c₂, h with
      | c, _, rfl => (hEndScalar c f).choose • 𝟙 (H_obj c)
    else
      0
  have hH_diag : ∀ (c : S) (lam : k), H_map_fun c c (lam • 𝟙 (val c)) = lam • 𝟙 (H_obj c) := by
    intro c lam
    dsimp only [H_map_fun]
    rw [dite_eq_left rfl]
    have h := ((hEndScalar c (lam • 𝟙 (val c))).choose_spec.2 lam rfl).symm
    change (hEndScalar c (lam • 𝟙 (val c))).choose • 𝟙 (H_obj c) = lam • 𝟙 (H_obj c)
    rw [h]
  let H_map (c₁ c₂ : S) : (val c₁ ⟶ val c₂) →ₗ[k] (H_obj c₁ ⟶ H_obj c₂) :=
    { toFun := H_map_fun c₁ c₂
      map_add' := fun f₁ f₂ => by
        by_cases h : c₁ = c₂
        · subst h
          obtain ⟨lam₁, rfl, _⟩ := hEndScalar c₁ f₁
          obtain ⟨lam₂, rfl, _⟩ := hEndScalar c₁ f₂
          rw [← add_smul, hH_diag, hH_diag, hH_diag, add_smul]
        · simp [H_map_fun, h]
      map_smul' := fun r f => by
        dsimp only [RingHom.id_apply]
        by_cases h : c₁ = c₂
        · subst h
          obtain ⟨lam, rfl, _⟩ := hEndScalar c₁ f
          rw [smul_smul, hH_diag, hH_diag, smul_smul]
        · simp [H_map_fun, h] }
  have hH_id : ∀ c : S, H_map c c (𝟙 (val c)) = 𝟙 (H_obj c) := fun c => by
    change H_map_fun c c (𝟙 (val c)) = 𝟙 (H_obj c)
    rw [show 𝟙 (val c) = (1 : k) • 𝟙 (val c) from (one_smul k _).symm, hH_diag, one_smul]
  have hH_comp : ∀ (c₁ c₂ c₃ : S) (f : val c₁ ⟶ val c₂) (g : val c₂ ⟶ val c₃),
      H_map c₁ c₃ (f ≫ g) = H_map c₁ c₂ f ≫ H_map c₂ c₃ g := by
    intro c₁ c₂ c₃ f g
    by_cases h12 : c₁ = c₂
    · subst h12
      obtain ⟨lam₁, rfl, _⟩ := hEndScalar c₁ f
      by_cases h23 : c₁ = c₃
      · subst h23
        obtain ⟨lam₂, rfl, _⟩ := hEndScalar c₁ g
        change H_map_fun c₁ c₁ _ = H_map_fun c₁ c₁ _ ≫ H_map_fun c₁ c₁ _
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, hH_diag, hH_diag,
          hH_diag, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      · rw [hOffZero h23 g, Limits.comp_zero, map_zero, Limits.comp_zero]
    · rw [hOffZero h12 f, Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
  have hβ_nat : ∀ (c₁ c₂ : S) (f : val c₁ ⟶ val c₂),
      F.map (H_map c₁ c₂ f) ≫ (β_S c₂).hom = (β_S c₁).hom ≫ Ψ.map f := by
    intro c₁ c₂ f
    by_cases h : c₁ = c₂
    · subst h
      obtain ⟨lam, rfl, _⟩ := hEndScalar c₁ f
      change F.map (H_map_fun c₁ c₁ (lam • 𝟙 (val c₁))) ≫ (β_S c₁).hom = _
      rw [hH_diag, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
        Ψ.map_smul, Ψ.map_id, Linear.comp_smul, Category.comp_id]
    · rw [hOffZero h f, map_zero, F.map_zero, Limits.zero_comp, Ψ.map_zero, Limits.comp_zero]
  have hDecompTop : ∀ M : (⊤ : ObjectProperty (FGModuleCat.{u} A)).FullSubcategory,
      ∃ (n : ℕ) (L : Fin n → S), Nonempty (M.obj ≅ ⨁ fun i => val (L i)) := by
    intro M
    obtain ⟨n, Qs, hQs_ind, ⟨eM⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct M.obj
    have hQs_ind' : ∀ i : Fin n, Indecomposable (Qs i) := fun i =>
      (FGModuleCat.indecomposable_obj_iff (Qs i)).mp (hQs_ind i)
    let L : Fin n → S := fun i => @Quotient.mk _ indSetoid ⟨Qs i, hQs_ind' i⟩
    let eQ (i : Fin n) : Qs i ≅ val (L i) :=
      Classical.choice (@Quotient.exact _ indSetoid _ _ (@Quotient.out_eq _ indSetoid (L i)).symm)
    exact ⟨n, L, ⟨eM ≪≫ biproduct.mapIso eQ⟩⟩
  obtain ⟨H, hH_add, hH_lin, β, _, _, _⟩ :=
    extendFromAdditiveGenerators F Ψ val H_obj H_map hH_id hH_comp β_S hβ_nat ⊤ hDecompTop
  let incl : FGModuleCat.{u} A ⥤ (⊤ : ObjectProperty (FGModuleCat.{u} A)).FullSubcategory :=
    { obj := fun M => ⟨M, trivial⟩
      map := fun f => ObjectProperty.homMk f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have : incl.Additive := { map_add := rfl }
  have : incl.Linear k := { map_smul := fun _ _ => rfl }
  let Φ : FGModuleCat.{u} A ⥤ 𝒜 := incl ⋙ H
  have hΦ_add : Φ.Additive := inferInstance
  have hΦ_lin : Φ.Linear k := inferInstance
  have hΦ_exact : ∀ T : ShortComplex (FGModuleCat.{u} A), T.ShortExact → E_A.Conflation (T.map Φ) := by
    intro T hT
    obtain ⟨sp⟩ := nonempty_splitting_of_isSemisimpleRing A T hT
    exact E_A.conflation_of_splitting (sp.map Φ)
  let βΦ : Φ ⋙ F ≅ Ψ :=
    NatIso.ofComponents (fun M => β.app ⟨M, trivial⟩) (fun {X Y} f =>
      β.hom.naturality (ObjectProperty.homMk f :
        (⟨X, trivial⟩ : (⊤ : ObjectProperty (FGModuleCat.{u} A)).FullSubcategory) ⟶ ⟨Y, trivial⟩))
  exact ⟨Φ, hΦ_add, hΦ_lin, hΦ_exact, ⟨βΦ⟩⟩

/-- **Theorem 3.2**: Let `A` be a split finite-dimensional `k`-algebra, `F : 𝒜 ⥤ ℬ` a full,
exact, `k`-linear functor between `k`-linear exact categories inducing bijections on `Ext¹`, and
`Ψ : FGModuleCat A ⥤ ℬ` an exact `k`-linear functor whose essential image lies in the essential
image of `F`. Then `Ψ` lifts to an exact `k`-linear functor `Φ : FGModuleCat A ⥤ 𝒜` with
`Φ ⋙ F ≅ Ψ`. -/
theorem exists_exact_lift
    {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
    (hsplit : ∀ (I : Ideal A), I.IsMaximal →
      Function.Bijective (algebraMap k (Module.End A (A ⧸ I))))
    {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasBinaryBiproducts 𝒜] [Linear k 𝒜]
    {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] [HasZeroObject ℬ] [HasBinaryBiproducts ℬ] [Linear k ℬ]
    (E_A : TauCeti.ExactStructure 𝒜) (E_B : TauCeti.ExactStructure ℬ)
    (F : 𝒜 ⥤ ℬ) [F.Additive] [F.Linear k]
    (hF : ∀ S : ShortComplex 𝒜, E_A.Conflation S → E_B.Conflation (S.map F))
    (hFull : ∀ X Y : 𝒜, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))
    (hExt : ∀ Z X : 𝒜, Function.Bijective (mapExt1 (E_A := E_A) (E_B := E_B) F hF (Z := Z) (X := X)))
    (Ψ : FGModuleCat.{u} A ⥤ ℬ) [Ψ.Additive] [Ψ.Linear k]
    (hΨ : ∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E_B.Conflation (S.map Ψ))
    (hEss : ∀ M : FGModuleCat.{u} A, ∃ X : 𝒜, Nonempty (F.obj X ≅ Ψ.obj M)) :
    ∃ (Φ : FGModuleCat.{u} A ⥤ 𝒜) (_ : Φ.Additive) (_ : Φ.Linear k),
      (∀ S : ShortComplex (FGModuleCat.{u} A), S.ShortExact → E_A.Conflation (S.map Φ)) ∧
      Nonempty (Φ ⋙ F ≅ Ψ) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  suffices hInd : ∀ m : ℕ, ∀ (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B]
      [IsArtinianRing B], loewyLength B ≤ m →
      (∀ (I : Ideal B), I.IsMaximal →
        Function.Bijective (algebraMap k (Module.End B (B ⧸ I)))) →
      ∀ (Ψ' : FGModuleCat.{u} B ⥤ ℬ) [Ψ'.Additive] [Ψ'.Linear k],
        (∀ S : ShortComplex (FGModuleCat.{u} B), S.ShortExact → E_B.Conflation (S.map Ψ')) →
        (∀ M : FGModuleCat.{u} B, ∃ X : 𝒜, Nonempty (F.obj X ≅ Ψ'.obj M)) →
      ∃ (Φ : FGModuleCat.{u} B ⥤ 𝒜) (_ : Φ.Additive) (_ : Φ.Linear k),
        (∀ S : ShortComplex (FGModuleCat.{u} B), S.ShortExact → E_A.Conflation (S.map Φ)) ∧
        Nonempty (Φ ⋙ F ≅ Ψ') by
    exact hInd (loewyLength A) A le_rfl hsplit Ψ hΨ hEss
  intro m
  induction m with
  | zero =>
    intro B _ _ _ _ hle hspB Ψ' _ _ _ hEss'
    have : IsSemisimpleRing B := isSemisimpleRing_of_loewyLength_le_one B (le_trans hle (by omega))
    exact exists_exact_lift_semisimple hspB E_A F Ψ' hEss'
  | succ m ih =>
    intro B _ _ _ _ hle hspB Ψ' _ _ hΨ' hEss'
    by_cases h1 : loewyLength B ≤ 1
    · have : IsSemisimpleRing B := isSemisimpleRing_of_loewyLength_le_one B h1
      exact exists_exact_lift_semisimple hspB E_A F Ψ' hEss'
    · have hm2 : 2 ≤ loewyLength B := by omega
      let r : ℕ := loewyLength B - 1
      have hr_le : r ≤ m := by omega
      let B₀ := quotPowRad B r
      have hloewy₀ : loewyLength B₀ ≤ m :=
        le_trans (loewyLength_quotPowRad_le B r) hr_le
      have hsp₀ : ∀ (I : Ideal B₀), I.IsMaximal →
          Function.Bijective (algebraMap k (Module.End B₀ (B₀ ⧸ I))) :=
        isSplitLeft_quotPowRad B r hspB
      let Ψ₀ : FGModuleCat.{u} B₀ ⥤ ℬ := restrictQuotPowRad B r ⋙ Ψ'
      have hΨ₀_exact : ∀ S : ShortComplex (FGModuleCat.{u} B₀), S.ShortExact → E_B.Conflation (S.map Ψ₀) :=
        fun S hS => hΨ' (S.map (restrictQuotPowRad B r)) ((restrictQuotPowRad_shortExact_iff B r S).mp hS)
      have hEss₀ : ∀ M : FGModuleCat.{u} B₀, ∃ X : 𝒜, Nonempty (F.obj X ≅ Ψ₀.obj M) :=
        fun M => hEss' ((restrictQuotPowRad B r).obj M)
      obtain ⟨Φ₀', hΦ₀'_add, hΦ₀'_lin, hΦ₀'_exact, ⟨β₀'⟩⟩ :=
        ih B₀ hloewy₀ hsp₀ Ψ₀ hΨ₀_exact hEss₀
      let eqv := quotPowRadEquiv B r
      have : eqv.inverse.Additive := { map_add := fun {X Y f g} => by ext x; rfl }
      have : eqv.inverse.Linear k := { map_smul := fun {X Y f c} => by ext x; rfl }
      let Φ₀ : (annPowRadProp B r).FullSubcategory ⥤ 𝒜 := eqv.inverse ⋙ Φ₀'
      have hΦ₀_add : Φ₀.Additive := inferInstance
      have hΦ₀_lin : Φ₀.Linear k := inferInstance
      have hΦ₀_exact : ∀ S : ShortComplex (FGModuleCat.{u} B), S.ShortExact →
          (h1 : annPowRadProp B r S.X₁) → (h2 : annPowRadProp B r S.X₂) →
          (h3 : annPowRadProp B r S.X₃) →
          E_A.Conflation ((ShortComplex.mk
            (ObjectProperty.homMk S.f : (⟨S.X₁, h1⟩ : (annPowRadProp B r).FullSubcategory) ⟶ ⟨S.X₂, h2⟩)
            (ObjectProperty.homMk S.g : (⟨S.X₂, h2⟩ : (annPowRadProp B r).FullSubcategory) ⟶ ⟨S.X₃, h3⟩)
            (by apply ObjectProperty.hom_ext; exact S.zero)).map Φ₀) := by
        intro S hS h1 h2 h3
        let S_D := ShortComplex.mk
          (ObjectProperty.homMk S.f : (⟨S.X₁, h1⟩ : (annPowRadProp B r).FullSubcategory) ⟶ ⟨S.X₂, h2⟩)
          (ObjectProperty.homMk S.g : (⟨S.X₂, h2⟩ : (annPowRadProp B r).FullSubcategory) ⟶ ⟨S.X₃, h3⟩)
          (by apply ObjectProperty.hom_ext; exact S.zero)
        have hSe : (S_D.map eqv.inverse).ShortExact := by
          rw [restrictQuotPowRad_shortExact_iff B r]
          let isoRestr : (S_D.map eqv.inverse).map (restrictQuotPowRad B r) ≅ S :=
            ShortComplex.isoMk
              ((annPowRadProp B r).ι.mapIso (eqv.counitIso.app ⟨S.X₁, h1⟩))
              ((annPowRadProp B r).ι.mapIso (eqv.counitIso.app ⟨S.X₂, h2⟩))
              ((annPowRadProp B r).ι.mapIso (eqv.counitIso.app ⟨S.X₃, h3⟩))
              (by ext x; rfl) (by ext x; rfl)
          exact ShortComplex.shortExact_of_iso isoRestr.symm hS
        exact hΦ₀'_exact (S_D.map eqv.inverse) hSe
      let cIso (D : (annPowRadProp B r).FullSubcategory) :
          (restrictQuotPowRad B r).obj (eqv.inverse.obj D) ≅ D.obj :=
        (annPowRadProp B r).ι.mapIso (eqv.counitIso.app D)
      let β₀ : Φ₀ ⋙ F ≅ (annPowRadProp B r).ι ⋙ Ψ' :=
        NatIso.ofComponents
          (fun D => β₀'.app (eqv.inverse.obj D) ≪≫ Ψ'.mapIso (cIso D))
          (fun {D₁ D₂} f => by
            dsimp only [Φ₀, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
            rw [← Category.assoc]
            have hnat : F.map (Φ₀'.map (eqv.inverse.map f)) ≫ (β₀'.app (eqv.inverse.obj D₂)).hom =
                (β₀'.app (eqv.inverse.obj D₁)).hom ≫
                  Ψ'.map ((restrictQuotPowRad B r).map (eqv.inverse.map f)) :=
              β₀'.hom.naturality (eqv.inverse.map f)
            rw [hnat, Category.assoc, Category.assoc, ← Ψ'.map_comp, ← Ψ'.map_comp]
            congr 2)
      have hpowB : (Ring.jacobson B) ^ (loewyLength B) = 0 := jacobson_pow_loewyLength_eq_zero B
      obtain ⟨H, hH_add, hH_lin, hHD, hHQ, ⟨βH⟩⟩ :=
        adjoin_proj hspB hm2 hpowB E_A E_B F hF hFull hExt Ψ' hΨ' Φ₀ hΦ₀_exact β₀
      obtain ⟨Φ, hΦ_add, hΦ_lin, hΦ_exact, ⟨γ⟩⟩ :=
        extend_from_add_D_proj (k := k) E_A hm2 hpowB H hHD hHQ
      have hΦF_exact : ∀ S : ShortComplex (FGModuleCat.{u} B), S.ShortExact → E_B.Conflation (S.map (Φ ⋙ F)) :=
        fun S hS => hF (S.map Φ) (hΦ_exact S hS)
      let η₀ : (addDProjProp B r).ι ⋙ (Φ ⋙ F) ≅ (addDProjProp B r).ι ⋙ Ψ' :=
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ F ≪≫ βH
      obtain ⟨βΦ⟩ := exists_natIso_of_restrict_addDProj E_B hm2 hpowB (Φ ⋙ F) Ψ' hΦF_exact hΨ' η₀
      exact ⟨Φ, hΦ_add, hΦ_lin, hΦ_exact, ⟨βΦ⟩⟩

end Theorem32

end ResolvingPIC.Approximations
