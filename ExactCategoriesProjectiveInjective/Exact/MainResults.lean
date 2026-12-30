module

public import ExactCategoriesProjectiveInjective.Exact.Dualizing
public import ExactCategoriesProjectiveInjective.Reduction.BimoduleReduction

/-!
# Main Theorems: Theorem A, Corollary B, Theorem 5.14 / Corollary 5.18, and Theorem C

This file proves the six remaining headline theorems of *Grothendieck groups and
projective–injective counting for exact categories with a projective generator* in their strong
all-characteristic split form (every field under splitness, hence every algebraically closed
field in arbitrary characteristic):

* `ExactCategoriesProjectiveInjective.Exact.mainExactSplit : Statement.MainExactSplit`
* `ExactCategoriesProjectiveInjective.Exact.mainExactAlgClosed : Statement.MainExactAlgClosed`
* `ExactCategoriesProjectiveInjective.Exact.resolvingCountingSplit : Statement.ExactCategoriesProjectiveInjectiveSplit`
* `ExactCategoriesProjectiveInjective.Exact.resolvingCountingAlgClosed : Statement.ExactCategoriesProjectiveInjectiveAlgClosed`
* `ExactCategoriesProjectiveInjective.Exact.auslanderSmaloSplit : Statement.AuslanderSmaloSplit`
* `ExactCategoriesProjectiveInjective.Exact.auslanderSmaloAlgClosed : Statement.AuslanderSmaloAlgClosed`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules ExactCategoriesProjectiveInjective.Bimodule ExactCategoriesProjectiveInjective.Reduction
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Exact

universe u v

/-! ### 1. General helpers: rank comparison, `IsSplitEnd` transport, and `FullSubcategory` setup -/

section Helpers

/-- If `(Fin n → ℤ) ≃+ (Fin m → ℤ)`, then `n = m`. -/
private theorem fin_eq_of_addEquiv_pi_int {n m : ℕ} (e : (Fin n → ℤ) ≃+ (Fin m → ℤ)) :
    n = m := by
  have h := LinearEquiv.finrank_eq e.toIntLinearEquiv
  simpa [Module.finrank_pi, Fintype.card_fin] using h

/-- `IsSplitEnd k` is invariant under isomorphism in any `k`-linear category. -/
private theorem isSplitEnd_of_iso {k : Type u} [Field k]
    {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
    {X Y : C} (e : X ≅ Y) (hX : IsSplitEnd k X) : IsSplitEnd k Y := by
  intro f
  obtain ⟨c, n, hn⟩ := hX (e.hom ≫ f ≫ e.inv)
  refine ⟨c, n, ?_⟩
  have hconj : ∀ m : ℕ, (End.of (e.hom ≫ f ≫ e.inv - c • 𝟙 X) ^ m).asHom =
      e.hom ≫ (End.of (f - c • 𝟙 Y) ^ m).asHom ≫ e.inv := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (e.hom ≫ f ≫ e.inv - c • 𝟙 X) ≫ (End.of _ ^ m).asHom =
        e.hom ≫ ((f - c • 𝟙 Y) ≫ (End.of _ ^ m).asHom) ≫ e.inv
      rw [ih]
      have h1 : e.hom ≫ f ≫ e.inv - c • 𝟙 X = e.hom ≫ (f - c • 𝟙 Y) ≫ e.inv := by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp]
      rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  apply End.ext
  have h1 := hconj n
  rw [hn] at h1
  have h2 := congrArg (fun u => e.inv ≫ u ≫ e.hom) h1
  simpa [Category.assoc] using h2.symm

/-- `Statement.IsIndecomposable` is invariant under isomorphism. -/
private theorem isIndecomposable_of_iso {C : Type v} [Category.{u} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {X Y : C} (e : X ≅ Y)
    (hX : Statement.IsIndecomposable X) : Statement.IsIndecomposable Y :=
  ⟨fun h0 => hX.1 (h0.of_iso e), fun A B ⟨iso⟩ => hX.2 A B ⟨e ≪≫ iso⟩⟩

/-- Finite-dimensionality of Hom-spaces passes to `Cᵒᵖ`. -/
private theorem module_finite_hom_op {k : Type u} [Field k]
    {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X Y : Cᵒᵖ) :
    Module.Finite k (X ⟶ Y) := by
  let e : (X ⟶ Y) ≃ₗ[k] (Y.unop ⟶ X.unop) :=
    { toFun := Quiver.Hom.unop
      invFun := Quiver.Hom.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

/-- `IsIdempotentComplete` passes to `Cᵒᵖ`. -/
private theorem isIdempotentComplete_op {C : Type v} [Category.{u} C] [IsIdempotentComplete C] :
    IsIdempotentComplete Cᵒᵖ := by
  refine ⟨fun X e he => ?_⟩
  have he' : e.unop ≫ e.unop = e.unop := by
    have := congrArg Quiver.Hom.unop he
    simpa [unop_comp] using this
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X.unop e.unop he'
  refine ⟨op Y, r.op, i.op, ?_, ?_⟩
  · rw [← op_comp, hir]; rfl
  · rw [← op_comp, hri]; rfl

/-- `EssentiallySmall.{u}` passes to any `ObjectProperty.FullSubcategory` of an essentially small
category. -/
private theorem essentiallySmall_fullSubcategory {C : Type v} [Category.{u} C]
    [EssentiallySmall.{u} C] (P : ObjectProperty C) :
    EssentiallySmall.{u} P.FullSubcategory := by
  let S := SmallModel.{u} C
  let e : C ≌ S := equivSmallModel.{u} C
  let P' : ObjectProperty S := fun Y => ∃ X : C, P X ∧ Nonempty (e.functor.obj X ≅ Y)
  let F : P.FullSubcategory ⥤ P'.FullSubcategory :=
    { obj := fun X => ⟨e.functor.obj X.obj, ⟨X.obj, X.property, ⟨Iso.refl _⟩⟩⟩
      map := fun f => ObjectProperty.homMk (e.functor.map f.hom)
      map_id := fun X => by apply ObjectProperty.hom_ext; exact e.functor.map_id X.obj
      map_comp := fun f g => by apply ObjectProperty.hom_ext; exact e.functor.map_comp f.hom g.hom }
  have : F.Full :=
    { map_surjective := fun {X Y} φ => by
        obtain ⟨f, hf⟩ := e.fullyFaithfulFunctor.map_surjective φ.hom
        exact ⟨ObjectProperty.homMk f, by apply ObjectProperty.hom_ext; exact hf⟩ }
  have : F.Faithful :=
    { map_injective := fun {X Y} f g h => by
        apply ObjectProperty.hom_ext
        exact e.fullyFaithfulFunctor.map_injective (congrArg (fun τ => τ.hom) h) }
  have : F.EssSurj :=
    { mem_essImage := fun Y => by
        obtain ⟨X, hPX, ⟨iso⟩⟩ := Y.property
        exact ⟨⟨X, hPX⟩, ⟨P'.isoMk iso⟩⟩ }
  have : F.IsEquivalence := {}
  exact ⟨⟨P'.FullSubcategory, inferInstance, ⟨F.asEquivalence⟩⟩⟩

/-- Finite-dimensionality of Hom-spaces on `𝒞.FullSubcategory`. -/
private theorem module_finite_hom_fullSubcategory {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ] (𝒞 : ObjectProperty (RightMod Λ))
    (X Y : 𝒞.FullSubcategory) :
    letI : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
    Module.Finite k (X ⟶ Y) := by
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  have : Module.Finite k (X.obj ⟶ Y.obj) := module_finite_hom_rightMod (k := k) X.obj Y.obj
  let e : (X ⟶ Y) ≃ₗ[k] (X.obj ⟶ Y.obj) :=
    { toFun := fun f => f.hom
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

/-- `IsSplitEnd k X` on `𝒞.FullSubcategory` matches `IsSplitEnd k X.obj` in `RightMod Λ`. -/
private theorem isSplitEnd_fullSubcategory_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [IsNoetherianRing Λᵐᵒᵖ] (𝒞 : ObjectProperty (RightMod Λ)) (X : 𝒞.FullSubcategory) :
    letI : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
    IsSplitEnd k X ↔ IsSplitEnd k X.obj := by
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  have hPow : ∀ (f : X ⟶ X) (n : ℕ),
      (End.of f ^ n).asHom.hom = (End.of f.hom ^ n).asHom := by
    intro f n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change f.hom ≫ (End.of f ^ n).asHom.hom = f.hom ≫ (End.of f.hom ^ n).asHom
      rw [ih]
  constructor
  · intro h f
    obtain ⟨c, n, hn⟩ := h (ObjectProperty.homMk f)
    refine ⟨c, n, ?_⟩
    apply End.ext
    have h1 := hPow (ObjectProperty.homMk f - c • 𝟙 X) n
    have h2 : (ObjectProperty.homMk f - c • 𝟙 X : X ⟶ X).hom = f - c • 𝟙 X.obj := rfl
    rw [h2, hn] at h1
    exact h1.symm
  · intro h f
    obtain ⟨c, n, hn⟩ := h f.hom
    refine ⟨c, n, ?_⟩
    apply End.ext; apply ObjectProperty.hom_ext
    have h1 := hPow (f - c • 𝟙 X) n
    have h2 : (f - c • 𝟙 X).hom = f.hom - c • 𝟙 X.obj := rfl
    rw [h2, hn] at h1
    exact h1

/-- Transport `InAdd` between `𝒞.FullSubcategory` and `RightMod Λ`. -/
private theorem inAdd_fullSubcategory_iff {Λ : Type u} [Ring Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} [𝒞.IsClosedUnderIsomorphisms] [𝒞.ContainsZero]
    [𝒞.IsClosedUnderExtensions] [𝒞.IsStableUnderRetracts] [𝒞.IsClosedUnderBinaryProducts]
    (G X : 𝒞.FullSubcategory) :
    InAdd G X ↔ InAdd G.obj X.obj := by
  have hPowIso : ∀ n : ℕ, Nonempty ((finPower G n).obj ≅ finPower G.obj n) := by
    intro n
    induction n with
    | zero =>
      have hZ : IsZero ((0 : 𝒞.FullSubcategory).obj) := by
        rw [IsZero.iff_id_eq_zero]
        exact congrArg (fun τ => τ.hom) ((isZero_zero 𝒞.FullSubcategory).eq_of_src (𝟙 0) 0)
      exact ⟨hZ.iso (isZero_zero _)⟩
    | succ n ih =>
      obtain ⟨eN⟩ := ih
      let eBip : (finPower G n ⊞ G).obj ≅ (finPower G n).obj ⊞ G.obj :=
        { hom := biprod.lift (biprod.fst (X := finPower G n) (Y := G)).hom
            (biprod.snd (X := finPower G n) (Y := G)).hom
          inv := biprod.desc (biprod.inl (X := finPower G n) (Y := G)).hom
            (biprod.inr (X := finPower G n) (Y := G)).hom
          hom_inv_id := by
            rw [biprod.lift_desc]
            exact congrArg (fun τ => τ.hom) (biprod.total (X := finPower G n) (Y := G))
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                  biprod.inl_fst]
                exact congrArg (fun τ => τ.hom) (biprod.inl_fst (X := finPower G n) (Y := G))
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                  biprod.inl_snd]
                exact congrArg (fun τ => τ.hom) (biprod.inl_snd (X := finPower G n) (Y := G))
            · apply biprod.hom_ext
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                  biprod.inr_fst]
                exact congrArg (fun τ => τ.hom) (biprod.inr_fst (X := finPower G n) (Y := G))
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                  biprod.inr_snd]
                exact congrArg (fun τ => τ.hom) (biprod.inr_snd (X := finPower G n) (Y := G)) }
      exact ⟨eBip ≪≫ biprod.mapIso eN (Iso.refl G.obj)⟩
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    obtain ⟨eN⟩ := hPowIso n
    let r' : Retract X.obj (finPower G.obj n) :=
      { i := r.i.hom ≫ eN.hom
        r := eN.inv ≫ r.r.hom
        retract := by
          rw [Category.assoc, Iso.hom_inv_id_assoc]
          exact congrArg (fun τ => τ.hom) r.retract }
    exact ⟨n, ⟨r'⟩⟩
  · rintro ⟨n, ⟨r⟩⟩
    obtain ⟨eN⟩ := hPowIso n
    let r' : Retract X (finPower G n) :=
      { i := ObjectProperty.homMk (r.i ≫ eN.inv)
        r := ObjectProperty.homMk (eN.hom ≫ r.r)
        retract := by
          apply ObjectProperty.hom_ext
          change (r.i ≫ eN.inv) ≫ (eN.hom ≫ r.r) = 𝟙 X.obj
          rw [Category.assoc, Iso.inv_hom_id_assoc, r.retract] }
    exact ⟨n, ⟨r'⟩⟩

/-- If `Q ⊆ RightMod Λ` is closed under isomorphisms, retracts, and finite biproducts (with `0 ∈ Q`)
and `SubcatIndClasses Q` is finite, then `Q` has an additive generator `G` (`Q G ∧ ∀ M, Q M → InAdd G M`). -/
private theorem exists_additiveGen_of_finite_indClasses {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {Q : ObjectProperty (RightMod Λ)}
    (hIso : Q.IsClosedUnderIsomorphisms)
    (hZero : Q 0)
    (hBip : ∀ A B : RightMod Λ, Q A → Q B → Q (A ⊞ B))
    (hRet : Q.IsStableUnderRetracts)
    (hFin : Finite (SubcatIndClasses Q)) :
    ∃ G : RightMod Λ, Q G ∧ ∀ M : RightMod Λ, Q M → InAdd G M := by
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  obtain ⟨r, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (SubcatIndClasses Q)
  -- Pick one representative `Gs j : RightMod Λ` for each indecomposable class `eFin.symm j`.
  let Gs : Fin r → RightMod Λ := fun j => (eFin.symm j).2.choose
  have hGs_spec : ∀ j : Fin r, (eFin.symm j).1 = isoClassOf (Gs j) ∧ Q (Gs j) ∧
      Statement.IsIndecomposable (Gs j) := fun j => (eFin.symm j).2.choose_spec
  let G : RightMod Λ := ⨁ Gs
  have hBipFin : ∀ (n : ℕ) (Fs : Fin n → RightMod Λ), (∀ i, Q (Fs i)) → Q (⨁ Fs) := by
    intro n
    induction n with
    | zero =>
      intro Fs _
      have hZ : IsZero (⨁ Fs) := by
        rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
      exact hIso.of_iso ((isZero_zero _).iso hZ) hZero
    | succ n ih =>
      intro Fs hFs
      let Fs' : Fin n → RightMod Λ := fun i => Fs i.castSucc
      have h1 : Q (⨁ Fs') := ih Fs' (fun i => hFs i.castSucc)
      have h2 : Q (Fs (Fin.last n)) := hFs (Fin.last n)
      let e : (⨁ Fs') ⊞ Fs (Fin.last n) ≅ ⨁ Fs :=
        { hom := biprod.desc (biproduct.desc fun i => biproduct.ι Fs i.castSucc)
            (biproduct.ι Fs (Fin.last n))
          inv := biproduct.desc (Fin.lastCases biprod.inr (fun i => biproduct.ι Fs' i ≫ biprod.inl))
          hom_inv_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biproduct.hom_ext'; intro i
              rw [biproduct.ι_desc_assoc, biproduct.ι_desc, Fin.lastCases_castSucc, Category.comp_id]
            · rw [biprod.inr_desc_assoc, biproduct.ι_desc, Fin.lastCases_last, Category.comp_id]
          inv_hom_id := by
            apply biproduct.hom_ext'; intro i
            rw [biproduct.ι_desc_assoc]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.lastCases_last, biprod.inr_desc, Category.comp_id]
            · rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, biproduct.ι_desc, Category.comp_id] }
      exact hIso.of_iso e (hBip _ _ h1 h2)
  have hQG : Q G := hBipFin r Gs (fun j => (hGs_spec j).2.1)
  refine ⟨G, hQG, fun M hQM => ?_⟩
  -- Decompose `M ≅ ⨁ Xs` by Krull–Schmidt; each `Xs i` is a summand of `G`!
  obtain ⟨m, Xs, hXs_loc, ⟨eM⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct M
  have hXs_inAdd : ∀ i : Fin m, InAdd G (Xs i) := fun i => by
    have : IsLocalRing (End (Xs i)) := hXs_loc i
    have hInd : Statement.IsIndecomposable (Xs i) :=
      (isIndecomposable_iff_indecomposable (Xs i)).mpr TauCeti.indecomposable_of_isLocalRing_end
    let rX : Retract (Xs i) M :=
      { i := biproduct.ι Xs i ≫ eM.inv
        r := eM.hom ≫ biproduct.π Xs i
        retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
    have hQXi : Q (Xs i) := hRet.of_retract rX hQM
    let c : SubcatIndClasses Q := ⟨isoClassOf (Xs i), ⟨Xs i, rfl, hQXi, hInd⟩⟩
    let j : Fin r := eFin c
    have hcj : (eFin.symm j).1 = isoClassOf (Xs i) := by
      dsimp only [j]; rw [Equiv.symm_apply_apply]
    obtain ⟨eXi⟩ := isoClassOf_eq_iff.mp ((hGs_spec j).1.symm.trans hcj)
    let rG : Retract (Xs i) (finPower G 0 ⊞ G) :=
      { i := eXi.inv ≫ biproduct.ι Gs j ≫ biprod.inr
        r := biprod.snd ≫ biproduct.π Gs j ≫ eXi.hom
        retract := by
          rw [Category.assoc, Category.assoc,
            ← Category.assoc (biprod.inr (X := finPower G 0) (Y := G)),
            biprod.inr_snd, Category.id_comp, biproduct.ι_π_self_assoc, Iso.inv_hom_id] }
    exact ⟨1, ⟨rG⟩⟩
  have hSum_inAdd : ∀ (n : ℕ) (Fs : Fin n → RightMod Λ), (∀ i, InAdd G (Fs i)) → InAdd G (⨁ Fs) := by
    intro n
    induction n with
    | zero =>
      intro Fs _
      have hZ : IsZero (⨁ Fs) := by
        rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
      let r0 : Retract (⨁ Fs) (finPower G 0) :=
        { i := 0, r := 0, retract := hZ.eq_of_src _ _ }
      exact ⟨0, ⟨r0⟩⟩
    | succ n ih =>
      intro Fs hFs
      let Fs' : Fin n → RightMod Λ := fun i => Fs i.castSucc
      have h1 : InAdd G (⨁ Fs') := ih Fs' (fun i => hFs i.castSucc)
      have h2 : InAdd G (Fs (Fin.last n)) := hFs (Fin.last n)
      obtain ⟨k, ⟨rB⟩⟩ := biprod_mem_inAdd h1 h2
      let e : (⨁ Fs') ⊞ Fs (Fin.last n) ≅ ⨁ Fs :=
        { hom := biprod.desc (biproduct.desc fun i => biproduct.ι Fs i.castSucc)
            (biproduct.ι Fs (Fin.last n))
          inv := biproduct.desc (Fin.lastCases biprod.inr (fun i => biproduct.ι Fs' i ≫ biprod.inl))
          hom_inv_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biproduct.hom_ext'; intro i
              rw [biproduct.ι_desc_assoc, biproduct.ι_desc, Fin.lastCases_castSucc, Category.comp_id]
            · rw [biprod.inr_desc_assoc, biproduct.ι_desc, Fin.lastCases_last, Category.comp_id]
          inv_hom_id := by
            apply biproduct.hom_ext'; intro i
            rw [biproduct.ι_desc_assoc]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.lastCases_last, biprod.inr_desc, Category.comp_id]
            · rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, biproduct.ι_desc, Category.comp_id] }
      let rF : Retract (⨁ Fs) (finPower G k) :=
        { i := e.inv ≫ rB.i, r := rB.r ≫ e.hom,
          retract := by rw [Category.assoc, ← Category.assoc rB.i, rB.retract, Category.id_comp, Iso.inv_hom_id] }
      exact ⟨k, ⟨rF⟩⟩
  obtain ⟨k, ⟨rSum⟩⟩ := hSum_inAdd m Xs hXs_inAdd
  let rM : Retract M (finPower G k) :=
    { i := eM.hom ≫ rSum.i, r := rSum.r ≫ eM.inv,
      retract := by rw [Category.assoc, ← Category.assoc rSum.i, rSum.retract, Category.id_comp, Iso.hom_inv_id] }
  exact ⟨k, ⟨rM⟩⟩

end Helpers

/-! ### 2. Theorem A & Corollary B (`MainExactSplit` and `MainExactAlgClosed`) -/

/-- First half of Theorem A: produces the injective cogenerator `I`, finiteness & count of
`ind 𝒫(E)`, and `ExactK0 E ≃+ (Fin n → ℤ)` via the Morita embedding and `resolvingCountingSplit_main`. -/
private theorem mainExactSplit_firstHalf
    (k : Type u) [Field k]
    (C : Type v) [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : Statement.ExactStructure C) (P : C)
    (hGen : IsProjectiveGenerator E P)
    (hDual : IsDualizingVariety k C)
    (hSplitProj : ∀ Q : C, E.IsProjective Q → Statement.IsIndecomposable Q → IsSplitEnd k Q)
    (hSplitInj : ∀ J : C, E.IsInjective J → Statement.IsIndecomposable J → IsSplitEnd k J) :
    (∃ I : C, IsInjectiveCogenerator E I) ∧
    ∃ n : ℕ,
      Finite (IndClasses E.IsProjective) ∧
      Nat.card (IndClasses E.IsProjective) = n ∧
      Nonempty (ExactK0 E ≃+ (Fin n → ℤ)) := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  let 𝒳 : ObjectProperty (RightMod (End P)) := MoritaImage P
  have hMor := moritaImage_isResolving_and_reflects (k := k) E hGen
  have hRes : IsResolving 𝒳 := hMor.1
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒳).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
  let : Linear k 𝒳.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒳
  let eqv := moritaEquiv (k := k) E hGen
  have : eqv.functor.Additive := moritaEquiv_functor_additive E hGen
  have : eqv.functor.Linear k :=
    { map_smul := fun {X Y} f c => by
        apply ObjectProperty.hom_ext
        change (moritaFunctor k P).map (c • f) = c • (moritaFunctor k P).map f
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        apply MoritaHom.ext
        change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp] }
  have hDual𝒳 : IsDualizingVariety k 𝒳.FullSubcategory :=
    (isDualizingVariety_iff_of_linearEquiv (k := k) eqv).mp hDual
  have hCF : Statement.IsContravariantlyFinite 𝒳 :=
    isContravariantlyFinite_of_isDualizingVariety (k := k)
      (hRes.2.1 _ (fgModuleCat_projective_of_module_projective _)) hDual𝒳
  have hSplitEndP : IsSplitAlgebra k (End P) :=
    isSplitAlgebra_end_of_projective_splitEnd E hGen hSplitProj
  obtain ⟨D⟩ := SplitData.ofIsSplitAlgebra hSplitEndP
  have hSplitInj𝒳 : ∀ J : RightMod (End P),
      IsSubcatInjective 𝒳 J → Statement.IsIndecomposable J → IsSplitEnd k J := by
    intro J hJ hInd
    obtain ⟨X, ⟨eX⟩⟩ := (moritaImage_iff (k := k) P J).mp hJ.1
    have hFX_inj : IsSubcatInjective 𝒳 ((moritaFunctor k P).obj X) :=
      isSubcatInjective_closedUnderIso.of_iso eX hJ
    have hX_inj : E.IsInjective X :=
      (isInjective_iff_of_exactEquiv eqv hMor.2 X).mpr hFX_inj
    have hFX_ind : Statement.IsIndecomposable ((moritaFunctor k P).obj X) :=
      isIndecomposable_of_iso eX hInd
    have hX_ind : Statement.IsIndecomposable X :=
      (isIndecomposable_iff_of_equiv eqv X).mpr hFX_ind
    have hSplitFX : IsSplitEnd k ((moritaFunctor k P).obj X) :=
      (isSplitEnd_moritaFunctor_iff (k := k) E hGen X).mp (hSplitInj X hX_inj hX_ind)
    exact isSplitEnd_of_iso eX.symm hSplitFX
  obtain ⟨⟨Imod, hImod_inj, hImod_cogen, _⟩, _, ⟨eK0𝒳⟩⟩ :=
    resolvingCountingSplit_main hSplitEndP D 𝒳 hRes hCF hSplitInj𝒳
  -- 1. Transport `Imod` back along `eqv.inverse` to an injective cogenerator `I : C`.
  have hImem : 𝒳 Imod := hImod_inj.1
  let I : C := eqv.inverse.obj ⟨Imod, hImem⟩
  have hI_inj : E.IsInjective I := by
    refine (isInjective_iff_of_exactEquiv eqv hMor.2 I).mpr ?_
    exact isSubcatInjective_closedUnderIso.of_iso
      (𝒳.ι.mapIso (eqv.counitIso.app ⟨Imod, hImem⟩)).symm hImod_inj
  have hPowI : ∀ n : ℕ, ∃ (hPn : 𝒳 (finPower Imod n)),
      Nonempty (eqv.inverse.obj ⟨finPower Imod n, hPn⟩ ≅ finPower I n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨𝒳.prop_of_isZero (isZero_zero _),
        ⟨(eqv.inverse.map_isZero (show IsZero (⟨0, _⟩ : 𝒳.FullSubcategory) from by
          rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext; simp)).iso (isZero_zero C)⟩⟩
    | succ n ih =>
      obtain ⟨hPn, ⟨ePn⟩⟩ := ih
      have hSucc : 𝒳 (finPower Imod n ⊞ Imod) :=
        𝒳.prop_X₂_of_shortExact
          (ShortComplex.Splitting.shortExact
            (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPn hImem
      let eBipSub : (⟨finPower Imod n ⊞ Imod, hSucc⟩ : 𝒳.FullSubcategory) ≅
          ⟨finPower Imod n, hPn⟩ ⊞ ⟨Imod, hImem⟩ :=
        { hom := biprod.lift (ObjectProperty.homMk biprod.fst) (ObjectProperty.homMk biprod.snd)
          inv := biprod.desc (ObjectProperty.homMk biprod.inl) (ObjectProperty.homMk biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc]; apply ObjectProperty.hom_ext
            change biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _
            exact biprod.total
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                apply ObjectProperty.hom_ext; exact biprod.inl_fst
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                apply ObjectProperty.hom_ext; exact biprod.inl_snd
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                apply ObjectProperty.hom_ext; exact biprod.inr_fst
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                apply ObjectProperty.hom_ext; exact biprod.inr_snd }
      let eInvBip : eqv.inverse.obj (⟨finPower Imod n, hPn⟩ ⊞ ⟨Imod, hImem⟩) ≅
          eqv.inverse.obj ⟨finPower Imod n, hPn⟩ ⊞ eqv.inverse.obj ⟨Imod, hImem⟩ :=
        { hom := biprod.lift (eqv.inverse.map biprod.fst) (eqv.inverse.map biprod.snd)
          inv := biprod.desc (eqv.inverse.map biprod.inl) (eqv.inverse.map biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc, ← eqv.inverse.map_comp, ← eqv.inverse.map_comp,
              ← eqv.inverse.map_add, biprod.total, eqv.inverse.map_id]
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← eqv.inverse.map_comp, biprod.inl_fst,
                  eqv.inverse.map_id, Category.comp_id, biprod.inl_fst]
              · rw [Category.assoc, biprod.lift_snd, ← eqv.inverse.map_comp, biprod.inl_snd,
                  eqv.inverse.map_zero, Category.comp_id, biprod.inl_snd]
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← eqv.inverse.map_comp, biprod.inr_fst,
                  eqv.inverse.map_zero, Category.comp_id, biprod.inr_fst]
              · rw [Category.assoc, biprod.lift_snd, ← eqv.inverse.map_comp, biprod.inr_snd,
                  eqv.inverse.map_id, Category.comp_id, biprod.inr_snd] }
      exact ⟨hSucc, ⟨eqv.inverse.mapIso eBipSub ≪≫ eInvBip ≪≫ biprod.mapIso ePn (Iso.refl I)⟩⟩
  have hI_cogen : IsInjectiveCogenerator E I := by
    refine ⟨hI_inj, fun X => ?_⟩
    obtain ⟨m, S, hS, hS1, hS2, hS3⟩ :=
      hImod_cogen ((moritaFunctor k P).obj X) (moritaFunctor_mem_moritaImage P X)
    obtain ⟨hPm, ⟨ePm⟩⟩ := hPowI m
    let I' : C := eqv.inverse.obj ⟨finPower Imod m, hPm⟩
    let Z : C := eqv.inverse.obj ⟨S.X₃, hS3⟩
    have hI'_inAdd : InAdd I I' :=
      ⟨m, ⟨{ i := ePm.hom, r := ePm.inv, retract := ePm.hom_inv_id }⟩⟩
    let fSub : eqv.functor.obj X ⟶ eqv.functor.obj I' :=
      ObjectProperty.homMk (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
        (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv
    let gSub : eqv.functor.obj I' ⟶ eqv.functor.obj Z :=
      (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom ≫
        ObjectProperty.homMk (eqToHom hS2.symm ≫ S.g) ≫
        (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv
    let iC : X ⟶ I' := eqv.fullyFaithfulFunctor.preimage fSub
    let pC : I' ⟶ Z := eqv.fullyFaithfulFunctor.preimage gSub
    have hinvI : (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
        (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom = 𝟙 (finPower Imod m) :=
      congrArg (fun τ : (⟨finPower Imod m, hPm⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Imod m, hPm⟩ => τ.hom)
        (Iso.inv_hom_id (eqv.counitIso.app ⟨finPower Imod m, hPm⟩))
    have hinvZ : (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom ≫
        (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom = 𝟙 S.X₃ :=
      congrArg (fun τ : (⟨S.X₃, hS3⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hS3⟩ => τ.hom)
        (Iso.inv_hom_id (eqv.counitIso.app ⟨S.X₃, hS3⟩))
    have hip : iC ≫ pC = 0 := eqv.fullyFaithfulFunctor.map_injective (by
      rw [eqv.functor.map_comp, eqv.functor.map_zero,
        eqv.fullyFaithfulFunctor.map_preimage, eqv.fullyFaithfulFunctor.map_preimage]
      apply ObjectProperty.hom_ext
      change ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
          (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom) ≫
        ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫
          (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) = 0
      have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
          ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
            (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom) ≫
          (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom = 0 := by
        rw [hinvI, Category.id_comp]
        simp [Category.assoc, S.zero_assoc]
      simpa only [Category.assoc] using hcomp)
    have hConf : E.Conflation (ShortComplex.mk iC pC hip) := by
      rw [hMor.2]
      let eS : ((ShortComplex.mk iC pC hip).map eqv.functor).map 𝒳.ι ≅ S :=
        ShortComplex.isoMk
          (eqToIso hS1.symm)
          (𝒳.ι.mapIso (eqv.counitIso.app ⟨finPower Imod m, hPm⟩) ≪≫ eqToIso hS2.symm)
          (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₃, hS3⟩))
          (by
            change eqToHom hS1.symm ≫ S.f =
              (eqv.functor.map iC).hom ≫
                (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm
            rw [eqv.fullyFaithfulFunctor.map_preimage]
            change eqToHom hS1.symm ≫ S.f =
              ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom) ≫
              (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm
            have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
                  (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom) ≫
                eqToHom hS2.symm = eqToHom hS1.symm ≫ S.f := by
              rw [hinvI, Category.id_comp]; simp [Category.assoc]
            simpa only [Category.assoc] using hcomp.symm)
          (by
            change ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
              (eqv.functor.map pC).hom ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
            rw [eqv.fullyFaithfulFunctor.map_preimage]
            change ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
              ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫
                (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) ≫
              (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
            rw [Category.assoc, Category.assoc, Category.assoc, hinvZ, Category.comp_id])
      exact ShortComplex.shortExact_of_iso eS.symm hS
    exact ⟨I', iC, hI'_inAdd, ⟨Z, pC, hip, hConf⟩⟩
  -- 2. Transport `IndClasses E.IsProjective` and `ExactK0 E`.
  have hProjEq : IsSubcatProjective 𝒳 = isRightProj (End P) :=
    isSubcatProjective_eq_isRightProj_of_isResolving hRes
  let eIndP : IndClasses E.IsProjective ≃ SubcatIndClasses (IsSubcatProjective 𝒳) :=
    indClassesEquivOfEquiv eqv (fun _ h => h.1) isSubcatProjective_closedUnderIso
      (fun Q => isProjective_iff_of_exactEquiv eqv hMor.2 Q)
  let eIndProj : IndClasses E.IsProjective ≃ SubcatIndClasses (isRightProj (End P)) :=
    eIndP.trans (Equiv.cast (congrArg SubcatIndClasses hProjEq))
  obtain ⟨hFinProj, hCardProj⟩ := nat_card_subcatIndClasses_isRightProj D
  have hFinE : Finite (IndClasses E.IsProjective) := Finite.of_equiv _ eIndProj.symm
  have hCardE : Nat.card (IndClasses E.IsProjective) = D.m :=
    (Nat.card_congr eIndProj).trans hCardProj
  let eK0E : ExactK0 E ≃+ (Fin D.m → ℤ) :=
    (exactK0EquivOfExactEquiv eqv hMor.2).trans eK0𝒳
  exact ⟨⟨I, hI_cogen⟩, D.m, hFinE, hCardE, ⟨eK0E⟩⟩

/-- **Theorem A (one-sided split version, Remark 5.19)**: assuming only that `End_C(P)` is a split
`k`-algebra (without assuming splitness of indecomposable injectives), `(C, E)` admits an
injective cogenerator `I` and `ExactK0 E` is finitely generated free abelian (`≃+ (Fin r → ℤ)`). -/
theorem mainExactOneSidedSplit : Statement.MainExactOneSidedSplit.{u, v} := by
  intro k _ C _ _ _ _ _ _ _ _ E P hGen hDual hSplitEndP
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  have : IsArtinianRing (End P)ᵐᵒᵖ := IsArtinianRing.of_finite k (End P)ᵐᵒᵖ
  let 𝒳 : ObjectProperty (RightMod (End P)) := MoritaImage P
  have hMor := moritaImage_isResolving_and_reflects (k := k) E hGen
  have hRes : IsResolving 𝒳 := hMor.1
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒳).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
  let : Linear k 𝒳.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒳
  let eqv := moritaEquiv (k := k) E hGen
  have : eqv.functor.Additive := moritaEquiv_functor_additive E hGen
  have : eqv.functor.Linear k :=
    { map_smul := fun {X Y} f c => by
        apply ObjectProperty.hom_ext
        change (moritaFunctor k P).map (c • f) = c • (moritaFunctor k P).map f
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        apply MoritaHom.ext
        change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp] }
  have hDual𝒳 : IsDualizingVariety k 𝒳.FullSubcategory :=
    (isDualizingVariety_iff_of_linearEquiv (k := k) eqv).mp hDual
  have hCF : Statement.IsContravariantlyFinite 𝒳 :=
    isContravariantlyFinite_of_isDualizingVariety (k := k)
      (hRes.2.1 _ (fgModuleCat_projective_of_module_projective _)) hDual𝒳
  obtain ⟨D⟩ := SplitData.ofIsSplitAlgebra hSplitEndP
  obtain ⟨EA⟩ := Approximations.exists_exact_approximation hSplitEndP 𝒳 hRes hCF
  let Imod : RightMod (End P) := EA.injCogen
  have hImod_inj : IsSubcatInjective 𝒳 Imod := EA.injCogen_isSubcatInjective hRes
  have hImem : 𝒳 Imod := hImod_inj.1
  let I : C := eqv.inverse.obj ⟨Imod, hImem⟩
  have hI_inj : E.IsInjective I := by
    refine (isInjective_iff_of_exactEquiv eqv hMor.2 I).mpr ?_
    exact isSubcatInjective_closedUnderIso.of_iso
      (𝒳.ι.mapIso (eqv.counitIso.app ⟨Imod, hImem⟩)).symm hImod_inj
  have hPowI : ∀ n : ℕ, ∃ (hPn : 𝒳 (finPower Imod n)),
      Nonempty (eqv.inverse.obj ⟨finPower Imod n, hPn⟩ ≅ finPower I n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨𝒳.prop_of_isZero (isZero_zero _),
        ⟨(eqv.inverse.map_isZero (show IsZero (⟨0, _⟩ : 𝒳.FullSubcategory) from by
          rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext; simp)).iso (isZero_zero C)⟩⟩
    | succ n ih =>
      obtain ⟨hPn, ⟨ePn⟩⟩ := ih
      have hSucc : 𝒳 (finPower Imod n ⊞ Imod) :=
        𝒳.prop_X₂_of_shortExact
          (ShortComplex.Splitting.shortExact
            (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPn hImem
      let eBipSub : (⟨finPower Imod n ⊞ Imod, hSucc⟩ : 𝒳.FullSubcategory) ≅
          ⟨finPower Imod n, hPn⟩ ⊞ ⟨Imod, hImem⟩ :=
        { hom := biprod.lift (ObjectProperty.homMk biprod.fst) (ObjectProperty.homMk biprod.snd)
          inv := biprod.desc (ObjectProperty.homMk biprod.inl) (ObjectProperty.homMk biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc]; apply ObjectProperty.hom_ext
            change biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _
            exact biprod.total
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                apply ObjectProperty.hom_ext; exact biprod.inl_fst
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                apply ObjectProperty.hom_ext; exact biprod.inl_snd
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                apply ObjectProperty.hom_ext; exact biprod.inr_fst
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                apply ObjectProperty.hom_ext; exact biprod.inr_snd }
      let eInvBip : eqv.inverse.obj (⟨finPower Imod n, hPn⟩ ⊞ ⟨Imod, hImem⟩) ≅
          eqv.inverse.obj ⟨finPower Imod n, hPn⟩ ⊞ eqv.inverse.obj ⟨Imod, hImem⟩ :=
        { hom := biprod.lift (eqv.inverse.map biprod.fst) (eqv.inverse.map biprod.snd)
          inv := biprod.desc (eqv.inverse.map biprod.inl) (eqv.inverse.map biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc, ← eqv.inverse.map_comp, ← eqv.inverse.map_comp,
              ← eqv.inverse.map_add, biprod.total, eqv.inverse.map_id]
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← eqv.inverse.map_comp, biprod.inl_fst,
                  eqv.inverse.map_id, Category.comp_id, biprod.inl_fst]
              · rw [Category.assoc, biprod.lift_snd, ← eqv.inverse.map_comp, biprod.inl_snd,
                  eqv.inverse.map_zero, Category.comp_id, biprod.inl_snd]
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← eqv.inverse.map_comp, biprod.inr_fst,
                  eqv.inverse.map_zero, Category.comp_id, biprod.inr_fst]
              · rw [Category.assoc, biprod.lift_snd, ← eqv.inverse.map_comp, biprod.inr_snd,
                  eqv.inverse.map_id, Category.comp_id, biprod.inr_snd] }
      exact ⟨hSucc, ⟨eqv.inverse.mapIso eBipSub ≪≫ eInvBip ≪≫ biprod.mapIso ePn (Iso.refl I)⟩⟩
  have hI_cogen : IsInjectiveCogenerator E I := by
    refine ⟨hI_inj, fun X => ?_⟩
    obtain ⟨m, S, hS, hS1, hS2, hS3⟩ :=
      EA.exists_inflation_injCogen hRes (moritaFunctor_mem_moritaImage (k := k) P X)
    obtain ⟨hPm, ⟨ePm⟩⟩ := hPowI m
    let I' : C := eqv.inverse.obj ⟨finPower Imod m, hPm⟩
    let Z : C := eqv.inverse.obj ⟨S.X₃, hS3⟩
    have hI'_inAdd : InAdd I I' :=
      ⟨m, ⟨{ i := ePm.hom, r := ePm.inv, retract := ePm.hom_inv_id }⟩⟩
    let fSub : eqv.functor.obj X ⟶ eqv.functor.obj I' :=
      ObjectProperty.homMk (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
        (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv
    let gSub : eqv.functor.obj I' ⟶ eqv.functor.obj Z :=
      (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom ≫
        ObjectProperty.homMk (eqToHom hS2.symm ≫ S.g) ≫
        (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv
    let iC : X ⟶ I' := eqv.fullyFaithfulFunctor.preimage fSub
    let pC : I' ⟶ Z := eqv.fullyFaithfulFunctor.preimage gSub
    have hinvI : (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
        (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom = 𝟙 (finPower Imod m) :=
      congrArg (fun τ : (⟨finPower Imod m, hPm⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Imod m, hPm⟩ => τ.hom)
        (Iso.inv_hom_id (eqv.counitIso.app ⟨finPower Imod m, hPm⟩))
    have hinvZ : (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom ≫
        (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom = 𝟙 S.X₃ :=
      congrArg (fun τ : (⟨S.X₃, hS3⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hS3⟩ => τ.hom)
        (Iso.inv_hom_id (eqv.counitIso.app ⟨S.X₃, hS3⟩))
    have hip : iC ≫ pC = 0 := eqv.fullyFaithfulFunctor.map_injective (by
      rw [eqv.functor.map_comp, eqv.functor.map_zero,
        eqv.fullyFaithfulFunctor.map_preimage, eqv.fullyFaithfulFunctor.map_preimage]
      apply ObjectProperty.hom_ext
      change ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
          (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom) ≫
        ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫
          (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) = 0
      have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
          ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
            (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom) ≫
          (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom = 0 := by
        rw [hinvI, Category.id_comp]; simp [Category.assoc, S.zero_assoc]
      simpa only [Category.assoc] using hcomp)
    have hConf : E.Conflation (ShortComplex.mk iC pC hip) := by
      rw [hMor.2]
      let eS : ((ShortComplex.mk iC pC hip).map eqv.functor).map 𝒳.ι ≅ S :=
        ShortComplex.isoMk (eqToIso hS1.symm)
          (𝒳.ι.mapIso (eqv.counitIso.app ⟨finPower Imod m, hPm⟩) ≪≫ eqToIso hS2.symm)
          (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₃, hS3⟩))
          (by
            change eqToHom hS1.symm ≫ S.f =
              (eqv.functor.map iC).hom ≫
                (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm
            rw [eqv.fullyFaithfulFunctor.map_preimage]
            change eqToHom hS1.symm ≫ S.f =
              ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom) ≫
              (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm
            have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).inv.hom ≫
                  (eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom) ≫
                eqToHom hS2.symm = eqToHom hS1.symm ≫ S.f := by
              rw [hinvI, Category.id_comp]; simp [Category.assoc]
            simpa only [Category.assoc] using hcomp.symm)
          (by
            change ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
              (eqv.functor.map pC).hom ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
            rw [eqv.fullyFaithfulFunctor.map_preimage]
            change ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
              ((eqv.counitIso.app ⟨finPower Imod m, hPm⟩).hom.hom ≫
                (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) ≫
              (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
            rw [Category.assoc, Category.assoc, Category.assoc, hinvZ, Category.comp_id])
      exact ShortComplex.shortExact_of_iso eS.symm hS
    exact ⟨I', iC, hI'_inAdd, ⟨Z, pC, hip, hConf⟩⟩
  let Idata : InAddSplitK0Data Imod := buildInAddSplitK0Data (k := k) Imod
  obtain ⟨⟨eK0𝒳⟩, _⟩ := EA.exactK0_free_and_rank_formula hRes D Idata
  let eK0E : ExactK0 E ≃+ SubcatExactK0 𝒳 := exactK0EquivOfExactEquiv eqv hMor.2
  exact ⟨⟨I, hI_cogen⟩, Module.finrank ℤ (SubcatExactK0 𝒳), ⟨eK0E.trans eK0𝒳⟩⟩

/-- **Theorem A & Corollary B (all fields, split version)**: `Statement.MainExactSplit`. -/
theorem mainExactSplit : Statement.MainExactSplit.{u, v} := by
  intro k _ C _ _ _ _ _ _ _ _ E P hGen hDual hSplitProj hSplitInj
  -- Forward half on `(C, E, P)`
  obtain ⟨⟨I, hCogen⟩, n, hFinP, hCardP, ⟨eK0⟩⟩ :=
    mainExactSplit_firstHalf k C E P hGen hDual hSplitProj hSplitInj
  -- Opposite half on `(Cᵒᵖ, exactStructureOp E, op I)`
  have : IsIdempotentComplete Cᵒᵖ := isIdempotentComplete_op
  have : ∀ X Y : Cᵒᵖ, Module.Finite k (X ⟶ Y) := module_finite_hom_op
  have hGenOp : IsProjectiveGenerator (exactStructureOp E) (op I) :=
    (exactStructureOp_isProjectiveGenerator_iff E I).mpr hCogen
  have hDualOp : IsDualizingVariety k Cᵒᵖ := isDualizingVariety_op k hDual
  have hSplitProjOp : ∀ Q : Cᵒᵖ, (exactStructureOp E).IsProjective Q →
      Statement.IsIndecomposable Q → IsSplitEnd k Q := fun Q hQ hInd => by
    have hQ' : E.IsInjective Q.unop :=
      (exactStructureOp_isProjective_iff E Q.unop).mp (by simpa using hQ)
    have hInd' : Statement.IsIndecomposable Q.unop :=
      (isIndecomposable_op_iff Q.unop).mp (by simpa using hInd)
    exact (isSplitEnd_op_iff k Q.unop).mpr (hSplitInj Q.unop hQ' hInd')
  have hSplitInjOp : ∀ J : Cᵒᵖ, (exactStructureOp E).IsInjective J →
      Statement.IsIndecomposable J → IsSplitEnd k J := fun J hJ hInd => by
    have hJ' : E.IsProjective J.unop :=
      (exactStructureOp_isInjective_iff E J.unop).mp (by simpa using hJ)
    have hInd' : Statement.IsIndecomposable J.unop :=
      (isIndecomposable_op_iff J.unop).mp (by simpa using hInd)
    exact (isSplitEnd_op_iff k J.unop).mpr (hSplitProj J.unop hJ' hInd')
  obtain ⟨_, m, hFinPop, hCardPop, ⟨eK0Op⟩⟩ :=
    mainExactSplit_firstHalf k Cᵒᵖ (exactStructureOp E) (op I)
      hGenOp hDualOp hSplitProjOp hSplitInjOp
  -- Transport `IndClasses (exactStructureOp E).IsProjective ≃ IndClasses E.IsInjective`
  let eOpI : IndClasses (exactStructureOp E).IsProjective ≃ IndClasses E.IsInjective :=
    indClassesOpProjectiveEquiv E
  have hFinI : Finite (IndClasses E.IsInjective) := Finite.of_equiv _ eOpI
  have hCardI : Nat.card (IndClasses E.IsInjective) = m :=
    (Nat.card_congr eOpI.symm).trans hCardPop
  -- Compare ranks of `K₀(E) ≃+ K₀(Eᵒᵖ)` to conclude `n = m`!
  have hnm : n = m :=
    fin_eq_of_addEquiv_pi_int (eK0.symm.trans ((exactK0OpEquiv E).trans eK0Op))
  exact ⟨⟨I, hCogen⟩, n, hFinP, hFinI, hCardP, hCardI.trans hnm.symm, ⟨eK0⟩⟩

/-- **Theorem A & Corollary B (all algebraically closed fields, arbitrary characteristic)**:
`Statement.MainExactAlgClosed`. -/
theorem mainExactAlgClosed : Statement.MainExactAlgClosed.{u, v} := by
  intro k _ _ C _ _ _ _ _ _ _ _ E P hGen hDual
  exact mainExactSplit k C E P hGen hDual
    (fun Q _ hInd => isSplitEnd_of_isAlgClosed Q hInd)
    (fun J _ hInd => isSplitEnd_of_isAlgClosed J hInd)

/-! ### 3. Resolving subcategory counting (`ExactCategoriesProjectiveInjectiveSplit` and `ExactCategoriesProjectiveInjectiveAlgClosed`) -/

/-- **Theorem 5.14 & Corollary 5.18 (all fields, split version)**: `Statement.ExactCategoriesProjectiveInjectiveSplit`. -/
theorem resolvingCountingSplit : Statement.ExactCategoriesProjectiveInjectiveSplit.{u} := by
  intro k _ Λ _ _ _ 𝒳 hsplit hRes hCF hSplitInj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒳).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
  have : EssentiallySmall.{u} 𝒳.FullSubcategory := essentiallySmall_fullSubcategory 𝒳
  have : IsIdempotentComplete 𝒳.FullSubcategory := isIdempotentComplete_fullSubcategory
  let : Linear k 𝒳.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒳
  have : ∀ X Y : 𝒳.FullSubcategory, Module.Finite k (X ⟶ Y) := module_finite_hom_fullSubcategory 𝒳
  let E : Statement.ExactStructure 𝒳.FullSubcategory := inheritedExactStructure (k := k) hRes.1
  have hConf : ∀ S : ShortComplex 𝒳.FullSubcategory, E.Conflation S ↔ (S.map 𝒳.ι).ShortExact :=
    inheritedExactStructure_conflation (k := k) hRes.1
  have : (CategoryTheory.Equivalence.refl (C := 𝒳.FullSubcategory)).functor.Additive :=
    { map_add := rfl }
  -- Projective generator `P := ⟨Λᵐᵒᵖ, hΛ_mem⟩` of `(𝒳.FullSubcategory, E)`
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hΛ_proj : Projective ΛMod := fgModuleCat_projective_of_module_projective ΛMod
  have hΛ_mem : 𝒳 ΛMod := hRes.2.1 ΛMod hΛ_proj
  let P : 𝒳.FullSubcategory := ⟨ΛMod, hΛ_mem⟩
  have hGen : IsProjectiveGenerator E P := by
    constructor
    · refine (isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf P).mpr ?_
      rw [isSubcatProjective_eq_isRightProj_of_isResolving hRes]
      exact hΛ_proj
    · intro X
      obtain ⟨n, p, hp⟩ := exists_epi_finPower_Λ X.obj
      have hPn_proj : Projective (finPower ΛMod n) := projective_finPower_Λ n
      have hPn_mem : 𝒳 (finPower ΛMod n) := hRes.2.1 _ hPn_proj
      have hKS : (ShortComplex.kernelSequence p).ShortExact := TauCeti.kernelSequence_shortExact p
      have hK_mem : 𝒳 (kernel p) := hRes.2.2 _ hKS hPn_mem X.property
      let P' : 𝒳.FullSubcategory := ⟨finPower ΛMod n, hPn_mem⟩
      have hP'_inAdd : InAdd P P' :=
        (inAdd_fullSubcategory_iff P P').mpr (finPower_mem_inAdd ΛMod n)
      let Ssub : ShortComplex 𝒳.FullSubcategory :=
        ShortComplex.mk (ObjectProperty.homMk (kernel.ι p) : (⟨kernel p, hK_mem⟩ : 𝒳.FullSubcategory) ⟶ P')
          (ObjectProperty.homMk p : P' ⟶ X)
          (by apply ObjectProperty.hom_ext; exact kernel.condition p)
      have hSsub_conf : E.Conflation Ssub := (hConf Ssub).mpr hKS
      exact ⟨P', ObjectProperty.homMk p, hP'_inAdd, ⟨⟨kernel p, hK_mem⟩, Ssub.f, Ssub.zero, hSsub_conf⟩⟩
  have hDual : IsDualizingVariety k 𝒳.FullSubcategory :=
    isDualizingVariety_of_resolving_contravariantlyFinite hRes hCF
  have hSplitProj : ∀ Q : 𝒳.FullSubcategory,
      E.IsProjective Q → Statement.IsIndecomposable Q → IsSplitEnd k Q := fun Q hQ hInd => by
    have hQsub : IsSubcatProjective 𝒳 Q.obj :=
      (isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf Q).mp hQ
    rw [isSubcatProjective_eq_isRightProj_of_isResolving hRes] at hQsub
    have : Projective Q.obj := hQsub
    have hInd' : Statement.IsIndecomposable Q.obj :=
      (isIndecomposable_iff_of_equiv (CategoryTheory.Equivalence.refl) Q).mp hInd
    exact (isSplitEnd_fullSubcategory_iff 𝒳 Q).mpr
      (isSplitEnd_of_projective_indecomposable hsplit Q.obj hInd')
  have hSplitInjSub : ∀ J : 𝒳.FullSubcategory,
      E.IsInjective J → Statement.IsIndecomposable J → IsSplitEnd k J := fun J hJ hInd => by
    have hJsub : IsSubcatInjective 𝒳 J.obj :=
      (isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf J).mp hJ
    have hInd' : Statement.IsIndecomposable J.obj :=
      (isIndecomposable_iff_of_equiv (CategoryTheory.Equivalence.refl) J).mp hInd
    exact (isSplitEnd_fullSubcategory_iff 𝒳 J).mpr (hSplitInj J.obj hJsub hInd')
  obtain ⟨⟨I, hI_inj, hI_cogen⟩, n, hFinP, hFinI, hCardP, hCardI, ⟨eK0⟩⟩ :=
    mainExactSplit k 𝒳.FullSubcategory E P hGen hDual hSplitProj hSplitInjSub
  -- Transport `I`, `IndClasses`, and `ExactK0` back to `RightMod Λ` via `CategoryTheory.Equivalence.refl`!
  let eIndP : IndClasses E.IsProjective ≃ SubcatIndClasses (IsSubcatProjective 𝒳) :=
    indClassesEquivOfEquiv (CategoryTheory.Equivalence.refl) (fun _ h => h.1) isSubcatProjective_closedUnderIso
      (fun Q => isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf Q)
  let eIndI : IndClasses E.IsInjective ≃ SubcatIndClasses (IsSubcatInjective 𝒳) :=
    indClassesEquivOfEquiv (CategoryTheory.Equivalence.refl) (fun _ h => h.1) isSubcatInjective_closedUnderIso
      (fun J => isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf J)
  let eK0Sub : SubcatExactK0 𝒳 ≃+ (Fin n → ℤ) :=
    (exactK0EquivOfExactEquiv (CategoryTheory.Equivalence.refl) hConf).symm.trans eK0
  refine ⟨⟨I.obj, (isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf I).mp hI_inj,
      fun X hX => ?_⟩,
    n,
    Finite.of_equiv _ eIndP,
    Finite.of_equiv _ eIndI,
    (Nat.card_congr eIndP.symm).trans hCardP,
    (Nat.card_congr eIndI.symm).trans hCardI,
    ⟨eK0Sub⟩⟩
  obtain ⟨I', i, hI'_inAdd, ⟨Z, p, hip, hS⟩⟩ := hI_cogen ⟨X, hX⟩
  exact ⟨I'.obj, (ShortComplex.mk i p hip).map 𝒳.ι, (hConf _).mp hS, rfl, rfl,
    (inAdd_fullSubcategory_iff I I').mp hI'_inAdd, Z.property⟩

/-- **Theorem 5.14 & Corollary 5.18 (all algebraically closed fields, arbitrary char)**:
`Statement.ExactCategoriesProjectiveInjectiveAlgClosed`. -/
theorem resolvingCountingAlgClosed : Statement.ExactCategoriesProjectiveInjectiveAlgClosed.{u} := by
  intro k _ _ Λ _ _ _ 𝒳 hRes hCF
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : ∀ X Y : RightMod Λ, Module.Finite k (X ⟶ Y) := module_finite_hom_rightMod (k := k)
  exact resolvingCountingSplit k Λ 𝒳 (isSplitAlgebra_of_isAlgClosed k Λ) hRes hCF
    (fun J _ hInd => isSplitEnd_of_isAlgClosed J hInd)

/-! ### 4. Theorem C: Auslander–Smalø equality (`AuslanderSmaloSplit` and `AuslanderSmaloAlgClosed`) -/

/-- **Theorem C (all fields, split version)**: `Statement.AuslanderSmaloSplit`. -/
theorem auslanderSmaloSplit : Statement.AuslanderSmaloSplit.{u} := by
  intro k _ Λ _ _ _ 𝒞 h𝒞 hFF hFinOr hSplitProj hSplitInj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒞.ContainsZero := h𝒞.2.1
  have : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
  have : 𝒞.IsStableUnderRetracts := h𝒞.2.2.2
  have : 𝒞.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1).isClosedUnderBinaryProducts
  have : EssentiallySmall.{u} 𝒞.FullSubcategory := essentiallySmall_fullSubcategory 𝒞
  have : IsIdempotentComplete 𝒞.FullSubcategory := isIdempotentComplete_fullSubcategory
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  have : ∀ X Y : 𝒞.FullSubcategory, Module.Finite k (X ⟶ Y) := module_finite_hom_fullSubcategory 𝒞
  let E : Statement.ExactStructure 𝒞.FullSubcategory := inheritedExactStructure (k := k) h𝒞
  have hConf : ∀ S : ShortComplex 𝒞.FullSubcategory, E.Conflation S ↔ (S.map 𝒞.ι).ShortExact :=
    inheritedExactStructure_conflation (k := k) h𝒞
  have : (CategoryTheory.Equivalence.refl (C := 𝒞.FullSubcategory)).functor.Additive :=
    { map_add := rfl }
  have hDual : IsDualizingVariety k 𝒞.FullSubcategory :=
    isDualizingVariety_of_functoriallyFinite h𝒞 hFF
  have hSplitProjSub : ∀ Q : 𝒞.FullSubcategory,
      E.IsProjective Q → Statement.IsIndecomposable Q → IsSplitEnd k Q := fun Q hQ hInd =>
    (isSplitEnd_fullSubcategory_iff 𝒞 Q).mpr
      (hSplitProj Q.obj ((isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf Q).mp hQ)
        ((isIndecomposable_iff_of_equiv (CategoryTheory.Equivalence.refl) Q).mp hInd))
  have hSplitInjSub : ∀ J : 𝒞.FullSubcategory,
      E.IsInjective J → Statement.IsIndecomposable J → IsSplitEnd k J := fun J hJ hInd =>
    (isSplitEnd_fullSubcategory_iff 𝒞 J).mpr
      (hSplitInj J.obj ((isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf J).mp hJ)
        ((isIndecomposable_iff_of_equiv (CategoryTheory.Equivalence.refl) J).mp hInd))
  let eIndP : IndClasses E.IsProjective ≃ SubcatIndClasses (IsSubcatProjective 𝒞) :=
    indClassesEquivOfEquiv (CategoryTheory.Equivalence.refl) (fun _ h => h.1) isSubcatProjective_closedUnderIso
      (fun Q => isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf Q)
  let eIndI : IndClasses E.IsInjective ≃ SubcatIndClasses (IsSubcatInjective 𝒞) :=
    indClassesEquivOfEquiv (CategoryTheory.Equivalence.refl) (fun _ h => h.1) isSubcatInjective_closedUnderIso
      (fun J => isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf J)
  rcases hFinOr with hFinP | hFinI
  · -- Case 1: `ind 𝒫(𝒞)` is finite → `(𝒞, E)` has a projective generator `P`!
    have hProjZero : IsSubcatProjective 𝒞 0 :=
      ⟨𝒞.prop_of_isZero (isZero_zero _), fun _ _ _ _ _ f => ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩
    have hProjBip : ∀ A B : RightMod Λ,
        IsSubcatProjective 𝒞 A → IsSubcatProjective 𝒞 B → IsSubcatProjective 𝒞 (A ⊞ B) :=
      fun A B ⟨hA, hLA⟩ ⟨hB, hLB⟩ =>
        ⟨𝒞.prop_X₂_of_shortExact
            (ShortComplex.Splitting.shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct A B))
            hA hB,
         fun S hS h₁ h₂ h₃ f => by
          obtain ⟨g₁, hg₁⟩ := hLA S hS h₁ h₂ h₃ (biprod.inl ≫ f)
          obtain ⟨g₂, hg₂⟩ := hLB S hS h₁ h₂ h₃ (biprod.inr ≫ f)
          exact ⟨biprod.desc g₁ g₂, by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc, hg₁]
            · rw [biprod.inr_desc_assoc, hg₂]⟩⟩
    have hProjRet : (IsSubcatProjective 𝒞).IsStableUnderRetracts :=
      { of_retract := fun r ⟨hY, hLY⟩ =>
          ⟨𝒞.prop_of_retract r hY, fun S hS h₁ h₂ h₃ f => by
            obtain ⟨g, hg⟩ := hLY S hS h₁ h₂ h₃ (r.r ≫ f)
            exact ⟨r.i ≫ g, by rw [Category.assoc, hg, ← Category.assoc, r.retract, Category.id_comp]⟩⟩ }
    obtain ⟨Pmod, hPmod, hPmod_gen⟩ := exists_additiveGen_of_finite_indClasses (k := k)
      isSubcatProjective_closedUnderIso hProjZero hProjBip hProjRet hFinP
    let P : 𝒞.FullSubcategory := ⟨Pmod, hPmod.1⟩
    have hGen : IsProjectiveGenerator E P := by
      refine ⟨(isProjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf P).mpr hPmod, fun X => ?_⟩
      obtain ⟨Q, S, hS, hS1, hS2, hQ_proj, hS3⟩ :=
        enoughProjectives_of_covariantlyFinite k h𝒞 hFF.2 X.obj X.property
      subst hS2
      let Qsub : 𝒞.FullSubcategory := ⟨S.X₂, hQ_proj.1⟩
      have hQ_inAdd : InAdd P Qsub := (inAdd_fullSubcategory_iff P Qsub).mpr (hPmod_gen S.X₂ hQ_proj)
      let Ssub : ShortComplex 𝒞.FullSubcategory :=
        ShortComplex.mk (ObjectProperty.homMk S.f : (⟨S.X₁, hS1⟩ : 𝒞.FullSubcategory) ⟶ Qsub)
          (ObjectProperty.homMk (S.g ≫ eqToHom hS3) : Qsub ⟶ X)
          (by apply ObjectProperty.hom_ext; change S.f ≫ S.g ≫ eqToHom hS3 = 0
              rw [← Category.assoc, S.zero, Limits.zero_comp])
      have hIsoS : S ≅ Ssub.map 𝒞.ι :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hS3) (by simp [Ssub]) (by simp [Ssub])
      exact ⟨Qsub, Ssub.g, hQ_inAdd,
        ⟨⟨S.X₁, hS1⟩, Ssub.f, Ssub.zero, (hConf Ssub).mpr (ShortComplex.shortExact_of_iso hIsoS hS)⟩⟩
    obtain ⟨_, n, hFinPE, hFinIE, hCardPE, hCardIE, ⟨eK0⟩⟩ :=
      mainExactSplit k 𝒞.FullSubcategory E P hGen hDual hSplitProjSub hSplitInjSub
    exact ⟨n, Finite.of_equiv _ eIndP, Finite.of_equiv _ eIndI,
      (Nat.card_congr eIndP.symm).trans hCardPE,
      (Nat.card_congr eIndI.symm).trans hCardIE,
      ⟨(exactK0EquivOfExactEquiv (CategoryTheory.Equivalence.refl) hConf).symm.trans eK0⟩⟩
  · -- Case 2: `ind ℐ(𝒞)` is finite → `(𝒞, E)` has an injective cogenerator `I`, so `(𝒞ᵒᵖ, Eᵒᵖ)`
    -- has projective generator `op I`! Apply `mainExactSplit` to `(𝒞ᵒᵖ, Eᵒᵖ, op I)`!
    have hInjZero : IsSubcatInjective 𝒞 0 :=
      ⟨𝒞.prop_of_isZero (isZero_zero _), fun _ _ _ _ _ f => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩⟩
    have hInjBip : ∀ A B : RightMod Λ,
        IsSubcatInjective 𝒞 A → IsSubcatInjective 𝒞 B → IsSubcatInjective 𝒞 (A ⊞ B) :=
      fun A B ⟨hA, hLA⟩ ⟨hB, hLB⟩ =>
        ⟨𝒞.prop_X₂_of_shortExact
            (ShortComplex.Splitting.shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct A B))
            hA hB,
         fun S hS h₁ h₂ h₃ f => by
          obtain ⟨g₁, hg₁⟩ := hLA S hS h₁ h₂ h₃ (f ≫ biprod.fst)
          obtain ⟨g₂, hg₂⟩ := hLB S hS h₁ h₂ h₃ (f ≫ biprod.snd)
          exact ⟨biprod.lift g₁ g₂, by
            apply biprod.hom_ext
            · rw [Category.assoc, biprod.lift_fst, hg₁]
            · rw [Category.assoc, biprod.lift_snd, hg₂]⟩⟩
    have hInjRet : (IsSubcatInjective 𝒞).IsStableUnderRetracts :=
      { of_retract := fun r ⟨hY, hLY⟩ =>
          ⟨𝒞.prop_of_retract r hY, fun S hS h₁ h₂ h₃ f => by
            obtain ⟨g, hg⟩ := hLY S hS h₁ h₂ h₃ (f ≫ r.i)
            exact ⟨g ≫ r.r, by rw [← Category.assoc, hg, Category.assoc, r.retract, Category.comp_id]⟩⟩ }
    obtain ⟨Imod, hImod, hImod_gen⟩ := exists_additiveGen_of_finite_indClasses (k := k)
      isSubcatInjective_closedUnderIso hInjZero hInjBip hInjRet hFinI
    let I : 𝒞.FullSubcategory := ⟨Imod, hImod.1⟩
    have hCogen : IsInjectiveCogenerator E I := by
      refine ⟨(isInjective_iff_of_exactEquiv (CategoryTheory.Equivalence.refl) hConf I).mpr hImod, fun X => ?_⟩
      obtain ⟨J, S, hS, hS1, hS2, hJ_inj, hS3⟩ :=
        enoughInjectives_of_contravariantlyFinite k h𝒞 hFF.1 X.obj X.property
      subst hS2
      let Jsub : 𝒞.FullSubcategory := ⟨S.X₂, hJ_inj.1⟩
      have hJ_inAdd : InAdd I Jsub := (inAdd_fullSubcategory_iff I Jsub).mpr (hImod_gen S.X₂ hJ_inj)
      let Ssub : ShortComplex 𝒞.FullSubcategory :=
        ShortComplex.mk (ObjectProperty.homMk (eqToHom hS1.symm ≫ S.f) : X ⟶ Jsub)
          (ObjectProperty.homMk S.g : Jsub ⟶ ⟨S.X₃, hS3⟩)
          (by apply ObjectProperty.hom_ext; change (eqToHom hS1.symm ≫ S.f) ≫ S.g = 0
              rw [Category.assoc, S.zero, Limits.comp_zero])
      have hIsoS : S ≅ Ssub.map 𝒞.ι :=
        ShortComplex.isoMk (eqToIso hS1) (Iso.refl _) (Iso.refl _) (by simp [Ssub]) (by simp [Ssub])
      exact ⟨Jsub, Ssub.f, hJ_inAdd,
        ⟨⟨S.X₃, hS3⟩, Ssub.g, Ssub.zero, (hConf Ssub).mpr (ShortComplex.shortExact_of_iso hIsoS hS)⟩⟩
    have : IsIdempotentComplete 𝒞.FullSubcategoryᵒᵖ := isIdempotentComplete_op
    have : ∀ X Y : 𝒞.FullSubcategoryᵒᵖ, Module.Finite k (X ⟶ Y) := module_finite_hom_op
    have hGenOp : IsProjectiveGenerator (exactStructureOp E) (op I) :=
      (exactStructureOp_isProjectiveGenerator_iff E I).mpr hCogen
    have hDualOp : IsDualizingVariety k 𝒞.FullSubcategoryᵒᵖ := isDualizingVariety_op k hDual
    have hSplitProjOp : ∀ Q : 𝒞.FullSubcategoryᵒᵖ, (exactStructureOp E).IsProjective Q →
        Statement.IsIndecomposable Q → IsSplitEnd k Q := fun Q hQ hInd =>
      (isSplitEnd_op_iff k Q.unop).mpr
        (hSplitInjSub Q.unop ((exactStructureOp_isProjective_iff E Q.unop).mp (by simpa using hQ))
          ((isIndecomposable_op_iff Q.unop).mp (by simpa using hInd)))
    have hSplitInjOp : ∀ J : 𝒞.FullSubcategoryᵒᵖ, (exactStructureOp E).IsInjective J →
        Statement.IsIndecomposable J → IsSplitEnd k J := fun J hJ hInd =>
      (isSplitEnd_op_iff k J.unop).mpr
        (hSplitProjSub J.unop ((exactStructureOp_isInjective_iff E J.unop).mp (by simpa using hJ))
          ((isIndecomposable_op_iff J.unop).mp (by simpa using hInd)))
    obtain ⟨_, n, hFinPop, hFinIop, hCardPop, hCardIop, ⟨eK0Op⟩⟩ :=
      mainExactSplit k 𝒞.FullSubcategoryᵒᵖ (exactStructureOp E) (op I)
        hGenOp hDualOp hSplitProjOp hSplitInjOp
    let eOpP : IndClasses (exactStructureOp E).IsInjective ≃ SubcatIndClasses (IsSubcatProjective 𝒞) :=
      (indClassesOpInjectiveEquiv E).trans eIndP
    let eOpI : IndClasses (exactStructureOp E).IsProjective ≃ SubcatIndClasses (IsSubcatInjective 𝒞) :=
      (indClassesOpProjectiveEquiv E).trans eIndI
    let eK0Sub : SubcatExactK0 𝒞 ≃+ (Fin n → ℤ) :=
      ((exactK0EquivOfExactEquiv (CategoryTheory.Equivalence.refl) hConf).symm.trans (exactK0OpEquiv E)).trans eK0Op
    exact ⟨n, Finite.of_equiv _ eOpP, Finite.of_equiv _ eOpI,
      (Nat.card_congr eOpP.symm).trans hCardIop,
      (Nat.card_congr eOpI.symm).trans hCardPop,
      ⟨eK0Sub⟩⟩

/-- **Theorem C (all algebraically closed fields, arbitrary char)**:
`Statement.AuslanderSmaloAlgClosed`. -/
theorem auslanderSmaloAlgClosed : Statement.AuslanderSmaloAlgClosed.{u} := by
  intro k _ _ Λ _ _ _ 𝒞 h𝒞 hFF hFinOr
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : ∀ X Y : RightMod Λ, Module.Finite k (X ⟶ Y) := module_finite_hom_rightMod (k := k)
  exact auslanderSmaloSplit k Λ 𝒞 h𝒞 hFF hFinOr
    (fun Q _ hInd => isSplitEnd_of_isAlgClosed Q hInd)
    (fun J _ hInd => isSplitEnd_of_isAlgClosed J hInd)

end ExactCategoriesProjectiveInjective.Exact
