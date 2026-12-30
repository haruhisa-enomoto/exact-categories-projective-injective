module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.Algebra.Homology.ShortComplex.Pushout
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ExactCategoriesProjectiveInjective.Exact.MoritaEmbedding
public import ExactCategoriesProjectiveInjective.Modules.DualityAndK0
public import ExactCategoriesProjectiveInjective.Modules.RadicalAndCover
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.Algebra.Category.FGModuleCat.Approximation
public import TauCeti.Algebra.Category.FGModuleCat.Approximation.Special
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.Algebra.Homology.Ext.Efface
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Wakamatsu
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal
public import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Dualizing `k`-varieties, Theorem 2.4, and Auslander–Smalø enough projectives/injectives

This module proves Theorem 2.4 (`Statement.DualizingCharacterizations`) over an arbitrary field `k`
and establishes the enough-projectives / enough-injectives criteria for covariantly /
contravariantly finite extension- and summand-closed subcategories of `RightMod Λ`:

1. **Approximation bridge & Smalø's extension lemma**:
   - Equivalence between `Statement.IsRightApproximation` / `IsLeftApproximation` and TauCeti's
     approximation predicates, plus `ObjectProperty.IsARResolving` from `Statement.IsResolving`.
   - `InAdd T` is functorially finite in `RightMod Λ`.
   - Smalø's extension lemma (`isCovariantlyFinite_extStep` and `isContravariantlyFinite_extStep`)
     and retract-closure stability of functorial finiteness.
2. **Enough `Ext`-projectives & `Ext`-injectives** (Auslander–Smalø 1981 / Mohamed 2009):
   - Every extension- and summand-closed covariantly finite `𝒞 ⊆ RightMod Λ` has enough
     `Ext`-projectives (`enoughProjectives_of_covariantlyFinite`).
   - Dually, every extension- and summand-closed contravariantly finite `𝒞 ⊆ RightMod Λ` has
     enough `Ext`-injectives (`enoughInjectives_of_contravariantlyFinite`).
3. **Dualizing `k`-varieties (`c2 → c1` and `c1 → c5`)**:
   - Under weak kernels (resp. weak cokernels), `IsFinitelyPresentedContra k` (resp.
     `IsFinitelyPresentedCo k`) is closed under pointwise kernels, cokernels, and binary
     biproducts.
   - `isDualizingVariety_of_functoriallyFinite`: every functorially finite extension- and
     summand-closed `𝒞 ⊆ RightMod Λ` is a dualizing `k`-variety.
   - `isContravariantlyFinite_of_isDualizingVariety` (Lemma 2.5): if `𝒳 ⊆ RightMod Λ` is
     resolving and `𝒳.FullSubcategory` is a dualizing `k`-variety, then `𝒳` is contravariantly
     finite.
4. **Syzygy descent (`c3 → c5`, Lemma 2.6 & Proposition 2.7)**:
   - `syzygy_descent` and `isContravariantlyFinite_of_hasWeakKernels_enoughInjectives`.
5. **Simple approximations, Loewy filtration, and Theorem 2.4 (`c5 → c6 → c4 → c5' → c2`)**:
   - `dualizingCharacterizations : Statement.DualizingCharacterizations`.
   - `isDualizingVariety_of_resolving_contravariantlyFinite`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Exact

open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules ExactCategoriesProjectiveInjective.Bimodule

universe u v

/-! ### 1. Approximation bridge, `InAdd` functorial finiteness, and Smalø's extension lemma -/

section ApproxAndSmalo

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- Bridge between `Statement.IsRightApproximation` and `ObjectProperty.IsRightApproximation`. -/
theorem isRightApproximation_iff_tauCeti {C : Type*} [Category* C] (𝒞 : ObjectProperty C)
    {U M : C} (f : U ⟶ M) :
    Statement.IsRightApproximation 𝒞 f ↔ 𝒞.IsRightApproximation f :=
  ObjectProperty.isRightApproximation_iff.symm

/-- Bridge between `Statement.IsLeftApproximation` and `ObjectProperty.IsLeftApproximation`. -/
theorem isLeftApproximation_iff_tauCeti {C : Type*} [Category* C] (𝒞 : ObjectProperty C)
    {M U : C} (f : M ⟶ U) :
    Statement.IsLeftApproximation 𝒞 f ↔ 𝒞.IsLeftApproximation f :=
  ObjectProperty.isLeftApproximation_iff.symm

/-- Every `M : RightMod Λ` admits a surjection from `finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n`. -/
theorem exists_epi_finPower_Λ [IsNoetherianRing Λᵐᵒᵖ] (M : RightMod Λ) :
    ∃ (n : ℕ) (p : finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n ⟶ M), Epi p := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family (R := Λᵐᵒᵖ)).mp
    (Module.Finite.fg_top (R := Λᵐᵒᵖ) (M := M.obj))
  have hAux : ∀ (m : ℕ) (w : Fin m → M.obj),
      ∃ p : finPower ΛMod m ⟶ M,
        ∀ x : M.obj, x ∈ Submodule.span Λᵐᵒᵖ (Set.range w) → ∃ y, p.hom.hom y = x := by
    intro m
    induction m with
    | zero =>
      intro w
      refine ⟨0, fun x hx => ?_⟩
      have hrange : Set.range w = ∅ := Set.range_eq_empty w
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hx
      exact ⟨0, by rw [hx]; rfl⟩
    | succ m ih =>
      intro w
      obtain ⟨p₀, hp₀⟩ := ih (Fin.init w)
      let p₁ : ΛMod ⟶ M := FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ M.obj (w (Fin.last m)))
      let p : finPower ΛMod (m + 1) ⟶ M := biprod.desc p₀ p₁
      refine ⟨p, fun x hx => ?_⟩
      have hspan : Submodule.span Λᵐᵒᵖ (Set.range w) ≤
          Submodule.span Λᵐᵒᵖ (Set.range (Fin.init w)) ⊔ Submodule.span Λᵐᵒᵖ {w (Fin.last m)} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp [Fin.init]⟩)
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp (hspan hx)
      obtain ⟨y₀, hy₀⟩ := hp₀ x₀ hx₀
      rw [Submodule.mem_span_singleton] at hx₁
      obtain ⟨a, rfl⟩ := hx₁
      dsimp only [finPower]
      let p' : finPower ΛMod m ⊞ ΛMod ⟶ M := p
      let y : (finPower ΛMod m ⊞ ΛMod).obj :=
        (biprod.inl (X := finPower ΛMod m) (Y := ΛMod)).hom.hom y₀ +
          (biprod.inr (X := finPower ΛMod m) (Y := ΛMod)).hom.hom a
      refine ⟨y, ?_⟩
      change p'.hom.hom ((biprod.inl (X := finPower ΛMod m) (Y := ΛMod)).hom.hom y₀ +
          (biprod.inr (X := finPower ΛMod m) (Y := ΛMod)).hom.hom a) = _
      rw [map_add]
      have h0 := congrArg (fun f : finPower ΛMod m ⟶ M => f.hom.hom y₀) (biprod.inl_desc p₀ p₁)
      have h1 := congrArg (fun f : ΛMod ⟶ M => f.hom.hom a) (biprod.inr_desc p₀ p₁)
      change p'.hom.hom ((biprod.inl (X := finPower ΛMod m) (Y := ΛMod)).hom.hom y₀) =
        p₀.hom.hom y₀ at h0
      change p'.hom.hom ((biprod.inr (X := finPower ΛMod m) (Y := ΛMod)).hom.hom a) =
        p₁.hom.hom a at h1
      rw [h0, h1, hy₀]
      rfl
  obtain ⟨p, hp⟩ := hAux n v
  refine ⟨n, p, ConcreteCategory.epi_of_surjective p fun x => hp x (by rw [hv]; trivial)⟩

/-- `finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n` is projective in `RightMod Λ`. -/
theorem projective_finPower_Λ [IsNoetherianRing Λᵐᵒᵖ] (n : ℕ) :
    Projective (finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hΛ : Projective ΛMod := fgModuleCat_projective_of_module_projective ΛMod
  induction n with
  | zero => exact Projective.mk fun f e _ => ⟨0, (isZero_zero _).eq_of_src _ _⟩
  | succ n ih =>
    have : Projective (finPower ΛMod n) := ih
    exact Projective.mk fun {A B} f e _ =>
      let f' : finPower ΛMod n ⊞ ΛMod ⟶ B := f
      ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ f') e)
        (Projective.factorThru (biprod.inr ≫ f') e), by
        change biprod.desc _ _ ≫ e = f'
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, Projective.factorThru_comp]
        · rw [biprod.inr_desc_assoc, Projective.factorThru_comp]⟩

/-- `finPower (DΛ k Λ) n` is injective in `RightMod Λ`. -/
theorem injective_finPower_DΛ [IsNoetherianRing Λᵐᵒᵖ] (n : ℕ) :
    Injective (finPower (DΛ k Λ) n) := by
  induction n with
  | zero => exact Injective.mk fun f i _ => ⟨0, (isZero_zero _).eq_of_tgt _ _⟩
  | succ n ih =>
    have : Injective (finPower (DΛ k Λ) n) := ih
    exact Injective.mk fun {A B} f i _ =>
      let f' : A ⟶ finPower (DΛ k Λ) n ⊞ DΛ k Λ := f
      ⟨biprod.lift (Injective.factorThru (f' ≫ biprod.fst) i)
        (Injective.factorThru (f' ≫ biprod.snd) i), by
        change i ≫ biprod.lift _ _ = f'
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Injective.comp_factorThru]
        · rw [Category.assoc, biprod.lift_snd, Injective.comp_factorThru]⟩

/-- A resolving subcategory in `Statement.IsResolving` satisfies TauCeti's `IsARResolving`. -/
theorem isARResolving_of_isResolving [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳) :
    𝒳.IsARResolving := by
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  refine
    { exists_epi := fun M => by
        obtain ⟨n, p, hp⟩ := exists_epi_finPower_Λ M
        exact ⟨finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n, p,
          hRes.2.1 _ (projective_finPower_Λ n), hp⟩
      prop_X₁_of_shortExact := fun hS h₂ h₃ => hRes.2.2 _ hS h₂ h₃ }

/-- Helper: `Module.Finite k (X ⟶ Y)` in `RightMod Λ`. -/
theorem module_finite_hom_rightMod [IsNoetherianRing Λᵐᵒᵖ] (X Y : RightMod Λ) :
    Module.Finite k (X ⟶ Y) := by
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let : Module k X.obj := Module.compHom X.obj (algebraMap k Λᵐᵒᵖ)
  let : Module k Y.obj := Module.compHom Y.obj (algebraMap k Λᵐᵒᵖ)
  have : IsScalarTower k Λᵐᵒᵖ X.obj := isScalarTower_compHom k Λᵐᵒᵖ X.obj
  have : IsScalarTower k Λᵐᵒᵖ Y.obj := isScalarTower_compHom k Λᵐᵒᵖ Y.obj
  have : Module.Finite k X.obj := Module.Finite.trans Λᵐᵒᵖ X.obj
  have : Module.Finite k Y.obj := Module.Finite.trans Λᵐᵒᵖ Y.obj
  let incl : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj) :=
    { toFun := fun f =>
        { toFun := fun x => f.hom.hom x
          map_add' := f.hom.hom.map_add'
          map_smul' := fun c x => by
            change f.hom.hom (algebraMap k Λᵐᵒᵖ c • x) = algebraMap k Λᵐᵒᵖ c • f.hom.hom x
            exact f.hom.hom.map_smul' _ x }
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        apply LinearMap.ext; intro x
        change (algebraMap k Λᵐᵒᵖ c) • (f.hom.hom x) = c • (f.hom.hom x)
        rfl }
  have hinj : Function.Injective incl := fun f g h => by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact LinearMap.congr_fun h x
  exact Module.Finite.of_injective incl hinj

/-- `InAdd T` is closed under finite powers `finPower T n`. -/
theorem finPower_mem_inAdd {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (T : C) (n : ℕ) :
    InAdd T (finPower T n) :=
  ⟨n, ⟨Retract.refl _⟩⟩

/-- `InAdd T` is closed under binary biproducts. -/
theorem biprod_mem_inAdd {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {T A B : C} (hA : InAdd T A) (hB : InAdd T B) :
    InAdd T (A ⊞ B) := by
  have hPowAdd : ∀ m n : ℕ, Nonempty (finPower T m ⊞ finPower T n ≅ finPower T (m + n)) := by
    intro m n
    induction n with
    | zero =>
      refine ⟨biprod.mapIso (Iso.refl _) (Iso.refl _) ≪≫ ?_⟩
      exact { hom := biprod.fst, inv := biprod.inl,
              hom_inv_id := by
                apply biprod.hom_ext'
                · rw [biprod.inl_fst_assoc, Category.comp_id]
                  rfl
                · rw [biprod.inr_fst_assoc, Limits.zero_comp]; exact (isZero_zero _).eq_of_src _ _
              inv_hom_id := biprod.inl_fst }
    | succ n ih =>
      obtain ⟨e⟩ := ih
      let assocIso : finPower T m ⊞ (finPower T n ⊞ T) ≅ (finPower T m ⊞ finPower T n) ⊞ T :=
        { hom := biprod.lift (biprod.lift biprod.fst (biprod.snd ≫ biprod.fst)) (biprod.snd ≫ biprod.snd)
          inv := biprod.lift (biprod.fst ≫ biprod.fst) (biprod.lift (biprod.fst ≫ biprod.snd) biprod.snd)
          hom_inv_id := by
            apply biprod.hom_ext
            · simp
            · apply biprod.hom_ext <;> simp
          inv_hom_id := by
            apply biprod.hom_ext
            · apply biprod.hom_ext <;> simp
            · simp }
      exact ⟨assocIso ≪≫ biprod.mapIso e (Iso.refl T)⟩
  obtain ⟨m, ⟨rA⟩⟩ := hA
  obtain ⟨n, ⟨rB⟩⟩ := hB
  obtain ⟨e⟩ := hPowAdd m n
  let rAB : Retract (A ⊞ B) (finPower T (m + n)) :=
    { i := biprod.map rA.i rB.i ≫ e.hom
      r := e.inv ≫ biprod.map rA.r rB.r
      retract := by
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, rA.retract,
            Category.id_comp, Category.comp_id]
        · rw [biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc, rB.retract,
            Category.id_comp, Category.comp_id] }
  exact ⟨m + n, ⟨rAB⟩⟩

/-- `InAdd T` is contravariantly finite in `RightMod Λ`. -/
theorem isContravariantlyFinite_inAdd (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ] (T : RightMod Λ) :
    Statement.IsContravariantlyFinite (InAdd T) := by
  intro M
  have : Module.Finite k (T ⟶ M) := module_finite_hom_rightMod (k := k) T M
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family (R := k)).mp
    (Module.Finite.fg_top (R := k) (M := (T ⟶ M)))
  have hAux : ∀ (m : ℕ) (w : Fin m → (T ⟶ M)),
      ∃ f : finPower T m ⟶ M,
        ∀ g : T ⟶ M, g ∈ Submodule.span k (Set.range w) →
          ∃ h : T ⟶ finPower T m, h ≫ f = g := by
    intro m
    induction m with
    | zero =>
      intro w
      refine ⟨0, fun g hg => ?_⟩
      have hrange : Set.range w = ∅ := Set.range_eq_empty w
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hg
      exact ⟨0, by rw [hg, Limits.zero_comp]⟩
    | succ m ih =>
      intro w
      obtain ⟨f₀, hf₀⟩ := ih (Fin.init w)
      refine ⟨biprod.desc f₀ (w (Fin.last m)), fun g hg => ?_⟩
      have hspan : Submodule.span k (Set.range w) ≤
          Submodule.span k (Set.range (Fin.init w)) ⊔ Submodule.span k {w (Fin.last m)} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp [Fin.init]⟩)
      obtain ⟨g₀, hg₀, g₁, hg₁, rfl⟩ := Submodule.mem_sup.mp (hspan hg)
      obtain ⟨h₀, hh₀⟩ := hf₀ g₀ hg₀
      rw [Submodule.mem_span_singleton] at hg₁
      obtain ⟨c, rfl⟩ := hg₁
      refine ⟨h₀ ≫ biprod.inl + c • biprod.inr, ?_⟩
      dsimp only [finPower]
      rw [Preadditive.add_comp, Category.assoc, biprod.inl_desc, hh₀,
        Linear.smul_comp, biprod.inr_desc]
  obtain ⟨f, hf⟩ := hAux n v
  refine ⟨finPower T n, f, finPower_mem_inAdd T n, fun U hU g => ?_⟩
  have hPow : ∀ m : ℕ, ∀ g' : finPower T m ⟶ M, ∃ h : finPower T m ⟶ finPower T n, h ≫ f = g' := by
    intro m
    induction m with
    | zero => intro g'; exact ⟨0, by rw [Limits.zero_comp]; exact (isZero_zero _).eq_of_src _ _⟩
    | succ m ih =>
      intro g'
      obtain ⟨h₀, hh₀⟩ := ih (biprod.inl ≫ g')
      obtain ⟨h₁, hh₁⟩ := hf (biprod.inr ≫ g') (by rw [hv]; trivial)
      refine ⟨biprod.desc h₀ h₁, ?_⟩
      dsimp only [finPower]
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, hh₀]
      · rw [biprod.inr_desc_assoc, hh₁]
  obtain ⟨m, ⟨r⟩⟩ := hU
  obtain ⟨h, hh⟩ := hPow m (r.r ≫ g)
  exact ⟨r.i ≫ h, by rw [Category.assoc, hh, ← Category.assoc, r.retract, Category.id_comp]⟩

/-- `InAdd T` is covariantly finite in `RightMod Λ`. -/
theorem isCovariantlyFinite_inAdd (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ] (T : RightMod Λ) :
    Statement.IsCovariantlyFinite (InAdd T) := by
  intro M
  have : Module.Finite k (M ⟶ T) := module_finite_hom_rightMod (k := k) M T
  obtain ⟨n, v, hv⟩ := (Submodule.fg_iff_exists_fin_generating_family (R := k)).mp
    (Module.Finite.fg_top (R := k) (M := (M ⟶ T)))
  have hAux : ∀ (m : ℕ) (w : Fin m → (M ⟶ T)),
      ∃ f : M ⟶ finPower T m,
        ∀ g : M ⟶ T, g ∈ Submodule.span k (Set.range w) →
          ∃ h : finPower T m ⟶ T, f ≫ h = g := by
    intro m
    induction m with
    | zero =>
      intro w
      refine ⟨0, fun g hg => ?_⟩
      have hrange : Set.range w = ∅ := Set.range_eq_empty w
      rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hg
      exact ⟨0, by rw [hg, Limits.zero_comp]⟩
    | succ m ih =>
      intro w
      obtain ⟨f₀, hf₀⟩ := ih (Fin.init w)
      refine ⟨biprod.lift f₀ (w (Fin.last m)), fun g hg => ?_⟩
      have hspan : Submodule.span k (Set.range w) ≤
          Submodule.span k (Set.range (Fin.init w)) ⊔ Submodule.span k {w (Fin.last m)} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp [Fin.init]⟩)
      obtain ⟨g₀, hg₀, g₁, hg₁, rfl⟩ := Submodule.mem_sup.mp (hspan hg)
      obtain ⟨h₀, hh₀⟩ := hf₀ g₀ hg₀
      rw [Submodule.mem_span_singleton] at hg₁
      obtain ⟨c, rfl⟩ := hg₁
      refine ⟨biprod.fst ≫ h₀ + c • biprod.snd, ?_⟩
      dsimp only [finPower]
      rw [Preadditive.comp_add, ← Category.assoc, biprod.lift_fst, hh₀,
        Linear.comp_smul, biprod.lift_snd]
  obtain ⟨f, hf⟩ := hAux n v
  refine ⟨finPower T n, f, finPower_mem_inAdd T n, fun U hU g => ?_⟩
  have hPow : ∀ m : ℕ, ∀ g' : M ⟶ finPower T m, ∃ h : finPower T n ⟶ finPower T m, f ≫ h = g' := by
    intro m
    induction m with
    | zero => intro g'; exact ⟨0, by rw [Limits.comp_zero]; exact (isZero_zero _).eq_of_tgt _ _⟩
    | succ m ih =>
      intro g'
      let g'' : M ⟶ finPower T m ⊞ T := g'
      obtain ⟨h₀, hh₀⟩ := ih (g'' ≫ biprod.fst)
      obtain ⟨h₁, hh₁⟩ := hf (g'' ≫ biprod.snd) (by rw [hv]; trivial)
      refine ⟨biprod.lift h₀ h₁, ?_⟩
      change f ≫ biprod.lift h₀ h₁ = g''
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, hh₀]
      · rw [Category.assoc, biprod.lift_snd, hh₁]
  obtain ⟨m, ⟨r⟩⟩ := hU
  obtain ⟨h, hh⟩ := hPow m (g ≫ r.i)
  exact ⟨h ≫ r.r, by rw [← Category.assoc, hh, Category.assoc, r.retract, Category.comp_id]⟩

/-- One-step extension closure `𝒜 * ℬ` in `RightMod Λ`. -/
def ExtStep (𝒜 ℬ : ObjectProperty (RightMod Λ)) : ObjectProperty (RightMod Λ) := fun M =>
  ∃ (S : ShortComplex (RightMod Λ)), S.ShortExact ∧ 𝒜 S.X₁ ∧ S.X₂ = M ∧ ℬ S.X₃

/-- **Smalø's extension lemma (covariant)**: if `𝒜` and `ℬ` are covariantly finite in `RightMod Λ`,
then so is `ExtStep 𝒜 ℬ`. -/
theorem isCovariantlyFinite_extStep [IsNoetherianRing Λᵐᵒᵖ]
    {𝒜 ℬ : ObjectProperty (RightMod Λ)}
    (h𝒜 : Statement.IsCovariantlyFinite 𝒜) (hℬ : Statement.IsCovariantlyFinite ℬ) :
    Statement.IsCovariantlyFinite (ExtStep 𝒜 ℬ) := by
  intro M
  obtain ⟨B, b, hB, hb⟩ := hℬ M
  obtain ⟨n, p, hp⟩ := exists_epi_finPower_Λ B
  let P := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n
  have hP_proj : Projective P := projective_finPower_Λ n
  let g : M ⊞ P ⟶ B := biprod.desc b p
  have hg_epi : Epi g := epi_of_epi_fac (biprod.inr_desc b p)
  let SK := ShortComplex.kernelSequence g
  have hSK : SK.ShortExact := TauCeti.kernelSequence_shortExact g
  obtain ⟨A, a, hA, ha⟩ := h𝒜 (kernel g)
  let SE := SK.push a
  have hSE : SE.ShortExact := hSK.push a
  have hE_mem : ExtStep 𝒜 ℬ SE.X₂ := ⟨SE, hSE, hA, rfl, hB⟩
  let u : M ⟶ SE.X₂ := biprod.inl ≫ pushout.inl (kernel.ι g) a
  refine ⟨SE.X₂, u, hE_mem, fun W hW f => ?_⟩
  obtain ⟨SW, hSW, hA', rfl, hB'⟩ := hW
  obtain ⟨β, hβ⟩ := hb SW.X₃ hB' (f ≫ SW.g)
  have : Epi SW.g := hSW.epi_g
  have : Mono SW.f := hSW.mono_f
  let h : P ⟶ SW.X₂ := Projective.factorThru (p ≫ β) SW.g
  have hh : h ≫ SW.g = p ≫ β := Projective.factorThru_comp _ _
  let φ : M ⊞ P ⟶ SW.X₂ := biprod.desc f h
  have hφg : φ ≫ SW.g = g ≫ β := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, hβ]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, hh]
  have hker0 : (kernel.ι g ≫ φ) ≫ SW.g = 0 := by
    rw [Category.assoc, hφg, ← Category.assoc, kernel.condition, Limits.zero_comp]
  let γ : kernel g ⟶ SW.X₁ := hSW.exact.lift (kernel.ι g ≫ φ) hker0
  have hγ : γ ≫ SW.f = kernel.ι g ≫ φ := hSW.exact.lift_f _ hker0
  obtain ⟨α, hα⟩ := ha SW.X₁ hA' γ
  have hcomm : kernel.ι g ≫ φ = a ≫ (α ≫ SW.f) := by
    rw [← Category.assoc, hα, hγ]
  let ψ : SE.X₂ ⟶ SW.X₂ := pushout.desc φ (α ≫ SW.f) hcomm
  refine ⟨ψ, ?_⟩
  change (biprod.inl ≫ pushout.inl (kernel.ι g) a) ≫ pushout.desc φ (α ≫ SW.f) hcomm = f
  rw [Category.assoc, pushout.inl_desc, biprod.inl_desc]

/-- **Smalø's extension lemma (contravariant)**: if `𝒜` and `ℬ` are contravariantly finite in
`RightMod Λ`, then so is `ExtStep 𝒜 ℬ`. -/
theorem isContravariantlyFinite_extStep (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒜 ℬ : ObjectProperty (RightMod Λ)}
    (h𝒜 : Statement.IsContravariantlyFinite 𝒜) (hℬ : Statement.IsContravariantlyFinite ℬ) :
    Statement.IsContravariantlyFinite (ExtStep 𝒜 ℬ) := by
  intro M
  obtain ⟨A, a, hA, ha⟩ := h𝒜 M
  obtain ⟨n, ι, hι⟩ := exists_mono_finPower_DΛ (k := k) (Λ := Λ) A
  let I := finPower (DΛ k Λ) n
  have hI_inj : Injective I := injective_finPower_DΛ (k := k) (Λ := Λ) n
  let f : A ⟶ M ⊞ I := biprod.lift a ι
  have hf_mono : Mono f := mono_of_mono_fac (biprod.lift_snd a ι)
  let SQ := ShortComplex.cokernelSequence f
  have hSQ : SQ.ShortExact := TauCeti.cokernelSequence_shortExact f
  obtain ⟨B, b, hB, hb⟩ := hℬ (cokernel f)
  let SE := SQ.pull b
  have hSE : SE.ShortExact := hSQ.pull b
  have hE_mem : ExtStep 𝒜 ℬ SE.X₂ := ⟨SE, hSE, hA, rfl, hB⟩
  let v : SE.X₂ ⟶ M := pullback.snd b (cokernel.π f) ≫ biprod.fst
  refine ⟨SE.X₂, v, hE_mem, fun W hW g => ?_⟩
  obtain ⟨SW, hSW, hA', rfl, hB'⟩ := hW
  obtain ⟨α, hα⟩ := ha SW.X₁ hA' (SW.f ≫ g)
  have : Mono SW.f := hSW.mono_f
  have : Epi SW.g := hSW.epi_g
  let h : SW.X₂ ⟶ I := Injective.factorThru (α ≫ ι) SW.f
  have hh : SW.f ≫ h = α ≫ ι := Injective.comp_factorThru _ _
  let φ : SW.X₂ ⟶ M ⊞ I := biprod.lift g h
  have hfφ : SW.f ≫ φ = α ≫ f := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.lift_fst, hα]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.lift_snd, hh]
  have hcok0 : SW.f ≫ (φ ≫ cokernel.π f) = 0 := by
    rw [← Category.assoc, hfφ, Category.assoc, cokernel.condition, Limits.comp_zero]
  let γ : SW.X₃ ⟶ cokernel f := hSW.exact.desc (φ ≫ cokernel.π f) hcok0
  have hγ : SW.g ≫ γ = φ ≫ cokernel.π f := hSW.exact.g_desc _ hcok0
  obtain ⟨β, hβ⟩ := hb SW.X₃ hB' γ
  have hcomm : (SW.g ≫ β) ≫ b = φ ≫ cokernel.π f := by
    rw [Category.assoc, hβ, hγ]
  let ψ : SW.X₂ ⟶ SE.X₂ := pullback.lift (SW.g ≫ β) φ hcomm
  refine ⟨ψ, ?_⟩
  change pullback.lift (SW.g ≫ β) φ hcomm ≫ (pullback.snd b (cokernel.π f) ≫ biprod.fst) = g
  rw [← Category.assoc, pullback.lift_snd, biprod.lift_fst]

/-- If `𝒮 ⊆ 𝒞` and every object of `𝒞` is a retract of an object of `𝒮`, then contravariant
(resp. covariant) finiteness of `𝒮` implies contravariant (resp. covariant) finiteness of `𝒞`. -/
theorem isContravariantlyFinite_of_retract_dense {C : Type*} [Category* C]
    {𝒮 𝒞 : ObjectProperty C} (hSub : ∀ X, 𝒮 X → 𝒞 X)
    (hRet : ∀ X, 𝒞 X → ∃ Y, 𝒮 Y ∧ Nonempty (Retract X Y))
    (h𝒮 : Statement.IsContravariantlyFinite 𝒮) :
    Statement.IsContravariantlyFinite 𝒞 := by
  intro M
  obtain ⟨U, f, hU, hf⟩ := h𝒮 M
  refine ⟨U, f, hSub U hU, fun X hX g => ?_⟩
  obtain ⟨Y, hY, ⟨r⟩⟩ := hRet X hX
  obtain ⟨h, hh⟩ := hf Y hY (r.r ≫ g)
  exact ⟨r.i ≫ h, by rw [Category.assoc, hh, ← Category.assoc, r.retract, Category.id_comp]⟩

theorem isCovariantlyFinite_of_retract_dense {C : Type*} [Category* C]
    {𝒮 𝒞 : ObjectProperty C} (hSub : ∀ X, 𝒮 X → 𝒞 X)
    (hRet : ∀ X, 𝒞 X → ∃ Y, 𝒮 Y ∧ Nonempty (Retract X Y))
    (h𝒮 : Statement.IsCovariantlyFinite 𝒮) :
    Statement.IsCovariantlyFinite 𝒞 := by
  intro M
  obtain ⟨U, f, hU, hf⟩ := h𝒮 M
  refine ⟨U, f, hSub U hU, fun X hX g => ?_⟩
  obtain ⟨Y, hY, ⟨r⟩⟩ := hRet X hX
  obtain ⟨h, hh⟩ := hf Y hY (g ≫ r.i)
  exact ⟨h ≫ r.r, by rw [← Category.assoc, hh, Category.assoc, r.retract, Category.comp_id]⟩

end ApproxAndSmalo

/-! ### 2. Enough `Ext`-projectives & `Ext`-injectives (Auslander–Smalø 1981 / Mohamed 2009) -/

section EnoughProjInj

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- Kernel sequence of a composite of epimorphisms: if `0 → A → B --β--> E → 0` is short exact
and `q : E ⟶ X` is epi, then `0 → A → kernel (β ≫ q) → kernel q → 0` is short exact. -/
private theorem shortExact_kernel_comp_epi [IsNoetherianRing Λᵐᵒᵖ]
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact) {X : RightMod Λ} (q : S.X₃ ⟶ X) [Epi q] :
    ∃ (T : ShortComplex (RightMod Λ)),
      T.ShortExact ∧ T.X₁ = S.X₁ ∧ T.X₂ = kernel (S.g ≫ q) ∧ T.X₃ = kernel q := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let u : S.X₁ ⟶ kernel (S.g ≫ q) :=
    kernel.lift (S.g ≫ q) S.f (by rw [← Category.assoc, S.zero, Limits.zero_comp])
  let v : kernel (S.g ≫ q) ⟶ kernel q :=
    kernel.lift q (kernel.ι (S.g ≫ q) ≫ S.g) (by rw [Category.assoc]; exact kernel.condition _)
  have huv : u ≫ v = 0 := by
    apply (cancel_mono (kernel.ι q)).mp
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι, S.zero, Limits.zero_comp]
  let T : ShortComplex (RightMod Λ) := ShortComplex.mk u v huv
  refine ⟨T, ?_, rfl, rfl, rfl⟩
  rw [shortExact_iff_fg]
  refine ⟨?_, ?_, ?_⟩
  · have huι : u ≫ kernel.ι (S.g ≫ q) = S.f := kernel.lift_ι _ _ _
    intro a₁ a₂ h
    apply FGModuleCat.injective_of_mono S.f
    have hc1 := congrArg (fun φ : S.X₁ ⟶ S.X₂ => φ.hom.hom a₁) huι
    have hc2 := congrArg (fun φ : S.X₁ ⟶ S.X₂ => φ.hom.hom a₂) huι
    change (kernel.ι (S.g ≫ q)).hom.hom (u.hom.hom a₁) = S.f.hom.hom a₁ at hc1
    change (kernel.ι (S.g ≫ q)).hom.hom (u.hom.hom a₂) = S.f.hom.hom a₂ at hc2
    rw [← hc1, ← hc2, h]
  · intro z
    obtain ⟨b, hb⟩ := surjective_of_epi_fg S.g ((kernel.ι q).hom.hom z)
    have hbg : (S.g ≫ q).hom.hom b = 0 := by
      change q.hom.hom (S.g.hom.hom b) = 0
      rw [hb]
      exact congrArg (fun φ : kernel q ⟶ X => φ.hom.hom z) (kernel.condition q)
    let k0 : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ S.X₂ :=
      FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ S.X₂.obj b)
    have hk0 : k0 ≫ (S.g ≫ q) = 0 := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
      change (S.g ≫ q).hom.hom (a • b) = 0
      rw [map_smul, hbg, smul_zero]
    let l : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ kernel (S.g ≫ q) := kernel.lift (S.g ≫ q) k0 hk0
    refine ⟨l.hom.hom 1, ?_⟩
    apply FGModuleCat.injective_of_mono (kernel.ι q)
    have hvι : v ≫ kernel.ι q = kernel.ι (S.g ≫ q) ≫ S.g := kernel.lift_ι _ _ _
    have h1 := congrArg (fun φ : kernel (S.g ≫ q) ⟶ S.X₃ => φ.hom.hom (l.hom.hom 1)) hvι
    change (kernel.ι q).hom.hom (v.hom.hom (l.hom.hom 1)) =
      S.g.hom.hom ((kernel.ι (S.g ≫ q)).hom.hom (l.hom.hom 1)) at h1
    have h2 := congrArg (fun φ : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ S.X₂ => φ.hom.hom 1)
      (kernel.lift_ι (S.g ≫ q) k0 hk0)
    change (kernel.ι (S.g ≫ q)).hom.hom (l.hom.hom 1) = k0.hom.hom 1 at h2
    rw [h1, h2]
    change S.g.hom.hom ((1 : Λᵐᵒᵖ) • b) = (kernel.ι q).hom.hom z
    rw [one_smul, hb]
  · intro w hw
    have hvι : v ≫ kernel.ι q = kernel.ι (S.g ≫ q) ≫ S.g := kernel.lift_ι _ _ _
    have hg0 : S.g.hom.hom ((kernel.ι (S.g ≫ q)).hom.hom w) = 0 := by
      have h1 := congrArg (fun φ : kernel (S.g ≫ q) ⟶ S.X₃ => φ.hom.hom w) hvι
      change (kernel.ι q).hom.hom (v.hom.hom w) =
        S.g.hom.hom ((kernel.ι (S.g ≫ q)).hom.hom w) at h1
      rw [← h1, hw, map_zero]
    obtain ⟨a, ha⟩ := ((shortExact_iff_fg S).mp hS).2.2 _ hg0
    refine ⟨a, ?_⟩
    apply FGModuleCat.injective_of_mono (kernel.ι (S.g ≫ q))
    have huι : u ≫ kernel.ι (S.g ≫ q) = S.f := kernel.lift_ι _ _ _
    have h1 := congrArg (fun φ : S.X₁ ⟶ S.X₂ => φ.hom.hom a) huι
    change (kernel.ι (S.g ≫ q)).hom.hom (u.hom.hom a) = S.f.hom.hom a at h1
    rw [h1, ha]

/-- **Auslander–Smalø enough `Ext`-projectives**: every extension- and summand-closed,
covariantly finite subcategory `𝒞 ⊆ RightMod Λ` has enough relative `Ext`-projectives. -/
theorem enoughProjectives_of_covariantlyFinite (k : Type u) [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞)
    (hCov : Statement.IsCovariantlyFinite 𝒞) :
    ∀ X : RightMod Λ, 𝒞 X →
      ∃ (Q : RightMod Λ) (S : ShortComplex (RightMod Λ)),
        S.ShortExact ∧ 𝒞 S.X₁ ∧ S.X₂ = Q ∧ IsSubcatProjective 𝒞 Q ∧ S.X₃ = X := by
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  have : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
  have : 𝒞.IsStableUnderRetracts := h𝒞.2.2.2
  intro X hX
  obtain ⟨n, p, hp⟩ := exists_epi_finPower_Λ X
  let P := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n
  have hP_proj : Projective P := projective_finPower_Λ n
  let SP := ShortComplex.kernelSequence p
  have hSP : SP.ShortExact := TauCeti.kernelSequence_shortExact p
  obtain ⟨C, v, hC, hv⟩ := hCov SP.X₁
  let SE := SP.push v
  have hSE : SE.ShortExact := hSP.push v
  have hE : 𝒞 SE.X₂ := 𝒞.prop_X₂_of_shortExact hSE hC hX
  have hUniv : ∀ {B : RightMod Λ} (b : B ⟶ SE.X₃) [Epi b], 𝒞 (kernel b) →
      ∃ φ : SE.X₂ ⟶ B, φ ≫ b = SE.g := by
    intro B b hb hU
    let SW := ShortComplex.kernelSequence b
    have hSW : SW.ShortExact := TauCeti.kernelSequence_shortExact b
    have : Mono SW.f := hSW.mono_f
    have : Projective SP.X₂ := hP_proj
    let h : SP.X₂ ⟶ B := Projective.factorThru SP.g b
    have hh : h ≫ b = SP.g := Projective.factorThru_comp SP.g b
    have hker0 : (SP.f ≫ h) ≫ b = 0 := by
      rw [Category.assoc, hh]; exact SP.zero
    let g0 : SP.X₁ ⟶ kernel b := kernel.lift b (SP.f ≫ h) hker0
    have hg0 : g0 ≫ kernel.ι b = SP.f ≫ h := kernel.lift_ι _ _ _
    obtain ⟨t, ht⟩ := hv (kernel b) hU g0
    have hcomm : SP.f ≫ h = v ≫ (t ≫ kernel.ι b) := by
      rw [← Category.assoc, ht, hg0]
    let φ : pushout SP.f v ⟶ B := pushout.desc h (t ≫ kernel.ι b) hcomm
    refine ⟨φ, ?_⟩
    apply pushout.hom_ext
    · change (pushout.inl SP.f v ≫ pushout.desc h (t ≫ kernel.ι b) hcomm) ≫ b =
        pushout.inl SP.f v ≫ pushout.desc SP.g 0 (by rw [SP.zero, Limits.comp_zero])
      rw [pushout.inl_desc, hh, pushout.inl_desc]
    · change (pushout.inr SP.f v ≫ pushout.desc h (t ≫ kernel.ι b) hcomm) ≫ b =
        pushout.inr SP.f v ≫ pushout.desc SP.g 0 (by rw [SP.zero, Limits.comp_zero])
      rw [pushout.inr_desc, Category.assoc, kernel.condition, Limits.comp_zero, pushout.inr_desc]
  obtain ⟨E', r, hr_fac, hr_min⟩ :=
    FGModuleCat.exists_retract_right_minimal SE.g (TauCeti.isFiniteLength_of_finite Λᵐᵒᵖ SE.X₂)
  let q' : E' ⟶ SE.X₃ := r.i ≫ SE.g
  have hE' : 𝒞 E' := 𝒞.prop_of_retract r hE
  have : Epi SE.g := hSE.epi_g
  have hq'_epi : Epi q' := epi_of_epi_fac (f := r.r) (g := q') (h := SE.g) hr_fac
  let SQ' := ShortComplex.kernelSequence q'
  have hSQ' : SQ'.ShortExact := TauCeti.kernelSequence_shortExact q'
  have hK' : 𝒞 SQ'.X₁ := by
    let rK : Retract (kernel q') (kernel SE.g) :=
      { i := kernel.lift SE.g (kernel.ι q' ≫ r.i) (by rw [Category.assoc]; exact kernel.condition q')
        r := kernel.lift q' (kernel.ι SE.g ≫ r.r) (by
          change kernel.ι SE.g ≫ r.r ≫ r.i ≫ SE.g = 0
          rw [hr_fac]; exact kernel.condition SE.g)
        retract := by
          apply (cancel_mono (kernel.ι q')).mp
          rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
            Category.assoc, r.retract, Category.comp_id, Category.id_comp] }
    have hKerC : 𝒞 (kernel SE.g) :=
      𝒞.prop_of_iso (hSE.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)) hC
    exact 𝒞.prop_of_retract rK hKerC
  have hE'_proj : IsSubcatProjective 𝒞 E' := by
    refine ⟨hE', fun S hS h₁ h₂ h₃ ψ => ?_⟩
    let SPull := S.pull ψ
    have hSPull : SPull.ShortExact := hS.pull ψ
    have hPull_mem : 𝒞 SPull.X₂ := 𝒞.prop_X₂_of_shortExact hSPull h₁ hE'
    obtain ⟨TK, hTK, hTK1, hTK2, hTK3⟩ := shortExact_kernel_comp_epi hSPull q'
    have hKerComp : 𝒞 (kernel (SPull.g ≫ q')) := by
      rw [← hTK2]
      exact 𝒞.prop_X₂_of_shortExact hTK (hTK1.symm ▸ h₁) (hTK3.symm ▸ hK')
    have : Epi SPull.g := hSPull.epi_g
    have : Epi (SPull.g ≫ q') := epi_comp SPull.g q'
    obtain ⟨φ, hφ⟩ := hUniv (SPull.g ≫ q') hKerComp
    have hmin_eq : (r.i ≫ φ ≫ SPull.g) ≫ q' = q' := by
      rw [Category.assoc, Category.assoc, hφ]
    have : IsIso (r.i ≫ φ ≫ SPull.g) := hr_min.isIso _ hmin_eq
    let s : E' ⟶ SPull.X₂ := inv (r.i ≫ φ ≫ SPull.g) ≫ r.i ≫ φ
    have hs : s ≫ SPull.g = 𝟙 E' := by
      dsimp only [s]
      rw [Category.assoc, Category.assoc]
      exact IsIso.inv_hom_id (r.i ≫ φ ≫ SPull.g)
    refine ⟨s ≫ pullback.snd ψ S.g, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    change (s ≫ SPull.g) ≫ ψ = ψ
    rw [hs, Category.id_comp]
  exact ⟨E', SQ', hSQ', hK', rfl, hE'_proj, rfl⟩

/-- Cokernel sequence of a composite of monomorphisms. -/
private theorem shortExact_cokernel_comp_mono [IsNoetherianRing Λᵐᵒᵖ]
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact) {X : RightMod Λ} (ι : X ⟶ S.X₁) [Mono ι] :
    ∃ (T : ShortComplex (RightMod Λ)),
      T.ShortExact ∧ T.X₁ = cokernel ι ∧ T.X₂ = cokernel (ι ≫ S.f) ∧ T.X₃ = S.X₃ := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let u : cokernel ι ⟶ cokernel (ι ≫ S.f) :=
    cokernel.desc ι (S.f ≫ cokernel.π (ι ≫ S.f)) (by rw [← Category.assoc]; exact cokernel.condition _)
  let v : cokernel (ι ≫ S.f) ⟶ S.X₃ :=
    cokernel.desc (ι ≫ S.f) S.g (by rw [Category.assoc, S.zero, Limits.comp_zero])
  have huπ : cokernel.π ι ≫ u = S.f ≫ cokernel.π (ι ≫ S.f) := cokernel.π_desc _ _ _
  have hvπ : cokernel.π (ι ≫ S.f) ≫ v = S.g := cokernel.π_desc _ _ _
  have huv : u ≫ v = 0 := by
    apply (cancel_epi (cokernel.π ι)).mp
    rw [← Category.assoc, huπ, Category.assoc, hvπ, S.zero, Limits.comp_zero]
  let T : ShortComplex (RightMod Λ) := ShortComplex.mk u v huv
  refine ⟨T, ?_, rfl, rfl, rfl⟩
  rw [shortExact_iff_fg]
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ hEq
    obtain ⟨x₁, rfl⟩ := surjective_of_epi_fg (cokernel.π ι) c₁
    obtain ⟨x₂, rfl⟩ := surjective_of_epi_fg (cokernel.π ι) c₂
    have hsub : u.hom.hom ((cokernel.π ι).hom.hom (x₁ - x₂)) = 0 := by
      rw [map_sub, map_sub, hEq, sub_self]
    have hπ0 : (cokernel.π (ι ≫ S.f)).hom.hom (S.f.hom.hom (x₁ - x₂)) = 0 := by
      have hc := congrArg (fun φ : S.X₁ ⟶ cokernel (ι ≫ S.f) => φ.hom.hom (x₁ - x₂)) huπ
      change u.hom.hom ((cokernel.π ι).hom.hom (x₁ - x₂)) =
        (cokernel.π (ι ≫ S.f)).hom.hom (S.f.hom.hom (x₁ - x₂)) at hc
      rw [← hc, hsub]
    have hCS : (ShortComplex.cokernelSequence (ι ≫ S.f)).ShortExact :=
      TauCeti.cokernelSequence_shortExact (ι ≫ S.f)
    obtain ⟨z, hz⟩ := ((shortExact_iff_fg _).mp hCS).2.2 _ hπ0
    change S.f.hom.hom (ι.hom.hom z) = S.f.hom.hom (x₁ - x₂) at hz
    have hxz : ι.hom.hom z = x₁ - x₂ := FGModuleCat.injective_of_mono S.f hz
    have h0 : (cokernel.π ι).hom.hom (x₁ - x₂) = 0 := by
      rw [← hxz]
      exact congrArg (fun φ : X ⟶ cokernel ι => φ.hom.hom z) (cokernel.condition ι)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  · intro y
    obtain ⟨b, hb⟩ := surjective_of_epi_fg S.g y
    refine ⟨(cokernel.π (ι ≫ S.f)).hom.hom b, ?_⟩
    have hc := congrArg (fun φ : S.X₂ ⟶ S.X₃ => φ.hom.hom b) hvπ
    change v.hom.hom ((cokernel.π (ι ≫ S.f)).hom.hom b) = S.g.hom.hom b at hc
    rw [hc, hb]
  · intro w hw
    obtain ⟨b, rfl⟩ := surjective_of_epi_fg (cokernel.π (ι ≫ S.f)) w
    have hgb : S.g.hom.hom b = 0 := by
      have hc := congrArg (fun φ : S.X₂ ⟶ S.X₃ => φ.hom.hom b) hvπ
      change v.hom.hom ((cokernel.π (ι ≫ S.f)).hom.hom b) = S.g.hom.hom b at hc
      rw [← hc, hw]
    obtain ⟨a, ha⟩ := ((shortExact_iff_fg S).mp hS).2.2 b hgb
    refine ⟨(cokernel.π ι).hom.hom a, ?_⟩
    have hc := congrArg (fun φ : S.X₁ ⟶ cokernel (ι ≫ S.f) => φ.hom.hom a) huπ
    change u.hom.hom ((cokernel.π ι).hom.hom a) =
      (cokernel.π (ι ≫ S.f)).hom.hom (S.f.hom.hom a) at hc
    rw [hc, ha]

/-- **Auslander–Smalø enough `Ext`-injectives**: every extension- and summand-closed,
contravariantly finite subcategory `𝒞 ⊆ RightMod Λ` has enough relative `Ext`-injectives. -/
theorem enoughInjectives_of_contravariantlyFinite (k : Type u) [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞)
    (hContra : Statement.IsContravariantlyFinite 𝒞) :
    ∀ X : RightMod Λ, 𝒞 X →
      ∃ (J : RightMod Λ) (S : ShortComplex (RightMod Λ)),
        S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = J ∧ IsSubcatInjective 𝒞 J ∧ 𝒞 S.X₃ := by
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  have : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒞.IsClosedUnderExtensions := h𝒞.2.2.1
  have : 𝒞.IsStableUnderRetracts := h𝒞.2.2.2
  intro X hX
  obtain ⟨n, ι, hι⟩ := exists_mono_finPower_DΛ (k := k) (Λ := Λ) X
  let I := finPower (DΛ k Λ) n
  have hI_inj : Injective I := injective_finPower_DΛ (k := k) (Λ := Λ) n
  let SI := ShortComplex.cokernelSequence ι
  have hSI : SI.ShortExact := TauCeti.cokernelSequence_shortExact ι
  obtain ⟨U, a, hU, ha⟩ := hContra SI.X₃
  let SE := SI.pull a
  have hSE : SE.ShortExact := hSI.pull a
  have hE : 𝒞 SE.X₂ := 𝒞.prop_X₂_of_shortExact hSE hX hU
  have hUniv : ∀ {B : RightMod Λ} (a0 : SE.X₁ ⟶ B) [Mono a0], 𝒞 (cokernel a0) →
      ∃ φ : B ⟶ SE.X₂, a0 ≫ φ = SE.f := by
    intro B a0 _ hW3
    have : Injective SI.X₂ := hI_inj
    let h : B ⟶ SI.X₂ := Injective.factorThru SI.f a0
    have hh : a0 ≫ h = SI.f := Injective.comp_factorThru SI.f a0
    have hcok0 : a0 ≫ (h ≫ SI.g) = 0 := by
      rw [← Category.assoc, hh]; exact SI.zero
    let g0 : cokernel a0 ⟶ SI.X₃ := cokernel.desc a0 (h ≫ SI.g) hcok0
    have hg0 : cokernel.π a0 ≫ g0 = h ≫ SI.g := cokernel.π_desc _ _ _
    obtain ⟨t, ht⟩ := ha (cokernel a0) hW3 g0
    have hcomm : (cokernel.π a0 ≫ t) ≫ a = h ≫ SI.g := by
      rw [Category.assoc, ht, hg0]
    let φ : B ⟶ SE.X₂ := pullback.lift (cokernel.π a0 ≫ t) h hcomm
    refine ⟨φ, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, cokernel.condition, Limits.zero_comp]
      exact (pullback.lift_fst 0 SI.f _).symm
    · rw [Category.assoc, pullback.lift_snd, hh]
      exact (pullback.lift_snd 0 SI.f _).symm
  obtain ⟨E', r, hr_fac, hr_min⟩ :=
    FGModuleCat.exists_retract_left_minimal SE.f (TauCeti.isFiniteLength_of_finite Λᵐᵒᵖ SE.X₂)
  let ι' : SE.X₁ ⟶ E' := SE.f ≫ r.r
  have hE' : 𝒞 E' := 𝒞.prop_of_retract r hE
  have : Mono SE.f := hSE.mono_f
  have hι'_mono : Mono ι' := ⟨fun {W} u₁ u₂ hu => (cancel_mono SE.f).mp (by
    have h1 := congrArg (· ≫ r.i) hu
    dsimp only [ι'] at h1
    simpa only [Category.assoc, hr_fac] using h1)⟩
  let SQ' := ShortComplex.cokernelSequence ι'
  have hSQ' : SQ'.ShortExact := TauCeti.cokernelSequence_shortExact ι'
  have hC' : 𝒞 SQ'.X₃ := by
    let rC : Retract (cokernel ι') (cokernel SE.f) :=
      { i := cokernel.desc ι' (r.i ≫ cokernel.π SE.f) (by
          calc ι' ≫ r.i ≫ cokernel.π SE.f
              = (SE.f ≫ r.r ≫ r.i) ≫ cokernel.π SE.f := by simp only [ι', Category.assoc]
            _ = SE.f ≫ cokernel.π SE.f := by rw [hr_fac]
            _ = 0 := cokernel.condition SE.f)
        r := cokernel.desc SE.f (r.r ≫ cokernel.π ι') (by
          rw [← Category.assoc]; exact cokernel.condition ι')
        retract := by
          apply (cancel_epi (cokernel.π ι')).mp
          rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
            ← Category.assoc, r.retract, Category.id_comp, Category.comp_id] }
    have hCokU : 𝒞 (cokernel SE.f) :=
      𝒞.prop_of_iso (hSE.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)) hU
    exact 𝒞.prop_of_retract rC hCokU
  have hE'_inj : IsSubcatInjective 𝒞 E' := by
    refine ⟨hE', fun S hS h₁ h₂ h₃ ψ => ?_⟩
    let SPush := S.push ψ
    have hSPush : SPush.ShortExact := hS.push ψ
    have hPush_mem : 𝒞 SPush.X₂ := 𝒞.prop_X₂_of_shortExact hSPush hE' h₃
    obtain ⟨TC, hTC, hTC1, hTC2, hTC3⟩ := shortExact_cokernel_comp_mono hSPush ι'
    have hCokComp : 𝒞 (cokernel (ι' ≫ SPush.f)) := by
      rw [← hTC2]
      exact 𝒞.prop_X₂_of_shortExact hTC (hTC1.symm ▸ hC') (hTC3.symm ▸ h₃)
    have : Mono SPush.f := hSPush.mono_f
    have : Mono (ι' ≫ SPush.f) := mono_comp ι' SPush.f
    obtain ⟨φ, hφ⟩ := hUniv (ι' ≫ SPush.f) hCokComp
    have hmin_eq : ι' ≫ (SPush.f ≫ φ ≫ r.r) = ι' := by
      rw [← Category.assoc ι' SPush.f, ← Category.assoc (ι' ≫ SPush.f), hφ]
    have : IsIso (SPush.f ≫ φ ≫ r.r) := hr_min.isIso _ hmin_eq
    let s : SPush.X₂ ⟶ E' := (φ ≫ r.r) ≫ inv (SPush.f ≫ φ ≫ r.r)
    have hs : SPush.f ≫ s = 𝟙 E' := by
      dsimp only [s]
      rw [← Category.assoc]
      exact IsIso.hom_inv_id (SPush.f ≫ φ ≫ r.r)
    refine ⟨pushout.inl S.f ψ ≫ s, ?_⟩
    rw [← Category.assoc, pushout.condition, Category.assoc]
    change ψ ≫ SPush.f ≫ s = ψ
    rw [hs, Category.comp_id]
  exact ⟨E', SQ', hSQ', rfl, rfl, hE'_inj, hC'⟩

end EnoughProjInj

/-! ### 3. Dualizing `k`-varieties (`c2 → c1` and `c1 → c5`) -/

section DualizingVarieties

variable {k : Type u} [Field k]

/-- Characterization of Mathlib's `HasWeakKernels` in elementary morphism form. -/
theorem hasWeakKernels_iff {D : Type v} [Category.{u} D] [HasZeroMorphisms D] :
    HasWeakKernels D ↔
      ∀ {X Y : D} (f : X ⟶ Y), ∃ (W : D) (w : W ⟶ X),
        w ≫ f = 0 ∧ ∀ {Z : D} (g : Z ⟶ X), g ≫ f = 0 → ∃ h : Z ⟶ W, h ≫ w = g := by
  constructor
  · intro hWK X Y f
    exact ⟨weakKernel f, weakKernel.ι f, weakKernel.condition f,
      fun g hg => ⟨weakKernel.lift f g hg, weakKernel.lift_ι f g hg⟩⟩
  · intro h
    refine ⟨fun {X Y} f => ?_⟩
    obtain ⟨W, w, hw0, hw⟩ := h f
    refine ⟨⟨KernelFork.ofι w hw0, Fork.IsWeakLimit.mk' _ fun s =>
      ⟨(hw s.ι (by simp)).choose, (hw s.ι (by simp)).choose_spec⟩⟩⟩

/-- A category `D` has weak cokernels if every morphism admits a weak cokernel. -/
def HasWeakCokernels (D : Type v) [Category.{u} D] [HasZeroMorphisms D] : Prop :=
  ∀ {X Y : D} (f : X ⟶ Y), ∃ (Z : D) (c : Y ⟶ Z),
    f ≫ c = 0 ∧ ∀ {W : D} (g : Y ⟶ W), f ≫ g = 0 → ∃ h : Z ⟶ W, c ≫ h = g

private theorem isColimit_cokernelCofork_iff_pointwise_contra {D : Type v} [Category.{u} D]
    {F₁ F₂ F₃ : Dᵒᵖ ⥤ ModuleCat.{u} k} {α : F₁ ⟶ F₂} {π : F₂ ⟶ F₃} (h : α ≫ π = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ π h)) ↔
      ∀ X : D, Function.Surjective (π.app (op X)).hom ∧
        ∀ y : F₂.obj (op X), (π.app (op X)).hom y = 0 →
          ∃ x : F₁.obj (op X), (α.app (op X)).hom x = y := by
  rw [isColimit_cokernelCofork_iff_pointwise (k := k) α π h]
  exact ⟨fun hX X => hX (op X), fun hX X => hX X.unop⟩

/-- Lift a natural transformation from a representable functor `(linearYoneda k D).obj Y` along
a pointwise surjective map from another representable functor `(linearYoneda k D).obj Z`. -/
private theorem lift_from_linearYoneda {D : Type v} [Category.{u} D] [Preadditive D] [Linear k D]
    {G : Dᵒᵖ ⥤ ModuleCat.{u} k} {Z Y : D}
    (p : (linearYoneda k D).obj Z ⟶ G) (hp : ∀ X : D, Function.Surjective (p.app (op X)).hom)
    (φ : (linearYoneda k D).obj Y ⟶ G) :
    ∃ g : Y ⟶ Z, (linearYoneda k D).map g ≫ p = φ := by
  obtain ⟨g, hg⟩ := hp Y ((φ.app (op Y)).hom (𝟙 Y))
  refine ⟨g, ?_⟩
  ext X f
  let f' : X.unop ⟶ Y := f
  have h1 := congrArg (fun τ => τ.hom g) (p.naturality f'.op)
  have h2 := congrArg (fun τ => τ.hom (𝟙 Y)) (φ.naturality f'.op)
  change (p.app X).hom (f' ≫ g) = (G.map f'.op).hom ((p.app (op Y)).hom g) at h1
  change (φ.app X).hom (f' ≫ 𝟙 Y) = (G.map f'.op).hom ((φ.app (op Y)).hom (𝟙 Y)) at h2
  rw [Category.comp_id] at h2
  change (p.app X).hom (f' ≫ g) = (φ.app X).hom f'
  rw [h1, hg, ← h2]

/-- Dual lift for `(linearCoyoneda k D)`. -/
private theorem lift_from_linearCoyoneda {D : Type v} [Category.{u} D] [Preadditive D] [Linear k D]
    {G : D ⥤ ModuleCat.{u} k} {Z Y : D}
    (p : (linearCoyoneda k D).obj (op Z) ⟶ G) (hp : ∀ X : D, Function.Surjective (p.app X).hom)
    (φ : (linearCoyoneda k D).obj (op Y) ⟶ G) :
    ∃ g : Z ⟶ Y, (linearCoyoneda k D).map g.op ≫ p = φ := by
  obtain ⟨g, hg⟩ := hp Y ((φ.app Y).hom (𝟙 Y))
  refine ⟨g, ?_⟩
  ext X f
  let f' : Y ⟶ X := f
  have h1 := congrArg (fun τ => τ.hom g) (p.naturality f')
  have h2 := congrArg (fun τ => τ.hom (𝟙 Y)) (φ.naturality f')
  change (p.app X).hom (g ≫ f') = (G.map f').hom ((p.app Y).hom g) at h1
  change (φ.app X).hom (𝟙 Y ≫ f') = (G.map f').hom ((φ.app Y).hom (𝟙 Y)) at h2
  rw [Category.id_comp] at h2
  change (p.app X).hom (g ≫ f') = (φ.app X).hom f'
  rw [h1, hg, ← h2]

/-- `IsFinitelyPresentedContra k` is closed under pointwise cokernels. -/
theorem isFinitelyPresentedContra_of_pointwiseCokernel {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    {F₁ F₂ F₃ : Dᵒᵖ ⥤ ModuleCat.{u} k} (φ : F₁ ⟶ F₂) (π : F₂ ⟶ F₃)
    (hComp : φ ≫ π = 0)
    (hExact : ∀ Z : D, Function.Surjective (π.app (op Z)).hom ∧
      ∀ y : F₂.obj (op Z), (π.app (op Z)).hom y = 0 → ∃ x : F₁.obj (op Z), (φ.app (op Z)).hom x = y)
    (hF₁ : IsFinitelyPresentedContra k F₁) (hF₂ : IsFinitelyPresentedContra k F₂) :
    IsFinitelyPresentedContra k F₃ := by
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := hF₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := hF₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise_contra hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise_contra hp₂0).mp hp₂
  obtain ⟨g, hg⟩ := lift_from_linearYoneda p₂ (fun Z => (hp₂' Z).1) (p₁ ≫ φ)
  have h0 : (linearYoneda k D).map (biprod.desc f₂ g) ≫ (p₂ ≫ π) = 0 := by
    ext Z u
    let u' : Z.unop ⟶ X₂ ⊞ Y₁ := u
    have hu : u' ≫ biprod.desc f₂ g = (u' ≫ biprod.fst) ≫ f₂ + (u' ≫ biprod.snd) ≫ g := by
      calc u' ≫ biprod.desc f₂ g = (u' ≫ 𝟙 (X₂ ⊞ Y₁)) ≫ biprod.desc f₂ g := by rw [Category.comp_id]
        _ = (u' ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ biprod.desc f₂ g := by
          rw [biprod.total]
        _ = (u' ≫ biprod.fst) ≫ f₂ + (u' ≫ biprod.snd) ≫ g := by
          rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.assoc,
            Category.assoc, Category.assoc, biprod.inl_desc, biprod.inr_desc]
          simp only [Category.assoc]
    change (π.app Z).hom ((p₂.app Z).hom (u' ≫ biprod.desc f₂ g)) = 0
    rw [hu, map_add, map_add]
    have h1 : (p₂.app Z).hom ((u' ≫ biprod.fst) ≫ f₂) = 0 :=
      congrArg (fun τ : (linearYoneda k D).obj X₂ ⟶ F₂ => (τ.app Z).hom (u' ≫ biprod.fst)) hp₂0
    have h2 : (π.app Z).hom ((p₂.app Z).hom ((u' ≫ biprod.snd) ≫ g)) = 0 := by
      have hg' := congrArg (fun τ : (linearYoneda k D).obj Y₁ ⟶ F₂ => (τ.app Z).hom (u' ≫ biprod.snd)) hg
      change (p₂.app Z).hom ((u' ≫ biprod.snd) ≫ g) = (φ.app Z).hom ((p₁.app Z).hom (u' ≫ biprod.snd)) at hg'
      rw [hg']
      exact congrArg (fun τ : F₁ ⟶ F₃ => (τ.app Z).hom ((p₁.app Z).hom (u' ≫ biprod.snd))) hComp
    rw [h1, map_zero, zero_add, h2]
  refine ⟨X₂ ⊞ Y₁, Y₂, biprod.desc f₂ g, p₂ ≫ π, h0,
    (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun Z => ?_⟩
  refine ⟨(hExact Z).1.comp (hp₂' Z).1, fun u hu => ?_⟩
  let u' : Z ⟶ Y₂ := u
  obtain ⟨y₁, hy₁⟩ := (hExact Z).2 _ hu
  obtain ⟨v, hv⟩ := (hp₁' Z).1 y₁
  let v' : Z ⟶ Y₁ := v
  have hsub : (p₂.app (op Z)).hom (u' - v' ≫ g) = 0 := by
    rw [map_sub]
    have hg' := congrArg (fun τ : (linearYoneda k D).obj Y₁ ⟶ F₂ => (τ.app (op Z)).hom v') hg
    change (p₂.app (op Z)).hom (v' ≫ g) = (φ.app (op Z)).hom ((p₁.app (op Z)).hom v') at hg'
    rw [hg', hv, hy₁]
    exact sub_self _
  obtain ⟨w, hw⟩ := (hp₂' Z).2 (u' - v' ≫ g) hsub
  let w' : Z ⟶ X₂ := w
  refine ⟨biprod.lift w' v', ?_⟩
  change biprod.lift w' v' ≫ biprod.desc f₂ g = u'
  rw [biprod.lift_desc]
  change w' ≫ f₂ = u' - v' ≫ g at hw
  rw [hw, sub_add_cancel]

/-- `IsFinitelyPresentedCo k` is closed under pointwise cokernels. -/
theorem isFinitelyPresentedCo_of_pointwiseCokernel {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    {G₁ G₂ G₃ : D ⥤ ModuleCat.{u} k} (φ : G₁ ⟶ G₂) (π : G₂ ⟶ G₃)
    (hComp : φ ≫ π = 0)
    (hExact : ∀ Z : D, Function.Surjective (π.app Z).hom ∧
      ∀ y : G₂.obj Z, (π.app Z).hom y = 0 → ∃ x : G₁.obj Z, (φ.app Z).hom x = y)
    (hG₁ : IsFinitelyPresentedCo k G₁) (hG₂ : IsFinitelyPresentedCo k G₂) :
    IsFinitelyPresentedCo k G₃ := by
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := hG₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := hG₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₂0).mp hp₂
  obtain ⟨g, hg⟩ := lift_from_linearCoyoneda p₂ (fun Z => (hp₂' Z).1) (p₁ ≫ φ)
  have h0 : (linearCoyoneda k D).map (biprod.lift f₂ g).op ≫ (p₂ ≫ π) = 0 := by
    ext Z u
    let u' : X₂ ⊞ Y₁ ⟶ Z := u
    have hu : biprod.lift f₂ g ≫ u' = f₂ ≫ (biprod.inl ≫ u') + g ≫ (biprod.inr ≫ u') := by
      calc biprod.lift f₂ g ≫ u' = biprod.lift f₂ g ≫ (𝟙 (X₂ ⊞ Y₁) ≫ u') := by rw [Category.id_comp]
        _ = biprod.lift f₂ g ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ u') := by
          rw [biprod.total]
        _ = f₂ ≫ (biprod.inl ≫ u') + g ≫ (biprod.inr ≫ u') := by
          rw [Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
            ← Category.assoc, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
            Category.assoc, Category.assoc]
    change (π.app Z).hom ((p₂.app Z).hom (biprod.lift f₂ g ≫ u')) = 0
    rw [hu, map_add, map_add]
    have h1 : (p₂.app Z).hom (f₂ ≫ (biprod.inl ≫ u')) = 0 :=
      congrArg (fun τ : (linearCoyoneda k D).obj (op X₂) ⟶ G₂ => (τ.app Z).hom (biprod.inl ≫ u')) hp₂0
    have h2 : (π.app Z).hom ((p₂.app Z).hom (g ≫ (biprod.inr ≫ u'))) = 0 := by
      have hg' := congrArg (fun τ : (linearCoyoneda k D).obj (op Y₁) ⟶ G₂ => (τ.app Z).hom (biprod.inr ≫ u')) hg
      change (p₂.app Z).hom (g ≫ (biprod.inr ≫ u')) = (φ.app Z).hom ((p₁.app Z).hom (biprod.inr ≫ u')) at hg'
      rw [hg']
      exact congrArg (fun τ : G₁ ⟶ G₃ => (τ.app Z).hom ((p₁.app Z).hom (biprod.inr ≫ u'))) hComp
    rw [h1, map_zero, zero_add, h2]
  refine ⟨X₂ ⊞ Y₁, Y₂, biprod.lift f₂ g, p₂ ≫ π, h0,
    (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun Z => ?_⟩
  refine ⟨(hExact Z).1.comp (hp₂' Z).1, fun u hu => ?_⟩
  let u' : Y₂ ⟶ Z := u
  obtain ⟨y₁, hy₁⟩ := (hExact Z).2 _ hu
  obtain ⟨v, hv⟩ := (hp₁' Z).1 y₁
  let v' : Y₁ ⟶ Z := v
  have hsub : (p₂.app Z).hom (u' - g ≫ v') = 0 := by
    rw [map_sub]
    have hg' := congrArg (fun τ : (linearCoyoneda k D).obj (op Y₁) ⟶ G₂ => (τ.app Z).hom v') hg
    change (p₂.app Z).hom (g ≫ v') = (φ.app Z).hom ((p₁.app Z).hom v') at hg'
    rw [hg', hv, hy₁]
    exact sub_self _
  obtain ⟨w, hw⟩ := (hp₂' Z).2 (u' - g ≫ v') hsub
  let w' : X₂ ⟶ Z := w
  refine ⟨biprod.desc w' v', ?_⟩
  change biprod.lift f₂ g ≫ biprod.desc w' v' = u'
  rw [biprod.lift_desc]
  change f₂ ≫ w' = u' - g ≫ v' at hw
  rw [hw, sub_add_cancel]

/-- `IsFinitelyPresentedContra k` is closed under pointwise kernels when `D` has weak kernels. -/
theorem isFinitelyPresentedContra_of_pointwiseKernel {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    (hWK : HasWeakKernels D)
    {K F₁ F₂ : Dᵒᵖ ⥤ ModuleCat.{u} k} (ι : K ⟶ F₁) (φ : F₁ ⟶ F₂)
    (hComp : ι ≫ φ = 0)
    (hExact : ∀ Z : D, Function.Injective (ι.app (op Z)).hom ∧
      ∀ x : F₁.obj (op Z), (φ.app (op Z)).hom x = 0 → ∃ y : K.obj (op Z), (ι.app (op Z)).hom y = x)
    (hF₁ : IsFinitelyPresentedContra k F₁) (hF₂ : IsFinitelyPresentedContra k F₂) :
    IsFinitelyPresentedContra k K := by
  have hWK' : ∀ {X Y : D} (f : X ⟶ Y), ∃ (W : D) (w : W ⟶ X),
      w ≫ f = 0 ∧ ∀ {Z : D} (g : Z ⟶ X), g ≫ f = 0 → ∃ h : Z ⟶ W, h ≫ w = g :=
    hasWeakKernels_iff.mp hWK
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := hF₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := hF₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise_contra hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise_contra hp₂0).mp hp₂
  obtain ⟨g, hg⟩ := lift_from_linearYoneda p₂ (fun Z => (hp₂' Z).1) (p₁ ≫ φ)
  obtain ⟨W, w, hw0, hw⟩ := hWK' (biprod.desc g (-f₂))
  let π₁ : W ⟶ Y₁ := w ≫ biprod.fst
  let π₂ : W ⟶ X₂ := w ≫ biprod.snd
  have hπ_eq : π₁ ≫ g = π₂ ≫ f₂ := by
    have h1 : w ≫ biprod.desc g (-f₂) = π₁ ≫ g - π₂ ≫ f₂ := by
      calc w ≫ biprod.desc g (-f₂) = (w ≫ 𝟙 (Y₁ ⊞ X₂)) ≫ biprod.desc g (-f₂) := by rw [Category.comp_id]
        _ = (w ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ biprod.desc g (-f₂) := by
          rw [biprod.total]
        _ = π₁ ≫ g - π₂ ≫ f₂ := by
          simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
            biprod.inl_desc, biprod.inr_desc, Preadditive.comp_neg, sub_eq_add_neg, π₁, π₂]
    exact sub_eq_zero.mp (h1.symm.trans hw0)
  have hLiftKer : ∀ (Z : Dᵒᵖ) (t : Z.unop ⟶ W),
      (φ.app Z).hom ((p₁.app Z).hom (t ≫ π₁)) = 0 := fun Z t => by
    have hg' := congrArg (fun τ : (linearYoneda k D).obj Y₁ ⟶ F₂ => (τ.app Z).hom (t ≫ π₁)) hg
    change (p₂.app Z).hom ((t ≫ π₁) ≫ g) = (φ.app Z).hom ((p₁.app Z).hom (t ≫ π₁)) at hg'
    rw [← hg', Category.assoc, hπ_eq, ← Category.assoc]
    exact congrArg (fun τ : (linearYoneda k D).obj X₂ ⟶ F₂ => (τ.app Z).hom (t ≫ π₂)) hp₂0
  let q : (linearYoneda k D).obj W ⟶ K :=
    { app := fun Z => ModuleCat.ofHom
        { toFun := fun t => ((hExact Z.unop).2 _ (hLiftKer Z t)).choose
          map_add' := fun t₁ t₂ => (hExact Z.unop).1 (by
            rw [map_add, ((hExact Z.unop).2 _ (hLiftKer Z (t₁ + t₂))).choose_spec,
              ((hExact Z.unop).2 _ (hLiftKer Z t₁)).choose_spec,
              ((hExact Z.unop).2 _ (hLiftKer Z t₂)).choose_spec,
              Preadditive.add_comp, map_add])
          map_smul' := fun c t => (hExact Z.unop).1 (by
            change (ι.app Z).hom (((hExact Z.unop).2 _ (hLiftKer Z (c • t))).choose) =
              (ι.app Z).hom (c • ((hExact Z.unop).2 _ (hLiftKer Z t)).choose)
            rw [map_smul, ((hExact Z.unop).2 _ (hLiftKer Z (c • t))).choose_spec,
              ((hExact Z.unop).2 _ (hLiftKer Z t)).choose_spec,
              Linear.smul_comp, map_smul]) }
      naturality := fun {Z₁ Z₂} s => by
        ext t
        let t' : Z₁.unop ⟶ W := t
        apply (hExact Z₂.unop).1
        change (ι.app Z₂).hom (((hExact Z₂.unop).2 _ (hLiftKer Z₂ (s.unop ≫ t'))).choose) =
          (ι.app Z₂).hom ((K.map s).hom (((hExact Z₁.unop).2 _ (hLiftKer Z₁ t')).choose))
        rw [((hExact Z₂.unop).2 _ (hLiftKer Z₂ (s.unop ≫ t'))).choose_spec]
        have hnatι := congrArg (fun τ : K.obj Z₁ ⟶ F₁.obj Z₂ => τ.hom (((hExact Z₁.unop).2 _ (hLiftKer Z₁ t')).choose))
          (ι.naturality s)
        change (ι.app Z₂).hom ((K.map s).hom _) = (F₁.map s).hom ((ι.app Z₁).hom _) at hnatι
        rw [hnatι, ((hExact Z₁.unop).2 _ (hLiftKer Z₁ t')).choose_spec]
        have hnatp := congrArg (fun τ => τ.hom (t' ≫ π₁)) (p₁.naturality s)
        change (p₁.app Z₂).hom (s.unop ≫ t' ≫ π₁) = (F₁.map s).hom ((p₁.app Z₁).hom (t' ≫ π₁)) at hnatp
        rw [← hnatp, Category.assoc] }
  have hqι : ∀ (Z : D) (t : Z ⟶ W), (ι.app (op Z)).hom ((q.app (op Z)).hom t) =
      (p₁.app (op Z)).hom (t ≫ π₁) := fun Z t =>
    ((hExact Z).2 _ (hLiftKer (op Z) t)).choose_spec
  obtain ⟨W', w', hw'0, hw'⟩ := hWK' (biprod.desc π₁ (-f₁))
  let d : W' ⟶ W := w' ≫ biprod.fst
  let d₂ : W' ⟶ X₁ := w' ≫ biprod.snd
  have hd_eq : d ≫ π₁ = d₂ ≫ f₁ := by
    have h1 : w' ≫ biprod.desc π₁ (-f₁) = d ≫ π₁ - d₂ ≫ f₁ := by
      calc w' ≫ biprod.desc π₁ (-f₁) = (w' ≫ 𝟙 (W ⊞ X₁)) ≫ biprod.desc π₁ (-f₁) := by rw [Category.comp_id]
        _ = (w' ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ biprod.desc π₁ (-f₁) := by
          rw [biprod.total]
        _ = d ≫ π₁ - d₂ ≫ f₁ := by
          simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
            biprod.inl_desc, biprod.inr_desc, Preadditive.comp_neg, sub_eq_add_neg, d, d₂]
    exact sub_eq_zero.mp (h1.symm.trans hw'0)
  have h0 : (linearYoneda k D).map d ≫ q = 0 := by
    ext Z r
    let r' : Z.unop ⟶ W' := r
    apply (hExact Z.unop).1
    change (ι.app Z).hom ((q.app Z).hom (r' ≫ d)) = (ι.app Z).hom 0
    rw [map_zero, hqι Z.unop (r' ≫ d), Category.assoc, hd_eq, ← Category.assoc]
    exact congrArg (fun τ : (linearYoneda k D).obj X₁ ⟶ F₁ => (τ.app Z).hom (r' ≫ d₂)) hp₁0
  refine ⟨W', W, d, q, h0, (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun Z => ?_⟩
  refine ⟨fun y => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu⟩ := (hp₁' Z).1 ((ι.app (op Z)).hom y)
    let u' : Z ⟶ Y₁ := u
    have hφ0 : (p₂.app (op Z)).hom (u' ≫ g) = 0 := by
      have hg' := congrArg (fun τ : (linearYoneda k D).obj Y₁ ⟶ F₂ => (τ.app (op Z)).hom u') hg
      change (p₂.app (op Z)).hom (u' ≫ g) = (φ.app (op Z)).hom ((p₁.app (op Z)).hom u') at hg'
      rw [hg', hu]
      exact congrArg (fun τ : K ⟶ F₂ => (τ.app (op Z)).hom y) hComp
    obtain ⟨v, hv⟩ := (hp₂' Z).2 (u' ≫ g) hφ0
    let v' : Z ⟶ X₂ := v
    have hker : biprod.lift u' v' ≫ biprod.desc g (-f₂) = 0 := by
      rw [biprod.lift_desc, Preadditive.comp_neg]
      change v' ≫ f₂ = u' ≫ g at hv
      rw [hv, add_neg_cancel]
    obtain ⟨t, ht⟩ := hw (biprod.lift u' v') hker
    refine ⟨t, (hExact Z).1 ?_⟩
    rw [hqι Z t]
    have ht1 : t ≫ π₁ = u' := by
      dsimp only [π₁]; rw [← Category.assoc, ht, biprod.lift_fst]
    rw [ht1, hu]
  · let t' : Z ⟶ W := t
    have hp1_0 : (p₁.app (op Z)).hom (t' ≫ π₁) = 0 := by
      rw [← hqι Z t', ht, map_zero]
    obtain ⟨s, hs⟩ := (hp₁' Z).2 (t' ≫ π₁) hp1_0
    let s' : Z ⟶ X₁ := s
    have hker : biprod.lift t' s' ≫ biprod.desc π₁ (-f₁) = 0 := by
      rw [biprod.lift_desc, Preadditive.comp_neg]
      change s' ≫ f₁ = t' ≫ π₁ at hs
      rw [hs, add_neg_cancel]
    obtain ⟨r, hr⟩ := hw' (biprod.lift t' s') hker
    refine ⟨r, ?_⟩
    change r ≫ d = t'
    dsimp only [d]; rw [← Category.assoc, hr, biprod.lift_fst]

/-- `IsFinitelyPresentedCo k` is closed under pointwise kernels when `D` has weak cokernels. -/
theorem isFinitelyPresentedCo_of_pointwiseKernel {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    (hWC : HasWeakCokernels D)
    {K G₁ G₂ : D ⥤ ModuleCat.{u} k} (ι : K ⟶ G₁) (φ : G₁ ⟶ G₂)
    (hComp : ι ≫ φ = 0)
    (hExact : ∀ Z : D, Function.Injective (ι.app Z).hom ∧
      ∀ x : G₁.obj Z, (φ.app Z).hom x = 0 → ∃ y : K.obj Z, (ι.app Z).hom y = x)
    (hG₁ : IsFinitelyPresentedCo k G₁) (hG₂ : IsFinitelyPresentedCo k G₂) :
    IsFinitelyPresentedCo k K := by
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := hG₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := hG₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₂0).mp hp₂
  obtain ⟨g, hg⟩ := lift_from_linearCoyoneda p₂ (fun Z => (hp₂' Z).1) (p₁ ≫ φ)
  obtain ⟨W, w, hw0, hw⟩ := hWC (biprod.lift g (-f₂))
  let π₁ : Y₁ ⟶ W := biprod.inl ≫ w
  let π₂ : X₂ ⟶ W := biprod.inr ≫ w
  have hπ_eq : g ≫ π₁ = f₂ ≫ π₂ := by
    have h1 : biprod.lift g (-f₂) ≫ w = g ≫ π₁ - f₂ ≫ π₂ := by
      calc biprod.lift g (-f₂) ≫ w = biprod.lift g (-f₂) ≫ (𝟙 (Y₁ ⊞ X₂) ≫ w) := by rw [Category.id_comp]
        _ = biprod.lift g (-f₂) ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ w) := by
          rw [biprod.total]
        _ = g ≫ π₁ - f₂ ≫ π₂ := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.neg_comp,
            sub_eq_add_neg, π₁, π₂]
    exact sub_eq_zero.mp (h1.symm.trans hw0)
  have hLiftKer : ∀ (Z : D) (t : W ⟶ Z),
      (φ.app Z).hom ((p₁.app Z).hom (π₁ ≫ t)) = 0 := fun Z t => by
    have hg' := congrArg (fun τ : (linearCoyoneda k D).obj (op Y₁) ⟶ G₂ => (τ.app Z).hom (π₁ ≫ t)) hg
    change (p₂.app Z).hom (g ≫ (π₁ ≫ t)) = (φ.app Z).hom ((p₁.app Z).hom (π₁ ≫ t)) at hg'
    rw [← hg', ← Category.assoc, hπ_eq, Category.assoc]
    exact congrArg (fun τ : (linearCoyoneda k D).obj (op X₂) ⟶ G₂ => (τ.app Z).hom (π₂ ≫ t)) hp₂0
  let q : (linearCoyoneda k D).obj (op W) ⟶ K :=
    { app := fun Z => ModuleCat.ofHom
        { toFun := fun t => ((hExact Z).2 _ (hLiftKer Z t)).choose
          map_add' := fun t₁ t₂ => (hExact Z).1 (by
            rw [map_add, ((hExact Z).2 _ (hLiftKer Z (t₁ + t₂))).choose_spec,
              ((hExact Z).2 _ (hLiftKer Z t₁)).choose_spec,
              ((hExact Z).2 _ (hLiftKer Z t₂)).choose_spec,
              Preadditive.comp_add, map_add])
          map_smul' := fun c t => (hExact Z).1 (by
            change (ι.app Z).hom (((hExact Z).2 _ (hLiftKer Z (c • t))).choose) =
              (ι.app Z).hom (c • ((hExact Z).2 _ (hLiftKer Z t)).choose)
            rw [map_smul, ((hExact Z).2 _ (hLiftKer Z (c • t))).choose_spec,
              ((hExact Z).2 _ (hLiftKer Z t)).choose_spec,
              Linear.comp_smul, map_smul]) }
      naturality := fun {Z₁ Z₂} s => by
        ext t
        let t' : W ⟶ Z₁ := t
        apply (hExact Z₂).1
        change (ι.app Z₂).hom (((hExact Z₂).2 _ (hLiftKer Z₂ (t' ≫ s))).choose) =
          (ι.app Z₂).hom ((K.map s).hom (((hExact Z₁).2 _ (hLiftKer Z₁ t')).choose))
        rw [((hExact Z₂).2 _ (hLiftKer Z₂ (t' ≫ s))).choose_spec]
        have hnatι := congrArg (fun τ : K.obj Z₁ ⟶ G₁.obj Z₂ => τ.hom (((hExact Z₁).2 _ (hLiftKer Z₁ t')).choose))
          (ι.naturality s)
        change (ι.app Z₂).hom ((K.map s).hom _) = (G₁.map s).hom ((ι.app Z₁).hom _) at hnatι
        rw [hnatι, ((hExact Z₁).2 _ (hLiftKer Z₁ t')).choose_spec]
        have hnatp := congrArg (fun τ => τ.hom (π₁ ≫ t')) (p₁.naturality s)
        change (p₁.app Z₂).hom ((π₁ ≫ t') ≫ s) = (G₁.map s).hom ((p₁.app Z₁).hom (π₁ ≫ t')) at hnatp
        rw [← hnatp]; simp only [π₁, Category.assoc] }
  have hqι : ∀ (Z : D) (t : W ⟶ Z), (ι.app Z).hom ((q.app Z).hom t) =
      (p₁.app Z).hom (π₁ ≫ t) := fun Z t =>
    ((hExact Z).2 _ (hLiftKer Z t)).choose_spec
  obtain ⟨W', w', hw'0, hw'⟩ := hWC (biprod.lift π₁ (-f₁))
  let d : W ⟶ W' := biprod.inl ≫ w'
  let d₂ : X₁ ⟶ W' := biprod.inr ≫ w'
  have hd_eq : π₁ ≫ d = f₁ ≫ d₂ := by
    have h1 : biprod.lift π₁ (-f₁) ≫ w' = π₁ ≫ d - f₁ ≫ d₂ := by
      calc biprod.lift π₁ (-f₁) ≫ w' = biprod.lift π₁ (-f₁) ≫ (𝟙 (W ⊞ X₁) ≫ w') := by rw [Category.id_comp]
        _ = biprod.lift π₁ (-f₁) ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ w') := by
          rw [biprod.total]
        _ = π₁ ≫ d - f₁ ≫ d₂ := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.neg_comp,
            sub_eq_add_neg, d, d₂]
    exact sub_eq_zero.mp (h1.symm.trans hw'0)
  have h0 : (linearCoyoneda k D).map d.op ≫ q = 0 := by
    ext Z r
    let r' : W' ⟶ Z := r
    apply (hExact Z).1
    change (ι.app Z).hom ((q.app Z).hom (d ≫ r')) = (ι.app Z).hom 0
    rw [map_zero, hqι Z (d ≫ r'), ← Category.assoc, hd_eq, Category.assoc]
    exact congrArg (fun τ : (linearCoyoneda k D).obj (op X₁) ⟶ G₁ => (τ.app Z).hom (d₂ ≫ r')) hp₁0
  refine ⟨W', W, d, q, h0, (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun Z => ?_⟩
  refine ⟨fun y => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu⟩ := (hp₁' Z).1 ((ι.app Z).hom y)
    let u' : Y₁ ⟶ Z := u
    have hφ0 : (p₂.app Z).hom (g ≫ u') = 0 := by
      have hg' := congrArg (fun τ : (linearCoyoneda k D).obj (op Y₁) ⟶ G₂ => (τ.app Z).hom u') hg
      change (p₂.app Z).hom (g ≫ u') = (φ.app Z).hom ((p₁.app Z).hom u') at hg'
      rw [hg', hu]
      exact congrArg (fun τ : K ⟶ G₂ => (τ.app Z).hom y) hComp
    obtain ⟨v, hv⟩ := (hp₂' Z).2 (g ≫ u') hφ0
    let v' : X₂ ⟶ Z := v
    have hker : biprod.lift g (-f₂) ≫ biprod.desc u' v' = 0 := by
      rw [biprod.lift_desc, Preadditive.neg_comp]
      change f₂ ≫ v' = g ≫ u' at hv
      rw [hv, add_neg_cancel]
    obtain ⟨t, ht⟩ := hw (biprod.desc u' v') hker
    refine ⟨t, (hExact Z).1 ?_⟩
    rw [hqι Z t]
    have ht1 : π₁ ≫ t = u' := by
      dsimp only [π₁]; rw [Category.assoc, ht, biprod.inl_desc]
    rw [ht1, hu]
  · let t' : W ⟶ Z := t
    have hp1_0 : (p₁.app Z).hom (π₁ ≫ t') = 0 := by
      rw [← hqι Z t', ht, map_zero]
    obtain ⟨s, hs⟩ := (hp₁' Z).2 (π₁ ≫ t') hp1_0
    let s' : X₁ ⟶ Z := s
    have hker : biprod.lift π₁ (-f₁) ≫ biprod.desc t' s' = 0 := by
      rw [biprod.lift_desc, Preadditive.neg_comp]
      change f₁ ≫ s' = π₁ ≫ t' at hs
      rw [hs, add_neg_cancel]
    obtain ⟨r, hr⟩ := hw' (biprod.desc t' s') hker
    refine ⟨r, ?_⟩
    change d ≫ r = t'
    dsimp only [d]; rw [Category.assoc, hr, biprod.inl_desc]

/-- Representable functors are finitely presented. -/
theorem isFinitelyPresentedContra_representable {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [Linear k D] (Y : D) :
    IsFinitelyPresentedContra k ((linearYoneda k D).obj Y) := by
  have h0 : (linearYoneda k D).map (0 : (0 : D) ⟶ Y) ≫ 𝟙 ((linearYoneda k D).obj Y) = 0 := by
    ext X f; change (f : X.unop ⟶ 0) ≫ 0 = 0; rw [Limits.comp_zero]
  refine ⟨0, Y, 0, 𝟙 _, h0, (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun Z => ?_⟩
  exact ⟨Function.surjective_id, fun y hy => ⟨0, by change (0 : Z ⟶ 0) ≫ 0 = y; rw [Limits.zero_comp]; exact hy.symm⟩⟩

theorem isFinitelyPresentedCo_corepresentable {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [Linear k D] (Y : D) :
    IsFinitelyPresentedCo k ((linearCoyoneda k D).obj (op Y)) := by
  have h0 : (linearCoyoneda k D).map (0 : Y ⟶ (0 : D)).op ≫ 𝟙 ((linearCoyoneda k D).obj (op Y)) = 0 := by
    ext X f; change (0 : Y ⟶ 0) ≫ (f : 0 ⟶ X) = 0; rw [Limits.zero_comp]
  refine ⟨0, Y, 0, 𝟙 _, h0, (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun Z => ?_⟩
  exact ⟨Function.surjective_id, fun y hy => ⟨0, by change (0 : Y ⟶ 0) ≫ 0 = y; rw [Limits.zero_comp]; exact hy.symm⟩⟩

/-- Pointwise dual of an exact sequence `A → B → C → 0` is `0 → D(C) → D(B) → D(A)`. -/
private theorem dualMap_exact_of_surj_exact {V₁ V₂ V₃ : Type u}
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [Module k V₁] [Module k V₂] [Module k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃)
    (hsurj : Function.Surjective g)
    (hex : ∀ y : V₂, g y = 0 → ∃ x : V₁, f x = y) :
    Function.Injective (LinearMap.dualMap g) ∧
      ∀ ψ : Module.Dual k V₂, LinearMap.dualMap f ψ = 0 →
        ∃ φ : Module.Dual k V₃, LinearMap.dualMap g φ = ψ := by
  constructor
  · intro φ₁ φ₂ h
    apply LinearMap.ext; intro z
    obtain ⟨y, rfl⟩ := hsurj z
    exact LinearMap.congr_fun h y
  · intro ψ hψ
    obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
    refine ⟨ψ.comp s, ?_⟩
    apply LinearMap.ext; intro y
    change ψ (s (g y)) = ψ y
    have hker : g (y - s (g y)) = 0 := by
      rw [map_sub, show g (s (g y)) = g y from LinearMap.congr_fun hs (g y), sub_self]
    obtain ⟨x, hx⟩ := hex _ hker
    have h0 : ψ (y - s (g y)) = 0 := by
      rw [← hx]; exact LinearMap.congr_fun hψ x
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm

/-- Pointwise dual of an exact sequence `0 → A → B → C` is `D(C) → D(B) → D(A) → 0`. -/
private theorem dualMap_surj_exact_of_inj_exact {V₁ V₂ V₃ : Type u}
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [Module k V₁] [Module k V₂] [Module k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃)
    (hinj : Function.Injective f)
    (hex : ∀ y : V₂, g y = 0 → ∃ x : V₁, f x = y) :
    Function.Surjective (LinearMap.dualMap f) ∧
      ∀ ψ : Module.Dual k V₂, LinearMap.dualMap f ψ = 0 →
        ∃ φ : Module.Dual k V₃, LinearMap.dualMap g φ = ψ := by
  constructor
  · intro φ
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨φ.comp r, ?_⟩
    apply LinearMap.ext; intro x
    change φ (r (f x)) = φ x
    rw [show r (f x) = x from LinearMap.congr_fun hr x]
  · intro ψ hψ
    obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr g.surjective_rangeRestrict)
    obtain ⟨r, hr⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    refine ⟨(ψ.comp s).comp r, ?_⟩
    apply LinearMap.ext; intro y
    change ψ (s (r (g y))) = ψ y
    have hrg : r (g y) = g.rangeRestrict y := LinearMap.congr_fun hr (g.rangeRestrict y)
    rw [hrg]
    have hker : g (y - s (g.rangeRestrict y)) = 0 := by
      rw [map_sub]
      have h1 : g.rangeRestrict (s (g.rangeRestrict y)) = g.rangeRestrict y :=
        LinearMap.congr_fun hs (g.rangeRestrict y)
      have h2 := congrArg Subtype.val h1
      change g (s (g.rangeRestrict y)) = g y at h2
      rw [h2, sub_self]
    obtain ⟨x, hx⟩ := hex _ hker
    have h0 : ψ (y - s (g.rangeRestrict y)) = 0 := by
      rw [← hx]; exact LinearMap.congr_fun hψ x
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm

/-- Restricted contravariant Hom functor `Hom_Λ(-, M)|_𝒞 : 𝒞ᵒᵖ ⥤ ModuleCat k`. -/
noncomputable def restrictedHomContra {Λ : Type u} [Ring Λ] [Algebra k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (𝒞 : ObjectProperty (RightMod Λ)) (M : RightMod Λ) :
    𝒞.FullSubcategoryᵒᵖ ⥤ ModuleCat.{u} k :=
  𝒞.ι.op ⋙ (linearYoneda k (RightMod Λ)).obj M

/-- Restricted covariant Hom functor `Hom_Λ(M, -)|_𝒞 : 𝒞 ⥤ ModuleCat k`. -/
noncomputable def restrictedHomCo {Λ : Type u} [Ring Λ] [Algebra k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (𝒞 : ObjectProperty (RightMod Λ)) (M : RightMod Λ) :
    𝒞.FullSubcategory ⥤ ModuleCat.{u} k :=
  𝒞.ι ⋙ (linearCoyoneda k (RightMod Λ)).obj (op M)

/-- Canonical isomorphism `pointwiseDualContra k (Hom_Λ(-, DΛ)|_𝒞) ≅ Hom_Λ(Λ, -)|_𝒞`. -/
noncomputable def pointwiseDualContra_DΛ_iso {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (𝒞 : ObjectProperty (RightMod Λ)) :
    pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (DΛ k Λ)) ≅
      restrictedHomCo (k := k) 𝒞 (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  haveI : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  -- For any `U : RightMod Λ`, `(U ⟶ DΛ) ≃ₗ[k] Dual_k(U.obj)` via `f ↦ (u ↦ (f u).toDual 1)`.
  let homToDual (U : RightMod Λ) :
      letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
      (U ⟶ DΛ k Λ) ≃ₗ[k] Module.Dual k U.obj :=
    letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    letI : Module k (FGModuleCat.of Λ Λ).obj := Module.compHom _ (algebraMap k Λ)
    { toFun := fun f =>
        { toFun := fun u => (f.hom.hom u).toDual (1 : Λ)
          map_add' := fun u₁ u₂ => by
            change (f.hom.hom (u₁ + u₂)).toDual 1 = _
            rw [map_add]; rfl
          map_smul' := fun c u => by
            change (f.hom.hom (algebraMap k Λᵐᵒᵖ c • u)).toDual 1 = c * (f.hom.hom u).toDual 1
            rw [map_smul]
            change (f.hom.hom u).toDual (algebraMap k Λ c • (1 : Λ)) = c * (f.hom.hom u).toDual 1
            exact (f.hom.hom u).toDual.map_smul c (1 : Λ) }
      invFun := fun φ => FGModuleCat.ofHom
        { toFun := fun u =>
            ⟨{ toFun := fun a => φ (MulOpposite.op a • u)
               map_add' := fun a b => by rw [MulOpposite.op_add, add_smul, map_add]
               map_smul' := fun c a => by
                 change φ (MulOpposite.op (algebraMap k Λ c * a) • u) = c * φ (MulOpposite.op a • u)
                 rw [Algebra.commutes, MulOpposite.op_mul, mul_smul]
                 exact φ.map_smul c (MulOpposite.op a • u) }⟩
          map_add' := fun u₁ u₂ => by
            apply RightDualMod.ext; apply LinearMap.ext; intro a
            change φ (MulOpposite.op a • (u₁ + u₂)) = φ (MulOpposite.op a • u₁) + φ (MulOpposite.op a • u₂)
            rw [smul_add, map_add]
          map_smul' := fun a u => by
            apply RightDualMod.ext; apply LinearMap.ext; intro b
            change φ (MulOpposite.op b • (a • u)) = φ (MulOpposite.op (a.unop * b) • u)
            rw [smul_smul, MulOpposite.op_mul, MulOpposite.op_unop] }
      left_inv := fun f => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        apply RightDualMod.ext; apply LinearMap.ext; intro a
        change (f.hom.hom (MulOpposite.op a • u)).toDual 1 = (f.hom.hom u).toDual a
        rw [map_smul]
        change (f.hom.hom u).toDual (a * 1) = (f.hom.hom u).toDual a
        rw [mul_one]
      right_inv := fun φ => LinearMap.ext fun u => by
        change φ ((1 : Λᵐᵒᵖ) • u) = φ u
        rw [one_smul]
      map_add' := fun f g => by apply LinearMap.ext; intro u; rfl
      map_smul' := fun c f => by
        apply LinearMap.ext; intro u
        change (f.hom.hom u).toDual (algebraMap k Λ c * 1) = c * (f.hom.hom u).toDual 1
        exact (f.hom.hom u).toDual.map_smul c 1 }
  -- Also `(ΛMod ⟶ U) ≃ₗ[k] U.obj` via `f ↦ f 1`.
  let homFromΛ (U : RightMod Λ) :
      letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
      (ΛMod ⟶ U) ≃ₗ[k] U.obj :=
    letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    { toFun := fun f => f.hom.hom (1 : Λᵐᵒᵖ)
      invFun := fun u => FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ U.obj u)
      left_inv := fun f => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
        change a • f.hom.hom (1 : Λᵐᵒᵖ) = f.hom.hom a
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun u => one_smul Λᵐᵒᵖ u
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => rfl }
  refine NatIso.ofComponents (fun U => ?_) (fun {U₁ U₂} g => ?_)
  · letI : Module k U.obj.obj := Module.compHom U.obj.obj (algebraMap k Λᵐᵒᵖ)
    haveI : IsScalarTower k Λᵐᵒᵖ U.obj.obj := isScalarTower_compHom k Λᵐᵒᵖ U.obj.obj
    haveI : Module.Finite k U.obj.obj := Module.Finite.trans Λᵐᵒᵖ U.obj.obj
    let e : Module.Dual k (U.obj ⟶ DΛ k Λ) ≃ₗ[k] (ΛMod ⟶ U.obj) :=
      ((homToDual U.obj).symm.dualMap.trans (Module.evalEquiv k U.obj.obj).symm).trans
        (homFromΛ U.obj).symm
    exact e.toModuleIso
  · ext ψ
    let : Module k U₁.obj.obj := Module.compHom U₁.obj.obj (algebraMap k Λᵐᵒᵖ)
    let : Module k U₂.obj.obj := Module.compHom U₂.obj.obj (algebraMap k Λᵐᵒᵖ)
    have : IsScalarTower k Λᵐᵒᵖ U₁.obj.obj := isScalarTower_compHom k Λᵐᵒᵖ U₁.obj.obj
    have : IsScalarTower k Λᵐᵒᵖ U₂.obj.obj := isScalarTower_compHom k Λᵐᵒᵖ U₂.obj.obj
    have : Module.Finite k U₁.obj.obj := Module.Finite.trans Λᵐᵒᵖ U₁.obj.obj
    have : Module.Finite k U₂.obj.obj := Module.Finite.trans Λᵐᵒᵖ U₂.obj.obj
    let ψ' : Module.Dual k (U₁.obj ⟶ DΛ k Λ) := ψ
    let ψ₂ : Module.Dual k (U₂.obj ⟶ DΛ k Λ) :=
      LinearMap.dualMap ((restrictedHomContra (k := k) 𝒞 (DΛ k Λ)).map g.op).hom ψ'
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
    -- Use `homFromΛ` injectivity + `evalEquiv` injectivity!
    have h1 :
        (Module.evalEquiv k U₂.obj.obj).symm ((homToDual U₂.obj).symm.dualMap ψ₂) =
        g.hom.hom.hom ((Module.evalEquiv k U₁.obj.obj).symm ((homToDual U₁.obj).symm.dualMap ψ')) := by
      apply (Module.evalEquiv k U₂.obj.obj).injective
      rw [(Module.evalEquiv k U₂.obj.obj).apply_symm_apply]
      apply LinearMap.ext; intro φ
      change ψ' (g.hom ≫ (homToDual U₂.obj).symm φ) =
        φ (g.hom.hom.hom ((Module.evalEquiv k U₁.obj.obj).symm ((homToDual U₁.obj).symm.dualMap ψ')))
      let gLin : U₁.obj.obj →ₗ[k] U₂.obj.obj :=
        { toFun := g.hom.hom.hom
          map_add' := g.hom.hom.hom.map_add'
          map_smul' := fun c u => by
            change g.hom.hom.hom (algebraMap k Λᵐᵒᵖ c • u) =
              algebraMap k Λᵐᵒᵖ c • g.hom.hom.hom u
            rw [map_smul] }
      let φ₁ : Module.Dual k U₁.obj.obj := φ.comp gLin
      have hcomp : g.hom ≫ (homToDual U₂.obj).symm φ = (homToDual U₁.obj).symm φ₁ := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        apply RightDualMod.ext; refine DFunLike.ext _ _ fun r => ?_
        change φ (MulOpposite.op r • g.hom.hom.hom u) = φ (g.hom.hom.hom (MulOpposite.op r • u))
        exact congrArg φ (g.hom.hom.hom.map_smul (MulOpposite.op r) u).symm
      rw [hcomp]
      have hev := LinearMap.congr_fun
        ((Module.evalEquiv k U₁.obj.obj).apply_symm_apply ((homToDual U₁.obj).symm.dualMap ψ')) φ₁
      exact hev.symm
    change a • (Module.evalEquiv k U₂.obj.obj).symm ((homToDual U₂.obj).symm.dualMap ψ₂) =
      g.hom.hom.hom (a • (Module.evalEquiv k U₁.obj.obj).symm ((homToDual U₁.obj).symm.dualMap ψ'))
    rw [map_smul, h1]

/-- Canonical isomorphism `pointwiseDualCo k (Hom_Λ(Λ, -)|_𝒞) ≅ Hom_Λ(-, DΛ)|_𝒞`. -/
noncomputable def pointwiseDualCo_Λ_iso {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    (𝒞 : ObjectProperty (RightMod Λ)) :
    pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ)) ≅
      restrictedHomContra (k := k) 𝒞 (DΛ k Λ) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  -- Direct dual of `pointwiseDualContra_DΛ_iso` via finite-dim double duality!
  haveI : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  let e1 := pointwiseDualContra_DΛ_iso (k := k) (Λ := Λ) 𝒞
  let eDual : pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 ΛMod) ≅
      pointwiseDualCo k (pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (DΛ k Λ))) :=
    NatIso.ofComponents
      (fun U => (LinearEquiv.dualMap (e1.app U.unop).toLinearEquiv).toModuleIso)
      (fun {U₁ U₂} f => by
        ext φ; apply LinearMap.ext; intro ψ
        let φ' : Module.Dual k ((restrictedHomCo (k := k) 𝒞 ΛMod).obj U₁.unop) := φ
        have hnat := congrArg (fun τ => τ.hom ψ) (e1.hom.naturality f.unop)
        exact congrArg φ' hnat.symm)
  let eDD : pointwiseDualCo k (pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (DΛ k Λ))) ≅
      restrictedHomContra (k := k) 𝒞 (DΛ k Λ) :=
    NatIso.ofComponents
      (fun U => by
        have : Module.Finite k (U.unop.obj ⟶ DΛ k Λ) :=
          module_finite_hom_rightMod (k := k) U.unop.obj (DΛ k Λ)
        exact (Module.evalEquiv k (U.unop.obj ⟶ DΛ k Λ)).symm.toModuleIso)
      (fun {U₁ U₂} f => by
        have : Module.Finite k (U₁.unop.obj ⟶ DΛ k Λ) :=
          module_finite_hom_rightMod (k := k) U₁.unop.obj (DΛ k Λ)
        have : Module.Finite k (U₂.unop.obj ⟶ DΛ k Λ) :=
          module_finite_hom_rightMod (k := k) U₂.unop.obj (DΛ k Λ)
        ext Φ
        let Φ' : Module.Dual k (Module.Dual k (U₁.unop.obj ⟶ DΛ k Λ)) := Φ
        apply (Module.evalEquiv k (U₂.unop.obj ⟶ DΛ k Λ)).injective
        let res : Module.Dual k (Module.Dual k (U₂.unop.obj ⟶ DΛ k Λ)) :=
          LinearMap.dualMap (LinearMap.dualMap ((restrictedHomContra (k := k) 𝒞 (DΛ k Λ)).map f).hom) Φ'
        change (Module.evalEquiv k (U₂.unop.obj ⟶ DΛ k Λ))
            ((Module.evalEquiv k (U₂.unop.obj ⟶ DΛ k Λ)).symm res) = _
        rw [(Module.evalEquiv k _).apply_symm_apply]
        apply LinearMap.ext; intro ψ
        let ψ' : Module.Dual k (U₁.unop.obj ⟶ DΛ k Λ) :=
          LinearMap.dualMap ((restrictedHomContra (k := k) 𝒞 (DΛ k Λ)).map f).hom ψ
        have hev := LinearMap.congr_fun
          ((Module.evalEquiv k (U₁.unop.obj ⟶ DΛ k Λ)).apply_symm_apply Φ') ψ'
        exact hev.symm)
  exact eDual ≪≫ eDD

/-- Finite-dimensional double duality for contravariant functors: if `F.obj X` is finite-dim
for every `X`, then `F ≅ pointwiseDualCo k (pointwiseDualContra k F)`. -/
noncomputable def doubleDualContraIso {D : Type v} [Category.{u} D]
    (F : Dᵒᵖ ⥤ ModuleCat.{u} k) [∀ X : Dᵒᵖ, Module.Finite k (F.obj X)] :
    F ≅ pointwiseDualCo k (pointwiseDualContra k F) :=
  NatIso.ofComponents
    (fun X => (Module.evalEquiv k (F.obj X)).toModuleIso)
    (fun {X Y} f => by ext x; apply LinearMap.ext; intro φ; rfl)

/-- Finite-dimensional double duality for covariant functors. -/
noncomputable def doubleDualCoIso {D : Type v} [Category.{u} D]
    (G : D ⥤ ModuleCat.{u} k) [∀ X : D, Module.Finite k (G.obj X)] :
    G ≅ pointwiseDualContra k (pointwiseDualCo k G) :=
  NatIso.ofComponents
    (fun X => (Module.evalEquiv k (G.obj X)).toModuleIso)
    (fun {X Y} f => by ext x; apply LinearMap.ext; intro φ; rfl)

/-- Pointwise dual of a contravariant finitely presented functor is a pointwise kernel of
pointwise duals of representables. -/
theorem isFinitelyPresentedCo_pointwiseDualContra_of_rep {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    (hWC : HasWeakCokernels D)
    (hRep : ∀ Y : D, IsFinitelyPresentedCo k (pointwiseDualContra k ((linearYoneda k D).obj Y)))
    (F : Dᵒᵖ ⥤ ModuleCat.{u} k) (hF : IsFinitelyPresentedContra k F) :
    IsFinitelyPresentedCo k (pointwiseDualContra k F) := by
  obtain ⟨X, Y, f, p, hp0, hp⟩ := hF
  have hp' := (isColimit_cokernelCofork_iff_pointwise_contra hp0).mp hp
  let ι : pointwiseDualContra k F ⟶ pointwiseDualContra k ((linearYoneda k D).obj Y) :=
    { app := fun Z => ModuleCat.ofHom (LinearMap.dualMap (p.app (op Z)).hom)
      naturality := fun {Z₁ Z₂} g => by
        ext φ; apply LinearMap.ext; intro u
        let φ' : Module.Dual k (F.obj (op Z₁)) := φ
        exact congrArg φ' (congrArg (fun τ => τ.hom u) (p.naturality g.op)).symm }
  let φ : pointwiseDualContra k ((linearYoneda k D).obj Y) ⟶
      pointwiseDualContra k ((linearYoneda k D).obj X) :=
    { app := fun Z => ModuleCat.ofHom (LinearMap.dualMap (((linearYoneda k D).map f).app (op Z)).hom)
      naturality := fun {Z₁ Z₂} g => by
        ext ψ; apply LinearMap.ext; intro u
        let ψ' : Module.Dual k (Z₁ ⟶ Y) := ψ
        let u' : Z₂ ⟶ X := u
        change ψ' (g ≫ (u' ≫ f)) = ψ' ((g ≫ u') ≫ f); rw [Category.assoc] }
  have hComp : ι ≫ φ = 0 := by
    ext Z ψ; apply LinearMap.ext; intro u
    let ψ' : Module.Dual k (F.obj (op Z)) := ψ
    let u' : Z ⟶ X := u
    change ψ' ((p.app (op Z)).hom (u' ≫ f)) = 0
    have h0 := congrArg (fun τ : (linearYoneda k D).obj X ⟶ F => (τ.app (op Z)).hom u') hp0
    change (p.app (op Z)).hom (u' ≫ f) = 0 at h0
    rw [h0, map_zero]
  refine isFinitelyPresentedCo_of_pointwiseKernel hWC ι φ hComp (fun Z => ?_) (hRep Y) (hRep X)
  exact dualMap_exact_of_surj_exact (((linearYoneda k D).map f).app (op Z)).hom (p.app (op Z)).hom
    (hp' Z).1 (hp' Z).2

/-- Dual: pointwise dual of a covariant finitely presented functor is finitely presented
contravariant once duals of corepresentables are. -/
theorem isFinitelyPresentedContra_pointwiseDualCo_of_corep {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    (hWK : HasWeakKernels D)
    (hCorep : ∀ Y : D, IsFinitelyPresentedContra k
      (pointwiseDualCo k ((linearCoyoneda k D).obj (op Y))))
    (G : D ⥤ ModuleCat.{u} k) (hG : IsFinitelyPresentedCo k G) :
    IsFinitelyPresentedContra k (pointwiseDualCo k G) := by
  obtain ⟨X, Y, f, p, hp0, hp⟩ := hG
  have hp' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp0).mp hp
  let ι : pointwiseDualCo k G ⟶ pointwiseDualCo k ((linearCoyoneda k D).obj (op Y)) :=
    { app := fun Z => ModuleCat.ofHom (LinearMap.dualMap (p.app Z.unop).hom)
      naturality := fun {Z₁ Z₂} g => by
        ext φ; apply LinearMap.ext; intro u
        let φ' : Module.Dual k (G.obj Z₁.unop) := φ
        exact congrArg φ' (congrArg (fun τ => τ.hom u) (p.naturality g.unop)).symm }
  let φ : pointwiseDualCo k ((linearCoyoneda k D).obj (op Y)) ⟶
      pointwiseDualCo k ((linearCoyoneda k D).obj (op X)) :=
    { app := fun Z => ModuleCat.ofHom (LinearMap.dualMap (((linearCoyoneda k D).map f.op).app Z.unop).hom)
      naturality := fun {Z₁ Z₂} g => by
        ext ψ; apply LinearMap.ext; intro u
        let ψ' : Module.Dual k (Y ⟶ Z₁.unop) := ψ
        let u' : X ⟶ Z₂.unop := u
        change ψ' ((f ≫ u') ≫ g.unop) = ψ' (f ≫ (u' ≫ g.unop))
        rw [Category.assoc] }
  have hComp : ι ≫ φ = 0 := by
    ext Z ψ; apply LinearMap.ext; intro u
    let ψ' : Module.Dual k (G.obj Z.unop) := ψ
    let u' : X ⟶ Z.unop := u
    change ψ' ((p.app Z.unop).hom (f ≫ u')) = 0
    have h0 := congrArg (fun τ : (linearCoyoneda k D).obj (op X) ⟶ G => (τ.app Z.unop).hom u') hp0
    change (p.app Z.unop).hom (f ≫ u') = 0 at h0
    rw [h0, map_zero]
  refine isFinitelyPresentedContra_of_pointwiseKernel hWK ι φ hComp (fun Z => ?_) (hCorep Y) (hCorep X)
  exact dualMap_exact_of_surj_exact (((linearCoyoneda k D).map f.op).app Z).hom (p.app Z).hom
    (hp' Z).1 (hp' Z).2

/-- `IsFinitelyPresentedContra k` is closed under binary biproducts of functors. -/
private theorem isFinitelyPresentedContra_biprod {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    {F₁ F₂ : Dᵒᵖ ⥤ ModuleCat.{u} k}
    (h₁ : IsFinitelyPresentedContra k F₁) (h₂ : IsFinitelyPresentedContra k F₂) :
    IsFinitelyPresentedContra k (F₁ ⊞ F₂) := by
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := h₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := h₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise_contra hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise_contra hp₂0).mp hp₂
  let p : (linearYoneda k D).obj (Y₁ ⊞ Y₂) ⟶ F₁ ⊞ F₂ :=
    biprod.lift ((linearYoneda k D).map biprod.fst ≫ p₁) ((linearYoneda k D).map biprod.snd ≫ p₂)
  have h0 : (linearYoneda k D).map (biprod.map f₁ f₂) ≫ p = 0 := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, ← Category.assoc, ← (linearYoneda k D).map_comp,
        biprod.map_fst, (linearYoneda k D).map_comp, Category.assoc, hp₁0, Limits.comp_zero,
        Limits.zero_comp]
    · rw [Category.assoc, biprod.lift_snd, ← Category.assoc, ← (linearYoneda k D).map_comp,
        biprod.map_snd, (linearYoneda k D).map_comp, Category.assoc, hp₂0, Limits.comp_zero,
        Limits.zero_comp]
  refine ⟨X₁ ⊞ X₂, Y₁ ⊞ Y₂, biprod.map f₁ f₂, p, h0,
    (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun Z => ?_⟩
  have h_app : ∀ (u : Z ⟶ Y₁ ⊞ Y₂),
      (p.app (op Z)).hom u =
        ((biprod.inl (X := F₁) (Y := F₂)).app (op Z)).hom ((p₁.app (op Z)).hom (u ≫ biprod.fst)) +
        ((biprod.inr (X := F₁) (Y := F₂)).app (op Z)).hom ((p₂.app (op Z)).hom (u ≫ biprod.snd)) := fun u => by
    have hlt := congrArg (fun τ : (linearYoneda k D).obj (Y₁ ⊞ Y₂) ⟶ F₁ ⊞ F₂ => (τ.app (op Z)).hom u)
      (biprod.lift_eq (f := (linearYoneda k D).map biprod.fst ≫ p₁)
        (g := (linearYoneda k D).map biprod.snd ≫ p₂))
    exact hlt
  refine ⟨fun z => ?_, fun u hu => ?_⟩
  · obtain ⟨u₁, hu₁⟩ := (hp₁' Z).1 (((biprod.fst (X := F₁) (Y := F₂)).app (op Z)).hom z)
    obtain ⟨u₂, hu₂⟩ := (hp₂' Z).1 (((biprod.snd (X := F₁) (Y := F₂)).app (op Z)).hom z)
    refine ⟨biprod.lift u₁ u₂, ?_⟩
    rw [h_app, biprod.lift_fst, biprod.lift_snd, hu₁, hu₂]
    have htot := congrArg (fun τ : F₁ ⊞ F₂ ⟶ F₁ ⊞ F₂ => (τ.app (op Z)).hom z)
      (biprod.total (X := F₁) (Y := F₂))
    exact htot
  · have hu1 : (p₁.app (op Z)).hom (u ≫ biprod.fst) = 0 := by
      have h1 := congrArg (fun τ : (linearYoneda k D).obj (Y₁ ⊞ Y₂) ⟶ F₁ => (τ.app (op Z)).hom u)
        (biprod.lift_fst ((linearYoneda k D).map biprod.fst ≫ p₁) ((linearYoneda k D).map biprod.snd ≫ p₂))
      change (((biprod.fst (X := F₁) (Y := F₂)).app (op Z)).hom ((p.app (op Z)).hom u)) =
        (p₁.app (op Z)).hom (u ≫ biprod.fst) at h1
      rw [← h1, hu, map_zero]
    have hu2 : (p₂.app (op Z)).hom (u ≫ biprod.snd) = 0 := by
      have h2 := congrArg (fun τ : (linearYoneda k D).obj (Y₁ ⊞ Y₂) ⟶ F₂ => (τ.app (op Z)).hom u)
        (biprod.lift_snd ((linearYoneda k D).map biprod.fst ≫ p₁) ((linearYoneda k D).map biprod.snd ≫ p₂))
      change (((biprod.snd (X := F₁) (Y := F₂)).app (op Z)).hom ((p.app (op Z)).hom u)) =
        (p₂.app (op Z)).hom (u ≫ biprod.snd) at h2
      rw [← h2, hu, map_zero]
    obtain ⟨w₁, hw₁⟩ := (hp₁' Z).2 _ hu1
    obtain ⟨w₂, hw₂⟩ := (hp₂' Z).2 _ hu2
    refine ⟨biprod.lift w₁ w₂, ?_⟩
    change biprod.lift w₁ w₂ ≫ biprod.map f₁ f₂ = u
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]; exact hw₁
    · rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]; exact hw₂

/-- `IsFinitelyPresentedCo k` is closed under binary biproducts of functors. -/
private theorem isFinitelyPresentedCo_biprod {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Linear k D]
    {G₁ G₂ : D ⥤ ModuleCat.{u} k}
    (h₁ : IsFinitelyPresentedCo k G₁) (h₂ : IsFinitelyPresentedCo k G₂) :
    IsFinitelyPresentedCo k (G₁ ⊞ G₂) := by
  obtain ⟨X₁, Y₁, f₁, p₁, hp₁0, hp₁⟩ := h₁
  obtain ⟨X₂, Y₂, f₂, p₂, hp₂0, hp₂⟩ := h₂
  have hp₁' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₁0).mp hp₁
  have hp₂' := (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ hp₂0).mp hp₂
  let p : (linearCoyoneda k D).obj (op (Y₁ ⊞ Y₂)) ⟶ G₁ ⊞ G₂ :=
    biprod.lift ((linearCoyoneda k D).map biprod.inl.op ≫ p₁)
      ((linearCoyoneda k D).map biprod.inr.op ≫ p₂)
  have h0 : (linearCoyoneda k D).map (biprod.map f₁ f₂).op ≫ p = 0 := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, ← Category.assoc, ← (linearCoyoneda k D).map_comp,
        ← op_comp, biprod.inl_map, op_comp, (linearCoyoneda k D).map_comp, Category.assoc, hp₁0,
        Limits.comp_zero, Limits.zero_comp]
    · rw [Category.assoc, biprod.lift_snd, ← Category.assoc, ← (linearCoyoneda k D).map_comp,
        ← op_comp, biprod.inr_map, op_comp, (linearCoyoneda k D).map_comp, Category.assoc, hp₂0,
        Limits.comp_zero, Limits.zero_comp]
  refine ⟨X₁ ⊞ X₂, Y₁ ⊞ Y₂, biprod.map f₁ f₂, p, h0,
    (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun Z => ?_⟩
  have h_app : ∀ (u : Y₁ ⊞ Y₂ ⟶ Z),
      (p.app Z).hom u =
        ((biprod.inl (X := G₁) (Y := G₂)).app Z).hom ((p₁.app Z).hom (biprod.inl ≫ u)) +
        ((biprod.inr (X := G₁) (Y := G₂)).app Z).hom ((p₂.app Z).hom (biprod.inr ≫ u)) := fun u =>
    congrArg (fun τ : (linearCoyoneda k D).obj (op (Y₁ ⊞ Y₂)) ⟶ G₁ ⊞ G₂ => (τ.app Z).hom u)
      (biprod.lift_eq (f := (linearCoyoneda k D).map biprod.inl.op ≫ p₁)
        (g := (linearCoyoneda k D).map biprod.inr.op ≫ p₂))
  refine ⟨fun z => ?_, fun u hu => ?_⟩
  · obtain ⟨u₁, hu₁⟩ := (hp₁' Z).1 (((biprod.fst (X := G₁) (Y := G₂)).app Z).hom z)
    obtain ⟨u₂, hu₂⟩ := (hp₂' Z).1 (((biprod.snd (X := G₁) (Y := G₂)).app Z).hom z)
    refine ⟨biprod.desc u₁ u₂, ?_⟩
    rw [h_app, biprod.inl_desc, biprod.inr_desc, hu₁, hu₂]
    exact congrArg (fun τ : G₁ ⊞ G₂ ⟶ G₁ ⊞ G₂ => (τ.app Z).hom z) (biprod.total (X := G₁) (Y := G₂))
  · have hu1 : (p₁.app Z).hom (biprod.inl ≫ u) = 0 := by
      have h1 := congrArg (fun τ : (linearCoyoneda k D).obj (op (Y₁ ⊞ Y₂)) ⟶ G₁ => (τ.app Z).hom u)
        (biprod.lift_fst ((linearCoyoneda k D).map biprod.inl.op ≫ p₁)
          ((linearCoyoneda k D).map biprod.inr.op ≫ p₂))
      change (((biprod.fst (X := G₁) (Y := G₂)).app Z).hom ((p.app Z).hom u)) =
        (p₁.app Z).hom (biprod.inl ≫ u) at h1
      rw [← h1, hu, map_zero]
    have hu2 : (p₂.app Z).hom (biprod.inr ≫ u) = 0 := by
      have h2 := congrArg (fun τ : (linearCoyoneda k D).obj (op (Y₁ ⊞ Y₂)) ⟶ G₂ => (τ.app Z).hom u)
        (biprod.lift_snd ((linearCoyoneda k D).map biprod.inl.op ≫ p₁)
          ((linearCoyoneda k D).map biprod.inr.op ≫ p₂))
      change (((biprod.snd (X := G₁) (Y := G₂)).app Z).hom ((p.app Z).hom u)) =
        (p₂.app Z).hom (biprod.inr ≫ u) at h2
      rw [← h2, hu, map_zero]
    obtain ⟨w₁, hw₁⟩ := (hp₁' Z).2 _ hu1
    obtain ⟨w₂, hw₂⟩ := (hp₂' Z).2 _ hu2
    refine ⟨biprod.desc w₁ w₂, ?_⟩
    change biprod.map f₁ f₂ ≫ biprod.desc w₁ w₂ = u
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc]; exact hw₁
    · rw [biprod.inr_map_assoc, biprod.inr_desc]; exact hw₂

/-- Zero functor is finitely presented (both variances). -/
private theorem isFinitelyPresentedContra_zero {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [Linear k D] :
    IsFinitelyPresentedContra k (0 : Dᵒᵖ ⥤ ModuleCat.{u} k) := by
  have h0 : (linearYoneda k D).map (0 : (0 : D) ⟶ 0) ≫ (0 : (linearYoneda k D).obj 0 ⟶ 0) = 0 :=
    Limits.comp_zero
  refine ⟨0, 0, 0, 0, h0, (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun Z => ?_⟩
  have hZ : IsZero ((0 : Dᵒᵖ ⥤ ModuleCat.{u} k).obj (op Z)) :=
    ((evaluation Dᵒᵖ (ModuleCat.{u} k)).obj (op Z)).map_isZero (isZero_zero _)
  refine ⟨fun z => ⟨0, ?_⟩, fun u _ => ⟨0, (isZero_zero D).eq_of_tgt _ _⟩⟩
  have hid := congrArg (fun φ : (0 : Dᵒᵖ ⥤ ModuleCat.{u} k).obj (op Z) ⟶ _ => φ.hom z)
    (hZ.eq_of_src (𝟙 _) 0)
  exact hid.symm

private theorem isFinitelyPresentedCo_zero {D : Type v} [Category.{u} D]
    [Preadditive D] [HasZeroObject D] [Linear k D] :
    IsFinitelyPresentedCo k (0 : D ⥤ ModuleCat.{u} k) := by
  have h0 : (linearCoyoneda k D).map (0 : (0 : D) ⟶ 0).op ≫ (0 : (linearCoyoneda k D).obj (op 0) ⟶ 0) = 0 :=
    Limits.comp_zero
  refine ⟨0, 0, 0, 0, h0, (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun Z => ?_⟩
  have hZ : IsZero ((0 : D ⥤ ModuleCat.{u} k).obj Z) :=
    ((evaluation D (ModuleCat.{u} k)).obj Z).map_isZero (isZero_zero _)
  refine ⟨fun z => ⟨0, ?_⟩, fun u _ => ⟨0, (isZero_zero D).eq_of_src _ _⟩⟩
  have hid := congrArg (fun φ : (0 : D ⥤ ModuleCat.{u} k).obj Z ⟶ _ => φ.hom z)
    (hZ.eq_of_src (𝟙 _) 0)
  exact hid.symm

/-- For any `M : RightMod Λ` and `𝒞` additive, if `Hom_Λ(Λ, -)|_𝒞` is finitely presented covariant,
then `pointwiseDualContra k (Hom_Λ(-, M)|_𝒞)` is finitely presented covariant! -/
private theorem isFinitelyPresentedCo_dualContra_hom {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)}
    [𝒞.IsClosedUnderIsomorphisms] [𝒞.ContainsZero] [𝒞.IsClosedUnderBinaryProducts]
    (hΛ : letI := linearFullSubcategoryRightMod (k := k) 𝒞
      IsFinitelyPresentedCo k (restrictedHomCo (k := k) 𝒞 (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ)))
    (M : RightMod Λ) :
    letI := linearFullSubcategoryRightMod (k := k) 𝒞
    IsFinitelyPresentedCo k (pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 M)) := by
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  -- Step 1: `pointwiseDualContra k (Hom(-, finPower DΛ n)|_𝒞)` is `IsFinitelyPresentedCo k`.
  have hPow : ∀ n : ℕ, IsFinitelyPresentedCo k
      (pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (finPower (DΛ k Λ) n))) := by
    intro n
    induction n with
    | zero =>
      have e0 : pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (0 : RightMod Λ)) ≅ 0 :=
        ((IsZero.iff_id_eq_zero _).mpr (by
          ext U φ
          let φ' : Module.Dual k (U.obj ⟶ (0 : RightMod Λ)) := φ
          apply LinearMap.ext; intro f
          change φ' f = 0
          rw [(isZero_zero _).eq_of_tgt f 0, map_zero])).iso (isZero_zero _)
      exact isFinitelyPresentedCo_of_iso e0.symm isFinitelyPresentedCo_zero
    | succ n ih =>
      let A := finPower (DΛ k Λ) n
      let B := DΛ k Λ
      let dualMapNT {X Y : RightMod Λ} (g : X ⟶ Y) :
          pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 Y) ⟶
            pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 X) :=
        { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
            (((linearYoneda k (RightMod Λ)).map g).app (op U.obj)).hom)
          naturality := fun {U₁ U₂} s => by
            ext φ
            let φ' : Module.Dual k (U₁.obj ⟶ Y) := φ
            apply LinearMap.ext; intro f
            let f' : U₂.obj ⟶ X := f
            change φ' ((s.hom ≫ f') ≫ g) = φ' (s.hom ≫ (f' ≫ g))
            rw [Category.assoc] }
      let eBip : pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (A ⊞ B)) ≅
          pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 A) ⊞
            pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 B) :=
        { hom := biprod.lift (dualMapNT (biprod.inl (X := A) (Y := B)))
            (dualMapNT (biprod.inr (X := A) (Y := B)))
          inv := biprod.desc (dualMapNT (biprod.fst (X := A) (Y := B)))
            (dualMapNT (biprod.snd (X := A) (Y := B)))
          hom_inv_id := by
            rw [biprod.lift_desc]
            ext U φ
            let φ' : Module.Dual k (U.obj ⟶ A ⊞ B) := φ
            apply LinearMap.ext; intro f
            let f' : U.obj ⟶ A ⊞ B := f
            change φ' ((f' ≫ biprod.fst) ≫ biprod.inl) + φ' ((f' ≫ biprod.snd) ≫ biprod.inr) = φ' f'
            rw [← map_add, Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total,
              Category.comp_id]
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                ext U φ; let φ' : Module.Dual k (U.obj ⟶ A) := φ
                apply LinearMap.ext; intro f; let f' : U.obj ⟶ A := f
                change φ' ((f' ≫ biprod.inl) ≫ biprod.fst) = φ' f'
                rw [Category.assoc, biprod.inl_fst, Category.comp_id]
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                ext U φ; let φ' : Module.Dual k (U.obj ⟶ A) := φ
                apply LinearMap.ext; intro f; let f' : U.obj ⟶ B := f
                change φ' ((f' ≫ biprod.inr) ≫ biprod.fst) = 0
                rw [Category.assoc, biprod.inr_fst, Limits.comp_zero, map_zero]
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                ext U φ; let φ' : Module.Dual k (U.obj ⟶ B) := φ
                apply LinearMap.ext; intro f; let f' : U.obj ⟶ A := f
                change φ' ((f' ≫ biprod.inl) ≫ biprod.snd) = 0
                rw [Category.assoc, biprod.inl_snd, Limits.comp_zero, map_zero]
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                ext U φ; let φ' : Module.Dual k (U.obj ⟶ B) := φ
                apply LinearMap.ext; intro f; let f' : U.obj ⟶ B := f
                change φ' ((f' ≫ biprod.inr) ≫ biprod.snd) = φ' f'
                rw [Category.assoc, biprod.inr_snd, Category.comp_id] }
      have hB : IsFinitelyPresentedCo k (pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 B)) :=
        isFinitelyPresentedCo_of_iso (pointwiseDualContra_DΛ_iso (k := k) 𝒞).symm hΛ
      exact isFinitelyPresentedCo_of_iso eBip.symm (isFinitelyPresentedCo_biprod ih hB)
  -- Step 2: Copresent `M`: `0 → M --ι--> DΛ^a --δ--> DΛ^b`!
  obtain ⟨a, ι, hι⟩ := exists_mono_finPower_DΛ (k := k) (Λ := Λ) M
  obtain ⟨b, ι₂, hι₂⟩ := exists_mono_finPower_DΛ (k := k) (Λ := Λ) (cokernel ι)
  let δ : finPower (DΛ k Λ) a ⟶ finPower (DΛ k Λ) b := cokernel.π ι ≫ ι₂
  have hιδ : ι ≫ δ = 0 := by rw [← Category.assoc, cokernel.condition, Limits.zero_comp]
  let Φ : pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (finPower (DΛ k Λ) b)) ⟶
      pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (finPower (DΛ k Λ) a)) :=
    { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
        (((linearYoneda k (RightMod Λ)).map δ).app (op U.obj)).hom)
      naturality := fun {U₁ U₂} g => by
        ext φ; let φ' : Module.Dual k (U₁.obj ⟶ finPower (DΛ k Λ) b) := φ
        apply LinearMap.ext; intro f; let f' : U₂.obj ⟶ finPower (DΛ k Λ) a := f
        change φ' ((g.hom ≫ f') ≫ δ) = φ' (g.hom ≫ (f' ≫ δ)); rw [Category.assoc] }
  let Pmap : pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 (finPower (DΛ k Λ) a)) ⟶
      pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 M) :=
    { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
        (((linearYoneda k (RightMod Λ)).map ι).app (op U.obj)).hom)
      naturality := fun {U₁ U₂} g => by
        ext φ; let φ' : Module.Dual k (U₁.obj ⟶ finPower (DΛ k Λ) a) := φ
        apply LinearMap.ext; intro f; let f' : U₂.obj ⟶ M := f
        change φ' ((g.hom ≫ f') ≫ ι) = φ' (g.hom ≫ (f' ≫ ι)); rw [Category.assoc] }
  have hComp : Φ ≫ Pmap = 0 := by
    ext U φ; let φ' : Module.Dual k (U.obj ⟶ finPower (DΛ k Λ) b) := φ
    apply LinearMap.ext; intro f; let f' : U.obj ⟶ M := f
    change φ' ((f' ≫ ι) ≫ δ) = 0
    rw [Category.assoc, hιδ, Limits.comp_zero, map_zero]
  refine isFinitelyPresentedCo_of_pointwiseCokernel Φ Pmap hComp (fun U => ?_) (hPow b) (hPow a)
  refine dualMap_surj_exact_of_inj_exact
    (((linearYoneda k (RightMod Λ)).map ι).app (op U.obj)).hom
    (((linearYoneda k (RightMod Λ)).map δ).app (op U.obj)).hom
    (fun f₁ f₂ h => (cancel_mono ι).mp h)
    (fun f hf => ?_)
  let f' : U.obj ⟶ finPower (DΛ k Λ) a := f
  have hπ0 : f' ≫ cokernel.π ι = 0 := (cancel_mono ι₂).mp (by
    rw [Category.assoc, Limits.zero_comp]; exact hf)
  have hCS : (ShortComplex.cokernelSequence ι).ShortExact := TauCeti.cokernelSequence_shortExact ι
  exact ⟨hCS.exact.lift f' hπ0, hCS.exact.lift_f f' hπ0⟩

/-- Dual of `isFinitelyPresentedCo_dualContra_hom`: if `Hom_Λ(-, DΛ)|_𝒞` is finitely presented
contravariant, then `pointwiseDualCo k (Hom_Λ(M, -)|_𝒞)` is finitely presented contravariant! -/
private theorem isFinitelyPresentedContra_dualCo_hom {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞)
    (hDΛ : letI := linearFullSubcategoryRightMod (k := k) 𝒞
      IsFinitelyPresentedContra k (restrictedHomContra (k := k) 𝒞 (DΛ k Λ)))
    (M : RightMod Λ) :
    letI := linearFullSubcategoryRightMod (k := k) 𝒞
    IsFinitelyPresentedContra k (pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 M)) := by
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  have : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒞.ContainsZero := h𝒞.2.1
  have : 𝒞.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1).isClosedUnderBinaryProducts
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hPow : ∀ n : ℕ, IsFinitelyPresentedContra k
      (pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (finPower ΛMod n))) := by
    intro n
    induction n with
    | zero =>
      have e0 : pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (0 : RightMod Λ)) ≅ 0 :=
        ((IsZero.iff_id_eq_zero _).mpr (by
          ext U φ
          let φ' : Module.Dual k ((0 : RightMod Λ) ⟶ U.unop.obj) := φ
          apply LinearMap.ext; intro f
          change φ' f = 0
          rw [(isZero_zero _).eq_of_src f 0, map_zero])).iso (isZero_zero _)
      exact isFinitelyPresentedContra_of_iso e0.symm isFinitelyPresentedContra_zero
    | succ n ih =>
      let A := finPower ΛMod n
      let B := ΛMod
      let dualMapNT {X Y : RightMod Λ} (g : X ⟶ Y) :
          pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 X) ⟶
            pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 Y) :=
        { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
            (((linearCoyoneda k (RightMod Λ)).map g.op).app U.unop.obj).hom)
          naturality := fun {U₁ U₂} s => by
            ext φ; let φ' : Module.Dual k (X ⟶ U₁.unop.obj) := φ
            apply LinearMap.ext; intro f; let f' : Y ⟶ U₂.unop.obj := f
            change φ' (g ≫ (f' ≫ s.unop.hom)) = φ' ((g ≫ f') ≫ s.unop.hom)
            rw [Category.assoc] }
      let eBip : pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (A ⊞ B)) ≅
          pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 A) ⊞
            pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 B) :=
        { hom := biprod.lift (dualMapNT (biprod.fst (X := A) (Y := B)))
            (dualMapNT (biprod.snd (X := A) (Y := B)))
          inv := biprod.desc (dualMapNT (biprod.inl (X := A) (Y := B)))
            (dualMapNT (biprod.inr (X := A) (Y := B)))
          hom_inv_id := by
            rw [biprod.lift_desc]
            ext U φ; let φ' : Module.Dual k (A ⊞ B ⟶ U.unop.obj) := φ
            apply LinearMap.ext; intro f; let f' : A ⊞ B ⟶ U.unop.obj := f
            change φ' (biprod.fst ≫ (biprod.inl ≫ f')) + φ' (biprod.snd ≫ (biprod.inr ≫ f')) = φ' f'
            rw [← map_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
              biprod.total, Category.id_comp]
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
                ext U φ; let φ' : Module.Dual k (A ⟶ U.unop.obj) := φ
                apply LinearMap.ext; intro f; let f' : A ⟶ U.unop.obj := f
                change φ' (biprod.inl ≫ (biprod.fst ≫ f')) = φ' f'
                rw [← Category.assoc, biprod.inl_fst, Category.id_comp]
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                ext U φ; let φ' : Module.Dual k (A ⟶ U.unop.obj) := φ
                apply LinearMap.ext; intro f; let f' : B ⟶ U.unop.obj := f
                change φ' (biprod.inl ≫ (biprod.snd ≫ f')) = 0
                rw [← Category.assoc, biprod.inl_snd, Limits.zero_comp, map_zero]
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                ext U φ; let φ' : Module.Dual k (B ⟶ U.unop.obj) := φ
                apply LinearMap.ext; intro f; let f' : A ⟶ U.unop.obj := f
                change φ' (biprod.inr ≫ (biprod.fst ≫ f')) = 0
                rw [← Category.assoc, biprod.inr_fst, Limits.zero_comp, map_zero]
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                ext U φ; let φ' : Module.Dual k (B ⟶ U.unop.obj) := φ
                apply LinearMap.ext; intro f; let f' : B ⟶ U.unop.obj := f
                change φ' (biprod.inr ≫ (biprod.snd ≫ f')) = φ' f'
                rw [← Category.assoc, biprod.inr_snd, Category.id_comp] }
      have hB : IsFinitelyPresentedContra k (pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 B)) :=
        isFinitelyPresentedContra_of_iso (pointwiseDualCo_Λ_iso (k := k) 𝒞).symm hDΛ
      exact isFinitelyPresentedContra_of_iso eBip.symm (isFinitelyPresentedContra_biprod ih hB)
  -- Present `M`: `Λ^b --δ--> Λ^a --p--> M → 0`!
  obtain ⟨a, p, hp⟩ := exists_epi_finPower_Λ M
  obtain ⟨b, p₂, hp₂⟩ := exists_epi_finPower_Λ (kernel p)
  let δ : finPower ΛMod b ⟶ finPower ΛMod a := p₂ ≫ kernel.ι p
  have hδp : δ ≫ p = 0 := by rw [Category.assoc, kernel.condition, Limits.comp_zero]
  let Φ : pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (finPower ΛMod b)) ⟶
      pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (finPower ΛMod a)) :=
    { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
        (((linearCoyoneda k (RightMod Λ)).map δ.op).app U.unop.obj).hom)
      naturality := fun {U₁ U₂} g => by
        ext φ; let φ' : Module.Dual k (finPower ΛMod b ⟶ U₁.unop.obj) := φ
        apply LinearMap.ext; intro f; let f' : finPower ΛMod a ⟶ U₂.unop.obj := f
        change φ' (δ ≫ (f' ≫ g.unop.hom)) = φ' ((δ ≫ f') ≫ g.unop.hom); simp only [δ, Category.assoc] }
  let Pmap : pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 (finPower ΛMod a)) ⟶
      pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 M) :=
    { app := fun U => ModuleCat.ofHom (LinearMap.dualMap
        (((linearCoyoneda k (RightMod Λ)).map p.op).app U.unop.obj).hom)
      naturality := fun {U₁ U₂} g => by
        ext φ; let φ' : Module.Dual k (finPower ΛMod a ⟶ U₁.unop.obj) := φ
        apply LinearMap.ext; intro f; let f' : M ⟶ U₂.unop.obj := f
        change φ' (p ≫ (f' ≫ g.unop.hom)) = φ' ((p ≫ f') ≫ g.unop.hom); rw [Category.assoc] }
  have hComp : Φ ≫ Pmap = 0 := by
    ext U φ; let φ' : Module.Dual k (finPower ΛMod b ⟶ U.unop.obj) := φ
    apply LinearMap.ext; intro f; let f' : M ⟶ U.unop.obj := f
    change φ' (δ ≫ (p ≫ f')) = 0
    rw [← Category.assoc, hδp, Limits.zero_comp, map_zero]
  refine isFinitelyPresentedContra_of_pointwiseCokernel Φ Pmap hComp (fun U => ?_) (hPow b) (hPow a)
  refine dualMap_surj_exact_of_inj_exact
    (((linearCoyoneda k (RightMod Λ)).map p.op).app U.obj).hom
    (((linearCoyoneda k (RightMod Λ)).map δ.op).app U.obj).hom
    (fun f₁ f₂ h => (cancel_epi p).mp h)
    (fun f hf => ?_)
  let f' : finPower ΛMod a ⟶ U.obj := f
  have hι0 : kernel.ι p ≫ f' = 0 := (cancel_epi p₂).mp (by rw [← Category.assoc]; exact hf)
  have hKS : (ShortComplex.kernelSequence p).ShortExact := TauCeti.kernelSequence_shortExact p
  exact ⟨hKS.exact.desc f' hι0, hKS.exact.g_desc f' hι0⟩

/-- **Theorem 2.4 (`c2 → c1`)**: every functorially finite extension- and summand-closed
subcategory `𝒞 ⊆ RightMod Λ` is a dualizing `k`-variety. -/
theorem isDualizingVariety_of_functoriallyFinite {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒞 : ObjectProperty (RightMod Λ)} (h𝒞 : IsExtensionSummandClosed 𝒞)
    (hFF : Statement.IsFunctoriallyFinite 𝒞) :
    letI := linearFullSubcategoryRightMod (k := k) 𝒞
    IsDualizingVariety k 𝒞.FullSubcategory := by
  let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
  have : 𝒞.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒞.ContainsZero := h𝒞.2.1
  have : 𝒞.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒞).mpr h𝒞.2.2.1).isClosedUnderBinaryProducts
  -- Weak kernels from contravariant finiteness
  have hWK : HasWeakKernels 𝒞.FullSubcategory := hasWeakKernels_iff.mpr fun {X Y} f => by
    obtain ⟨U, a, hU, ha⟩ := hFF.1 (kernel f.hom)
    let U' : 𝒞.FullSubcategory := ⟨U, hU⟩
    refine ⟨U', ObjectProperty.homMk (a ≫ kernel.ι f.hom), ?_, fun {W} g hg => ?_⟩
    · apply ObjectProperty.hom_ext; simp [Category.assoc]
    · have hg0 : g.hom ≫ f.hom = 0 := congrArg (fun τ => τ.hom) hg
      obtain ⟨h, hh⟩ := ha W.obj W.property (kernel.lift f.hom g.hom hg0)
      refine ⟨ObjectProperty.homMk h, ?_⟩
      apply ObjectProperty.hom_ext
      change h ≫ (a ≫ kernel.ι f.hom) = g.hom
      rw [← Category.assoc, hh, kernel.lift_ι]
  -- Weak cokernels from covariant finiteness
  have hWC : HasWeakCokernels 𝒞.FullSubcategory := fun {X Y} f => by
    obtain ⟨U, a, hU, ha⟩ := hFF.2 (cokernel f.hom)
    let U' : 𝒞.FullSubcategory := ⟨U, hU⟩
    refine ⟨U', ObjectProperty.homMk (cokernel.π f.hom ≫ a), ?_, fun {W} g hg => ?_⟩
    · apply ObjectProperty.hom_ext; simp [← Category.assoc]
    · have hg0 : f.hom ≫ g.hom = 0 := congrArg (fun τ => τ.hom) hg
      obtain ⟨h, hh⟩ := ha W.obj W.property (cokernel.desc f.hom g.hom hg0)
      refine ⟨ObjectProperty.homMk h, ?_⟩
      apply ObjectProperty.hom_ext
      change (cokernel.π f.hom ≫ a) ≫ h = g.hom
      rw [Category.assoc, hh, cokernel.π_desc]
  -- `Hom_Λ(Λ, -)|_𝒞` is finitely presented covariant (via two left `𝒞`-approximations)
  have hΛ_fp : IsFinitelyPresentedCo k
      (restrictedHomCo (k := k) 𝒞 (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ)) := by
    let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
    obtain ⟨U₀, α, hU₀, hα⟩ := hFF.2 ΛMod
    obtain ⟨U₁, β, hU₁, hβ⟩ := hFF.2 (cokernel α)
    let c : (⟨U₀, hU₀⟩ : 𝒞.FullSubcategory) ⟶ ⟨U₁, hU₁⟩ :=
      ObjectProperty.homMk (cokernel.π α ≫ β)
    let p : (linearCoyoneda k 𝒞.FullSubcategory).obj (op ⟨U₀, hU₀⟩) ⟶
        restrictedHomCo (k := k) 𝒞 ΛMod :=
      { app := fun U => ModuleCat.ofHom
          { toFun := fun f => α ≫ f.hom
            map_add' := fun f₁ f₂ => Preadditive.comp_add _ _ _ _ _ _
            map_smul' := fun r f => Linear.comp_smul _ _ _ α r f.hom }
        naturality := fun {U₁ U₂} g => by ext f; exact (Category.assoc α f.hom g.hom).symm }
    have h0 : (linearCoyoneda k 𝒞.FullSubcategory).map c.op ≫ p = 0 := by
      ext U f
      change α ≫ ((cokernel.π α ≫ β) ≫ f.hom) = 0
      rw [← Category.assoc, ← Category.assoc, cokernel.condition, Limits.zero_comp, Limits.zero_comp]
    refine ⟨⟨U₁, hU₁⟩, ⟨U₀, hU₀⟩, c, p, h0,
      (isColimit_cokernelCofork_iff_pointwise (k := k) _ _ h0).mpr fun U => ?_⟩
    refine ⟨fun g => ?_, fun f hf => ?_⟩
    · obtain ⟨h, hh⟩ := hα U.obj U.property g
      exact ⟨ObjectProperty.homMk h, hh⟩
    · have hf0 : α ≫ f.hom = 0 := hf
      obtain ⟨h, hh⟩ := hβ U.obj U.property (cokernel.desc α f.hom hf0)
      refine ⟨ObjectProperty.homMk h, ?_⟩
      apply ObjectProperty.hom_ext
      change (cokernel.π α ≫ β) ≫ h = f.hom
      rw [Category.assoc, hh, cokernel.π_desc]
  -- `Hom_Λ(-, DΛ)|_𝒞` is finitely presented contravariant (via two right `𝒞`-approximations)
  have hDΛ_fp : IsFinitelyPresentedContra k
      (restrictedHomContra (k := k) 𝒞 (DΛ k Λ)) := by
    obtain ⟨U₀, α, hU₀, hα⟩ := hFF.1 (DΛ k Λ)
    obtain ⟨U₁, β, hU₁, hβ⟩ := hFF.1 (kernel α)
    let c : (⟨U₁, hU₁⟩ : 𝒞.FullSubcategory) ⟶ ⟨U₀, hU₀⟩ :=
      ObjectProperty.homMk (β ≫ kernel.ι α)
    let p : (linearYoneda k 𝒞.FullSubcategory).obj ⟨U₀, hU₀⟩ ⟶
        restrictedHomContra (k := k) 𝒞 (DΛ k Λ) :=
      { app := fun U => ModuleCat.ofHom
          { toFun := fun f => f.hom ≫ α
            map_add' := fun f₁ f₂ => Preadditive.add_comp _ _ _ _ _ _
            map_smul' := fun r f => Linear.smul_comp _ _ _ r f.hom α }
        naturality := fun {U₁ U₂} g => by ext f; exact Category.assoc g.unop.hom f.hom α }
    have h0 : (linearYoneda k 𝒞.FullSubcategory).map c ≫ p = 0 := by
      ext U f
      change (f.hom ≫ (β ≫ kernel.ι α)) ≫ α = 0
      rw [Category.assoc, Category.assoc, kernel.condition, Limits.comp_zero, Limits.comp_zero]
    refine ⟨⟨U₁, hU₁⟩, ⟨U₀, hU₀⟩, c, p, h0,
      (isColimit_cokernelCofork_iff_pointwise_contra h0).mpr fun U => ?_⟩
    refine ⟨fun g => ?_, fun f hf => ?_⟩
    · obtain ⟨h, hh⟩ := hα U.obj U.property g
      exact ⟨ObjectProperty.homMk h, hh⟩
    · have hf0 : f.hom ≫ α = 0 := hf
      obtain ⟨h, hh⟩ := hβ U.obj U.property (kernel.lift α f.hom hf0)
      refine ⟨ObjectProperty.homMk h, ?_⟩
      apply ObjectProperty.hom_ext
      change h ≫ (β ≫ kernel.ι α) = f.hom
      rw [← Category.assoc, hh, kernel.lift_ι]
  -- Assemble `IsDualizingVariety`:
  constructor
  · intro F hF
    refine isFinitelyPresentedCo_pointwiseDualContra_of_rep hWC (fun Y => ?_) F hF
    -- `(linearYoneda k 𝒞.FullSubcategory).obj Y ≅ restrictedHomContra 𝒞 Y.obj`
    let eRep : (linearYoneda k 𝒞.FullSubcategory).obj Y ≅
        restrictedHomContra (k := k) 𝒞 Y.obj :=
      NatIso.ofComponents (fun U =>
        { hom := ModuleCat.ofHom
            { toFun := fun f => f.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun f => ObjectProperty.homMk f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          hom_inv_id := by ext f; rfl
          inv_hom_id := by ext f; rfl })
        (fun _ => by ext f; rfl)
    let eDual : pointwiseDualContra k ((linearYoneda k 𝒞.FullSubcategory).obj Y) ≅
        pointwiseDualContra k (restrictedHomContra (k := k) 𝒞 Y.obj) :=
      NatIso.ofComponents
        (fun U => (LinearEquiv.dualMap (eRep.symm.app (op U)).toLinearEquiv).toModuleIso)
        (fun _ => by ext φ; apply LinearMap.ext; intro f; rfl)
    exact isFinitelyPresentedCo_of_iso eDual.symm
      (isFinitelyPresentedCo_dualContra_hom hΛ_fp Y.obj)
  · intro G hG
    refine isFinitelyPresentedContra_pointwiseDualCo_of_corep hWK (fun Y => ?_) G hG
    let eCorep : (linearCoyoneda k 𝒞.FullSubcategory).obj (op Y) ≅
        restrictedHomCo (k := k) 𝒞 Y.obj :=
      NatIso.ofComponents (fun U =>
        { hom := ModuleCat.ofHom
            { toFun := fun f => f.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun f => ObjectProperty.homMk f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          hom_inv_id := by ext f; rfl
          inv_hom_id := by ext f; rfl })
        (fun _ => by ext f; rfl)
    let eDual : pointwiseDualCo k ((linearCoyoneda k 𝒞.FullSubcategory).obj (op Y)) ≅
        pointwiseDualCo k (restrictedHomCo (k := k) 𝒞 Y.obj) :=
      NatIso.ofComponents
        (fun U => (LinearEquiv.dualMap (eCorep.symm.app U.unop).toLinearEquiv).toModuleIso)
        (fun _ => by ext φ; apply LinearMap.ext; intro f; rfl)
    exact isFinitelyPresentedContra_of_iso eDual.symm
      (isFinitelyPresentedContra_dualCo_hom h𝒞 hDΛ_fp Y.obj)

/-- **Lemma 2.5 (`lem:dualizing-cf`)**: if `𝒰 ⊆ RightMod Λ` is an additive subcategory
containing `Λ_Λ` and `𝒰.FullSubcategory` is a dualizing `k`-variety, then `𝒰` is contravariantly
finite in `RightMod Λ`. -/
theorem isContravariantlyFinite_of_isDualizingVariety {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒰 : ObjectProperty (RightMod Λ)}
    [𝒰.IsClosedUnderIsomorphisms] [𝒰.ContainsZero] [𝒰.IsClosedUnderBinaryProducts]
    (hΛ_mem : 𝒰 (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ))
    (hDual : letI := linearFullSubcategoryRightMod (k := k) 𝒰
      IsDualizingVariety k 𝒰.FullSubcategory) :
    Statement.IsContravariantlyFinite 𝒰 := by
  let : Linear k 𝒰.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒰
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  -- Since `ΛMod ∈ 𝒰`, `restrictedHomCo 𝒰 ΛMod` is corepresentable, hence finitely presented!
  have hΛ_fp : IsFinitelyPresentedCo k (restrictedHomCo (k := k) 𝒰 ΛMod) := by
    let eCorep : (linearCoyoneda k 𝒰.FullSubcategory).obj (op ⟨ΛMod, hΛ_mem⟩) ≅
        restrictedHomCo (k := k) 𝒰 ΛMod :=
      NatIso.ofComponents (fun U =>
        { hom := ModuleCat.ofHom
            { toFun := fun f => f.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun f => ObjectProperty.homMk f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          hom_inv_id := by ext f; rfl
          inv_hom_id := by ext f; rfl })
        (fun _ => by ext f; rfl)
    exact isFinitelyPresentedCo_of_iso eCorep (isFinitelyPresentedCo_corepresentable (⟨ΛMod, hΛ_mem⟩ : 𝒰.FullSubcategory))
  intro M
  -- By `isFinitelyPresentedCo_dualContra_hom`, `D(Hom(-, M)|_𝒰)` is finitely presented covariant!
  have hDualM_fp : IsFinitelyPresentedCo k
      (pointwiseDualContra k (restrictedHomContra (k := k) 𝒰 M)) :=
    isFinitelyPresentedCo_dualContra_hom hΛ_fp M
  -- By `hDual.2`, `D(D(Hom(-, M)|_𝒰))` is finitely presented contravariant!
  have hDDM_fp : IsFinitelyPresentedContra k
      (pointwiseDualCo k (pointwiseDualContra k (restrictedHomContra (k := k) 𝒰 M))) :=
    hDual.2 _ hDualM_fp
  have : ∀ U : 𝒰.FullSubcategoryᵒᵖ,
      Module.Finite k ((restrictedHomContra (k := k) 𝒰 M).obj U) := fun U =>
    module_finite_hom_rightMod (k := k) U.unop.obj M
  have hHM_fp : IsFinitelyPresentedContra k (restrictedHomContra (k := k) 𝒰 M) :=
    isFinitelyPresentedContra_of_iso
      (doubleDualContraIso (restrictedHomContra (k := k) 𝒰 M)).symm hDDM_fp
  obtain ⟨X, U₀, f₀, p, hp0, hp⟩ := hHM_fp
  have hp' := (isColimit_cokernelCofork_iff_pointwise_contra hp0).mp hp
  let f : U₀.obj ⟶ M := (p.app (op U₀)).hom (𝟙 U₀)
  refine ⟨U₀.obj, f, U₀.property, fun U hU g => ?_⟩
  obtain ⟨h, hh⟩ := (hp' ⟨U, hU⟩).1 g
  refine ⟨h.hom, ?_⟩
  have hnat := congrArg (fun τ => τ.hom (𝟙 U₀)) (p.naturality h.op)
  change (p.app (op ⟨U, hU⟩)).hom (h ≫ 𝟙 U₀) = h.hom ≫ (p.app (op U₀)).hom (𝟙 U₀) at hnat
  rw [Category.comp_id] at hnat
  exact hnat.symm.trans hh

end DualizingVarieties

/-! ### 4. Syzygy descent (`c3 → c5`, Lemma 2.6 & Proposition 2.7) -/

section SyzygyDescent

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- Helper: `IsSubcatInjective 𝒳 E` implies `𝒳.extRightOrthogonal 1 E`. -/
private theorem extRightOrthogonal_one_of_isSubcatInjective [IsNoetherianRing Λᵐᵒᵖ]
    [HasExt.{u + 1} (RightMod Λ)]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    {E : RightMod Λ} (hE : IsSubcatInjective 𝒳 E) :
    𝒳.extRightOrthogonal.{u + 1} 1 E := by
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  rw [ObjectProperty.extRightOrthogonal_iff]
  intro U hU e
  obtain ⟨W, p, _, hp⟩ := e.exists_epi_mk₀_comp_eq_zero
  obtain ⟨n, q, hq⟩ := exists_epi_finPower_Λ W
  let P := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n
  have hP : 𝒳 P := hRes.2.1 P (projective_finPower_Λ n)
  have : Epi (q ≫ p) := epi_comp q p
  let hT := TauCeti.kernelSequence_shortExact (q ≫ p)
  have hK : 𝒳 (kernel (q ≫ p)) := hRes.2.2 _ hT hP hU
  have hqp : (Abelian.Ext.mk₀ (q ≫ p)).comp e (zero_add _) = 0 := by
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_first_deg_zero, hp, Abelian.Ext.comp_zero]
  obtain ⟨x, hx⟩ := Abelian.Ext.contravariant_sequence_exact₃ hT E e hqp (n₀ := 0) rfl
  obtain ⟨l, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).surjective x
  obtain ⟨g, hg⟩ := hE.2 _ hT hK hP hU l
  rw [← hx, ← hg, ← Abelian.Ext.mk₀_comp_mk₀]
  exact hT.extClass_comp_assoc (Abelian.Ext.mk₀ g)

/-- Helper: `𝒳.extRightOrthogonal 1 Y` means every map from `X ∈ 𝒳` lifts along any short exact
sequence `0 → Y → W → M → 0`. -/
private theorem lift_of_extRightOrthogonal_one [IsNoetherianRing Λᵐᵒᵖ]
    [HasExt.{u + 1} (RightMod Λ)]
    {𝒳 : ObjectProperty (RightMod Λ)} {Y : RightMod Λ}
    (hY : 𝒳.extRightOrthogonal.{u + 1} 1 Y)
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact) (hS1 : S.X₁ = Y)
    {X : RightMod Λ} (hX : 𝒳 X) (g : X ⟶ S.X₃) :
    ∃ h : X ⟶ S.X₂, h ≫ S.g = g := by
  subst hS1
  have h0 : (Abelian.Ext.mk₀ g).comp hS.extClass (zero_add 1) = 0 :=
    ObjectProperty.extRightOrthogonal_iff.mp hY hX _
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ X hS (Abelian.Ext.mk₀ g) (zero_add 1) h0
  obtain ⟨h, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).surjective x
  refine ⟨h, (Abelian.Ext.mk₀_bijective _ _).injective ?_⟩
  rw [← Abelian.Ext.mk₀_comp_mk₀]
  exact hx

/-- **Lemma 2.6 (Syzygy descent, `lem:syzygy-descent`)**: if `𝒳 ⊆ RightMod Λ` is resolving with
enough relative injectives, `0 → Ω → P → M → 0` is short exact with `P` projective, and `Ω` admits
a right `𝒳`-approximation, then `M` admits a **special** right `𝒳`-approximation
`0 → Y' → W → M → 0` with `W ∈ 𝒳` and `Y' ∈ 𝒳^{⊥_{>0}}`. -/
theorem syzygy_descent (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hInj : ∀ U : RightMod Λ, 𝒳 U → ∃ (E : RightMod Λ) (S : ShortComplex (RightMod Λ)),
      S.ShortExact ∧ S.X₁ = U ∧ S.X₂ = E ∧ IsSubcatInjective 𝒳 E ∧ 𝒳 S.X₃)
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact) [Projective S.X₂]
    (hΩ : ∃ (U₀ : RightMod Λ) (a₀ : U₀ ⟶ S.X₁), Statement.IsRightApproximation 𝒳 a₀) :
    letI : HasExt.{u + 1} (RightMod Λ) := HasExt.standard (RightMod Λ)
    ∃ T : ShortComplex (RightMod Λ),
      T.ShortExact ∧ T.X₃ = S.X₃ ∧ 𝒳 T.X₂ ∧
      𝒳.positiveExtRightOrthogonal.{u + 1} T.X₁ ∧
      Statement.IsRightApproximation 𝒳 T.g := by
  let : HasExt.{u + 1} (RightMod Λ) := HasExt.standard (RightMod Λ)
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  have : 𝒳.IsARResolving := isARResolving_of_isResolving hRes
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  -- Step 1: Minimal right `𝒳`-approximation `a : U ↠ S.X₁` with `Y := kernel a ∈ 𝒳^{⊥>0}`.
  obtain ⟨U₀, a₀, ha₀⟩ := hΩ
  obtain ⟨U, r, _, ha, hmin⟩ := FGModuleCat.exists_isRightApproximation_isRightMinimal
    ((isRightApproximation_iff_tauCeti 𝒳 a₀).mp ha₀) (TauCeti.isFiniteLength_of_finite Λᵐᵒᵖ U₀)
  let a : U ⟶ S.X₁ := r.i ≫ a₀
  obtain ⟨hKa, hY_orth⟩ := ha.shortExact_kernel_and_positiveExtRightOrthogonal hmin
  let Y : RightMod Λ := kernel a
  -- Step 2: Embed `U` into a relative injective `E`: `0 → U --i--> E --p--> U' → 0`.
  obtain ⟨E, SE, hSE, hSE1, hSE2, hE_inj, hU'⟩ := hInj U ha.prop
  subst hSE1; subst hSE2
  have hE_orth : 𝒳.positiveExtRightOrthogonal.{u + 1} SE.X₂ := by
    rw [← 𝒳.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]
    exact extRightOrthogonal_one_of_isSubcatInjective hRes hE_inj
  -- Step 3: Pushout `SE` along `a ≫ S.f : U ⟶ S.X₂`: `0 → S.X₂ → W → U' → 0`, so `𝒳 W`!
  let SW := SE.push (a ≫ S.f)
  have hSW : SW.ShortExact := hSE.push (a ≫ S.f)
  have hP_mem : 𝒳 S.X₂ := hRes.2.1 S.X₂ inferInstance
  have hW_mem : 𝒳 SW.X₂ := 𝒳.prop_X₂_of_shortExact hSW hP_mem hU'
  -- Step 4: Construct `E' := cokernel (kernel.ι a ≫ SE.f)` and `0 → E' → W → S.X₃ → 0`!
  have : Mono (kernel.ι a) := hKa.mono_f
  have : Mono SE.f := hSE.mono_f
  have : Mono (kernel.ι a ≫ SE.f) := mono_comp (kernel.ι a) SE.f
  let SQ := ShortComplex.cokernelSequence (kernel.ι a ≫ SE.f)
  have hSQ : SQ.ShortExact := TauCeti.cokernelSequence_shortExact (kernel.ι a ≫ SE.f)
  let E' : RightMod Λ := cokernel (kernel.ι a ≫ SE.f)
  have hE'_orth : 𝒳.positiveExtRightOrthogonal.{u + 1} E' :=
    ObjectProperty.positiveExtRightOrthogonal_prop_X₃_of_shortExact hSQ hY_orth hE_orth
  -- Induced maps `u : E' ⟶ SW.X₂` and `v : SW.X₂ ⟶ S.X₃` forming `0 → E' → SW.X₂ → S.X₃ → 0`!
  let fE : SE.X₂ ⟶ SW.X₂ := pushout.inl SE.f (a ≫ S.f)
  let fP : S.X₂ ⟶ SW.X₂ := pushout.inr SE.f (a ≫ S.f)
  have hfE_zero : (kernel.ι a ≫ SE.f) ≫ fE = 0 := by
    rw [Category.assoc, pushout.condition, ← Category.assoc, ← Category.assoc,
      kernel.condition, Limits.zero_comp, Limits.zero_comp]
  let u : E' ⟶ SW.X₂ := cokernel.desc (kernel.ι a ≫ SE.f) fE hfE_zero
  let v : SW.X₂ ⟶ S.X₃ := pushout.desc 0 S.g (by
    rw [Limits.comp_zero, Category.assoc, S.zero, Limits.comp_zero])
  have huv : u ≫ v = 0 := by
    apply (cancel_epi (cokernel.π (kernel.ι a ≫ SE.f))).mp
    rw [← Category.assoc, cokernel.π_desc, pushout.inl_desc, Limits.comp_zero]
  let T : ShortComplex (RightMod Λ) := ShortComplex.mk u v huv
  have hT : T.ShortExact := by
    rw [shortExact_iff_fg]
    have : Epi a := hKa.epi_g
    have : Mono S.f := hS.mono_f
    have : Epi S.g := hS.epi_g
    refine ⟨?_, ?_, ?_⟩
    · -- Injectivity of `u`
      intro c₁ c₂ hEq
      obtain ⟨e₁, rfl⟩ := surjective_of_epi_fg (cokernel.π (kernel.ι a ≫ SE.f)) c₁
      obtain ⟨e₂, rfl⟩ := surjective_of_epi_fg (cokernel.π (kernel.ι a ≫ SE.f)) c₂
      have hfE_sub : fE.hom.hom (e₁ - e₂) = 0 := by
        have hc := congrArg (fun φ : SE.X₂ ⟶ SW.X₂ => φ.hom.hom (e₁ - e₂))
          (cokernel.π_desc (kernel.ι a ≫ SE.f) fE hfE_zero)
        change u.hom.hom ((cokernel.π (kernel.ι a ≫ SE.f)).hom.hom (e₁ - e₂)) = fE.hom.hom (e₁ - e₂) at hc
        rw [← hc, map_sub, map_sub, hEq, sub_self]
      -- `SE.g(e₁ - e₂) = SW.g(fE(e₁ - e₂)) = 0`, so `e₁ - e₂ = SE.f(x)` for some `x ∈ U`!
      have hSEg0 : SE.g.hom.hom (e₁ - e₂) = 0 := by
        have hc := congrArg (fun φ : SE.X₂ ⟶ SE.X₃ => φ.hom.hom (e₁ - e₂))
          (pushout.inl_desc (f := SE.f) (g := a ≫ S.f) SE.g 0 (by rw [SE.zero, Limits.comp_zero]))
        change SW.g.hom.hom (fE.hom.hom (e₁ - e₂)) = SE.g.hom.hom (e₁ - e₂) at hc
        rw [← hc, hfE_sub, map_zero]
      obtain ⟨x, hx⟩ := ((shortExact_iff_fg SE).mp hSE).2.2 _ hSEg0
      -- Then `fP((a ≫ S.f)(x)) = fE(SE.f(x)) = fE(e₁ - e₂) = 0`, and `fP` is mono!
      have : Mono fP := hSW.mono_f
      have hax : (a ≫ S.f).hom.hom x = 0 := by
        apply FGModuleCat.injective_of_mono fP
        have hc := congrArg (fun φ : SE.X₁ ⟶ SW.X₂ => φ.hom.hom x) (pushout.condition (f := SE.f) (g := a ≫ S.f))
        change fE.hom.hom (SE.f.hom.hom x) = fP.hom.hom ((a ≫ S.f).hom.hom x) at hc
        rw [← hc, hx, hfE_sub, map_zero]
      have ha0 : a.hom.hom x = 0 := FGModuleCat.injective_of_mono S.f (hax.trans (map_zero _).symm)
      obtain ⟨y, hy⟩ := ((shortExact_iff_fg _).mp hKa).2.2 x ha0
      have h0 : (cokernel.π (kernel.ι a ≫ SE.f)).hom.hom (e₁ - e₂) = 0 := by
        rw [← hx, ← hy]
        exact congrArg (fun φ : Y ⟶ E' => φ.hom.hom y) (cokernel.condition (kernel.ι a ≫ SE.f))
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · -- Surjectivity of `v` (since `fP ≫ v = S.g` and `S.g` is epi!)
      intro m
      obtain ⟨p, hp⟩ := surjective_of_epi_fg S.g m
      refine ⟨fP.hom.hom p, ?_⟩
      have hc := congrArg (fun φ : S.X₂ ⟶ S.X₃ => φ.hom.hom p)
        (pushout.inr_desc (f := SE.f) (g := a ≫ S.f) 0 S.g
          (by rw [Limits.comp_zero, Category.assoc, S.zero, Limits.comp_zero]))
      change v.hom.hom (fP.hom.hom p) = S.g.hom.hom p at hc
      rw [hc, hp]
    · -- Exactness at `SW.X₂`
      intro w hw
      -- Lift `SW.g(w) ∈ SE.X₃` along `SE.g : E ↠ SE.X₃` to `e₀ ∈ E`.
      have : Epi SE.g := hSE.epi_g
      obtain ⟨e₀, he₀⟩ := surjective_of_epi_fg SE.g (SW.g.hom.hom w)
      have hSWg_diff : SW.g.hom.hom (w - fE.hom.hom e₀) = 0 := by
        rw [map_sub]
        have hc := congrArg (fun φ : SE.X₂ ⟶ SE.X₃ => φ.hom.hom e₀)
          (pushout.inl_desc (f := SE.f) (g := a ≫ S.f) SE.g 0 (by rw [SE.zero, Limits.comp_zero]))
        change SW.g.hom.hom (fE.hom.hom e₀) = SE.g.hom.hom e₀ at hc
        rw [hc, he₀, sub_self]
      obtain ⟨p, hp⟩ := ((shortExact_iff_fg SW).mp hSW).2.2 _ hSWg_diff
      change fP.hom.hom p = w - fE.hom.hom e₀ at hp
      have hSgp : S.g.hom.hom p = 0 := by
        have hc1 := congrArg (fun φ : S.X₂ ⟶ S.X₃ => φ.hom.hom p)
          (pushout.inr_desc (f := SE.f) (g := a ≫ S.f) 0 S.g
            (by rw [Limits.comp_zero, Category.assoc, S.zero, Limits.comp_zero]))
        change v.hom.hom (fP.hom.hom p) = S.g.hom.hom p at hc1
        have hc2 := congrArg (fun φ : SE.X₂ ⟶ S.X₃ => φ.hom.hom e₀)
          (pushout.inl_desc (f := SE.f) (g := a ≫ S.f) 0 S.g
            (by rw [Limits.comp_zero, Category.assoc, S.zero, Limits.comp_zero]))
        change v.hom.hom (fE.hom.hom e₀) = 0 at hc2
        rw [← hc1, hp, map_sub, hw, hc2, sub_self]
      obtain ⟨z, hz⟩ := ((shortExact_iff_fg S).mp hS).2.2 p hSgp
      obtain ⟨x, hx⟩ := surjective_of_epi_fg a z
      refine ⟨(cokernel.π (kernel.ι a ≫ SE.f)).hom.hom (e₀ + SE.f.hom.hom x), ?_⟩
      have hc := congrArg (fun φ : SE.X₂ ⟶ SW.X₂ => φ.hom.hom (e₀ + SE.f.hom.hom x))
        (cokernel.π_desc (kernel.ι a ≫ SE.f) fE hfE_zero)
      change u.hom.hom ((cokernel.π (kernel.ι a ≫ SE.f)).hom.hom (e₀ + SE.f.hom.hom x)) =
        fE.hom.hom (e₀ + SE.f.hom.hom x) at hc
      rw [hc, map_add]
      have hpo := congrArg (fun φ : SE.X₁ ⟶ SW.X₂ => φ.hom.hom x) (pushout.condition (f := SE.f) (g := a ≫ S.f))
      change fE.hom.hom (SE.f.hom.hom x) = fP.hom.hom (S.f.hom.hom (a.hom.hom x)) at hpo
      rw [hpo, hx, hz, hp, add_sub_cancel]
  -- Step 5: `0 → E' → SW.X₂ → S.X₃ → 0` is a special right `𝒳`-approximation!
  have hE'_orth1 : 𝒳.extRightOrthogonal.{u + 1} 1 E' := by
    rw [𝒳.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]
    exact hE'_orth
  refine ⟨T, hT, rfl, hW_mem, hE'_orth, hW_mem, fun X hX g => ?_⟩
  exact lift_of_extRightOrthogonal_one hE'_orth1 hT rfl hX g

/-- **Proposition 2.7 (`c3 → c5`)**: if `𝒳 ⊆ RightMod Λ` is resolving, has weak kernels, and has
enough relative injectives, then `𝒳` is contravariantly finite in `RightMod Λ`. -/
theorem isContravariantlyFinite_of_hasWeakKernels_enoughInjectives (k : Type u) [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hWK : HasWeakKernels 𝒳.FullSubcategory)
    (hInj : ∀ U : RightMod Λ, 𝒳 U → ∃ (E : RightMod Λ) (S : ShortComplex (RightMod Λ)),
      S.ShortExact ∧ S.X₁ = U ∧ S.X₂ = E ∧ IsSubcatInjective 𝒳 E ∧ 𝒳 S.X₃) :
    Statement.IsContravariantlyFinite 𝒳 := by
  have hWK' : ∀ {X Y : 𝒳.FullSubcategory} (f : X ⟶ Y), ∃ (W : 𝒳.FullSubcategory) (w : W ⟶ X),
      w ≫ f = 0 ∧ ∀ {Z : 𝒳.FullSubcategory} (g : Z ⟶ X), g ≫ f = 0 → ∃ h : Z ⟶ W, h ≫ w = g :=
    hasWeakKernels_iff.mp hWK
  intro M
  -- Projective presentation `0 → ΩM → P₀ → M → 0` and `0 → Ω²M → P₁ → ΩM → 0`.
  obtain ⟨n₀, p₀, hp₀⟩ := exists_epi_finPower_Λ M
  let P₀ := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n₀
  have : Projective P₀ := projective_finPower_Λ n₀
  let S₀ := ShortComplex.kernelSequence p₀
  have hS₀ : S₀.ShortExact := TauCeti.kernelSequence_shortExact p₀
  obtain ⟨n₁, p₁, hp₁⟩ := exists_epi_finPower_Λ (kernel p₀)
  let P₁ := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n₁
  have : Projective P₁ := projective_finPower_Λ n₁
  let S₁ := ShortComplex.kernelSequence p₁
  have hS₁ : S₁.ShortExact := TauCeti.kernelSequence_shortExact p₁
  -- Weak kernel in `𝒳` of `d := p₁ ≫ kernel.ι p₀ : P₁ ⟶ P₀` gives a right `𝒳`-approx of `Ω²M = kernel p₁`!
  let d : P₁ ⟶ P₀ := p₁ ≫ kernel.ι p₀
  have hP₁ : 𝒳 P₁ := hRes.2.1 P₁ inferInstance
  have hP₀ : 𝒳 P₀ := hRes.2.1 P₀ inferInstance
  obtain ⟨U, w, hw0, hw⟩ := hWK' (X := ⟨P₁, hP₁⟩) (Y := ⟨P₀, hP₀⟩) (ObjectProperty.homMk d)
  have hwd0 : w.hom ≫ p₁ = 0 := (cancel_mono (kernel.ι p₀)).mp (by
    rw [Category.assoc, Limits.zero_comp]
    exact congrArg (fun τ => τ.hom) hw0)
  let a : U.obj ⟶ kernel p₁ := kernel.lift p₁ w.hom hwd0
  have ha : Statement.IsRightApproximation 𝒳 a := by
    refine ⟨U.property, fun X hX g => ?_⟩
    have hgd0 : (g ≫ kernel.ι p₁) ≫ d = 0 := by
      dsimp only [d]; rw [Category.assoc, ← Category.assoc (kernel.ι p₁), kernel.condition,
        Limits.zero_comp, Limits.comp_zero]
    obtain ⟨h, hh⟩ := hw (Z := ⟨X, hX⟩) (ObjectProperty.homMk (g ≫ kernel.ι p₁))
      (by apply ObjectProperty.hom_ext; exact hgd0)
    refine ⟨h.hom, (cancel_mono (kernel.ι p₁)).mp ?_⟩
    rw [Category.assoc, kernel.lift_ι]
    exact congrArg (fun τ => τ.hom) hh
  -- Descend twice via Lemma 2.6: `Ω²M → ΩM → M`!
  have : Projective S₁.X₂ := projective_finPower_Λ n₁
  have : Projective S₀.X₂ := projective_finPower_Λ n₀
  obtain ⟨T₁, _, hT₁3, _, _, hT₁approx⟩ := syzygy_descent k hRes hInj hS₁ ⟨U.obj, a, ha⟩
  let eT₁ : T₁.X₃ ≅ S₀.X₁ := eqToIso hT₁3
  obtain ⟨T₀, _, hT₀3, _, _, hT₀approx⟩ := syzygy_descent k hRes hInj hS₀
    ⟨T₁.X₂, T₁.g ≫ eT₁.hom, by
      refine ⟨hT₁approx.1, fun X hX g => ?_⟩
      obtain ⟨h, hh⟩ := hT₁approx.2 X hX (g ≫ eT₁.inv)
      exact ⟨h, by rw [← Category.assoc, hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩
  let eT₀ : T₀.X₃ ≅ M := eqToIso hT₀3
  refine ⟨T₀.X₂, T₀.g ≫ eT₀.hom, hT₀approx.1, fun X hX g => ?_⟩
  obtain ⟨h, hh⟩ := hT₀approx.2 X hX (g ≫ eT₀.inv)
  exact ⟨h, by rw [← Category.assoc, hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

end SyzygyDescent

/-! ### 5. Simple approximations, Loewy filtration, and Theorem 2.4 (`c5 → c6 → c4 → c5' → c2`) -/

section SimpleApproxAndTheorem24

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- **Horseshoe Lemma for special right `𝒳`-approximations**: given a short exact sequence
`0 → A → B → C → 0` and special right `𝒳`-approximations `0 → Y_A → U_A → A → 0` and
`0 → Y_C → U_C → C → 0` (with `Y_A, Y_C ∈ 𝒳^{⊥>0}`), there exists a short exact sequence
`0 → U_A → U_B → U_C → 0` and a special right `𝒳`-approximation `0 → Y_B → U_B → B → 0`
with `Y_B ∈ 𝒳^{⊥>0}`. -/
private theorem special_approx_horseshoe [IsNoetherianRing Λᵐᵒᵖ] [HasExt.{u + 1} (RightMod Λ)]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact)
    {SA SC : ShortComplex (RightMod Λ)} (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (hSA3 : SA.X₃ = S.X₁) (hSC3 : SC.X₃ = S.X₃)
    (_hUA : 𝒳 SA.X₂) (hUC : 𝒳 SC.X₂)
    (hYA : 𝒳.positiveExtRightOrthogonal.{u + 1} SA.X₁)
    (hYC : 𝒳.positiveExtRightOrthogonal.{u + 1} SC.X₁) :
    ∃ (SU SB : ShortComplex (RightMod Λ)),
      SU.ShortExact ∧ SU.X₁ = SA.X₂ ∧ SU.X₃ = SC.X₂ ∧
      SB.ShortExact ∧ SB.X₂ = SU.X₂ ∧ SB.X₃ = S.X₂ ∧
      𝒳.positiveExtRightOrthogonal.{u + 1} SB.X₁ := by
  have : 𝒳.IsARResolving := isARResolving_of_isResolving hRes
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  -- Replace `S` by an isomorphic short complex `S0` with `S0.X₁ = SA.X₃` and `S0.X₃ = SC.X₃`!
  let S0 : ShortComplex (RightMod Λ) :=
    ShortComplex.mk (eqToHom hSA3 ≫ S.f) (S.g ≫ eqToHom hSC3.symm)
      (by rw [Category.assoc, ← Category.assoc S.f, S.zero, Limits.zero_comp, Limits.comp_zero])
  have hS0 : S0.ShortExact := ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eqToIso hSA3.symm)
    (Iso.refl _) (eqToIso hSC3.symm) (by simp [S0]) (by simp [S0])) hS
  -- Step 1: Pull back `S0` along `SC.g : U_C ↠ SC.X₃` to get `0 → SA.X₃ → W --w--> U_C → 0` with `v : W → S.X₂`.
  let SW := S0.pull SC.g
  have hSW : SW.ShortExact := hS0.pull SC.g
  let v : SW.X₂ ⟶ S.X₂ := pullback.snd SC.g S0.g
  have hv_epi : Epi v := by
    have : Epi SC.g := hSC.epi_g
    refine ConcreteCategory.epi_of_surjective v fun m => ?_
    obtain ⟨u, hu⟩ := surjective_of_epi_fg SC.g (S0.g.hom.hom m)
    let m1 : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ SC.X₂ :=
      FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ SC.X₂.obj u)
    let m2 : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ S.X₂ :=
      FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ S.X₂.obj m)
    have hcomm : m1 ≫ SC.g = m2 ≫ S0.g := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
      change SC.g.hom.hom (r • u) = S0.g.hom.hom (r • m)
      rw [map_smul, map_smul, hu]
    let wmap : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ SW.X₂ := pullback.lift m1 m2 hcomm
    refine ⟨wmap.hom.hom 1, ?_⟩
    have hc := congrArg (fun φ : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ S.X₂ => φ.hom.hom 1)
      (pullback.lift_snd m1 m2 hcomm)
    change v.hom.hom (wmap.hom.hom 1) = (1 : Λᵐᵒᵖ) • m at hc
    rwa [one_smul] at hc
  -- Step 2: Projective presentation `0 → ΩU_C → P → U_C → 0` with `ΩU_C ∈ 𝒳` (since `𝒳` is resolving!).
  obtain ⟨n, p, hp⟩ := exists_epi_finPower_Λ SC.X₂
  let P := finPower (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) n
  have : Projective P := projective_finPower_Λ n
  let SP := ShortComplex.kernelSequence p
  have hSP : SP.ShortExact := TauCeti.kernelSequence_shortExact p
  have hΩUC : 𝒳 SP.X₁ := hRes.2.2 _ hSP (hRes.2.1 P inferInstance) hUC
  -- Step 3: Lift `p : P ⟶ U_C` along `SW.g : W ↠ U_C` to `t : P ⟶ W`, inducing `α : ΩU_C ⟶ SA.X₃`.
  let swg : SW.X₂ ⟶ SC.X₂ := SW.g
  have : Epi swg := hSW.epi_g
  have : Mono SW.f := hSW.mono_f
  have : Projective SP.X₂ := projective_finPower_Λ n
  let t : SP.X₂ ⟶ SW.X₂ := Projective.factorThru p swg
  have ht : t ≫ SW.g = SP.g := Projective.factorThru_comp p swg
  have hker0 : (SP.f ≫ t) ≫ SW.g = 0 := by rw [Category.assoc, ht]; exact SP.zero
  let α : SP.X₁ ⟶ SA.X₃ := hSW.exact.lift (SP.f ≫ t) hker0
  have hα : α ≫ SW.f = SP.f ≫ t := hSW.exact.lift_f _ hker0
  -- Step 4: Lift `α : ΩU_C ⟶ SA.X₃` along `SA.g : U_A ↠ SA.X₃` using `Y_A ∈ 𝒳^{⊥₁}`!
  have hYA1 : 𝒳.extRightOrthogonal.{u + 1} 1 SA.X₁ := by
    rw [𝒳.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]; exact hYA
  obtain ⟨β, hβ⟩ := lift_of_extRightOrthogonal_one hYA1 hSA rfl hΩUC α
  -- Step 5: Push out `SP` along `β : ΩU_C ⟶ U_A` to get `SU : 0 → U_A → U_B → U_C → 0`!
  let SU := SP.push β
  have hSU : SU.ShortExact := hSP.push β
  -- Induced map `q : U_B ⟶ W` (with `q ≫ SW.g = SU.g` and `SU.f ≫ q = SA.g ≫ SW.f`)!
  have hpo_comm : SP.f ≫ t = β ≫ (SA.g ≫ SW.f) := by
    rw [← Category.assoc, hβ, hα]
  let q : pushout SP.f β ⟶ SW.X₂ := pushout.desc t (SA.g ≫ SW.f) hpo_comm
  have hq_epi : Epi q := by
    refine ConcreteCategory.epi_of_surjective q fun w => ?_
    have : Epi SP.g := hSP.epi_g
    obtain ⟨x, hx⟩ := surjective_of_epi_fg SP.g (SW.g.hom.hom w)
    have hdiff : SW.g.hom.hom (w - t.hom.hom x) = 0 := by
      rw [map_sub]
      have hc := congrArg (fun φ : SP.X₂ ⟶ SC.X₂ => φ.hom.hom x) ht
      change SW.g.hom.hom (t.hom.hom x) = SP.g.hom.hom x at hc
      rw [hc, hx, sub_self]
    obtain ⟨a, ha⟩ := ((shortExact_iff_fg SW).mp hSW).2.2 _ hdiff
    have : Epi SA.g := hSA.epi_g
    obtain ⟨u, hu⟩ := surjective_of_epi_fg SA.g a
    refine ⟨(pushout.inl SP.f β).hom.hom x + (pushout.inr SP.f β).hom.hom u, ?_⟩
    change q.hom.hom ((pushout.inl SP.f β).hom.hom x + (pushout.inr SP.f β).hom.hom u) = w
    rw [map_add]
    have h1 := congrArg (fun φ : SP.X₂ ⟶ SW.X₂ => φ.hom.hom x) (pushout.inl_desc t (SA.g ≫ SW.f) hpo_comm)
    have h2 := congrArg (fun φ : SA.X₂ ⟶ SW.X₂ => φ.hom.hom u) (pushout.inr_desc t (SA.g ≫ SW.f) hpo_comm)
    change q.hom.hom ((pushout.inl SP.f β).hom.hom x) = t.hom.hom x at h1
    change q.hom.hom ((pushout.inr SP.f β).hom.hom u) = SW.f.hom.hom (SA.g.hom.hom u) at h2
    rw [h1, h2, hu, ha, add_sub_cancel]
  -- Check `kernel q ≅ SA.X₁` (by snake / elementwise)!
  have hKerQ : 𝒳.positiveExtRightOrthogonal.{u + 1} (kernel q) := by
    have hSAq0 : (SA.f ≫ SU.f) ≫ q = 0 := by
      change SA.f ≫ pushout.inr SP.f β ≫ pushout.desc t (SA.g ≫ SW.f) hpo_comm = 0
      rw [pushout.inr_desc, ← Category.assoc, SA.zero, Limits.zero_comp]
    let ιY : SA.X₁ ⟶ kernel q := kernel.lift q (SA.f ≫ SU.f) hSAq0
    have hιY_mono : Mono ιY := by
      have : Mono SA.f := hSA.mono_f
      have : Mono SU.f := hSU.mono_f
      exact mono_of_mono_fac (kernel.lift_ι q (SA.f ≫ SU.f) hSAq0)
    have hιY_epi : Epi ιY := by
      refine ConcreteCategory.epi_of_surjective ιY fun k => ?_
      have hq0 : q.hom.hom ((kernel.ι q).hom.hom k) = 0 :=
        congrArg (fun φ : kernel q ⟶ SW.X₂ => φ.hom.hom k) (kernel.condition q)
      have hSUg0 : SU.g.hom.hom ((kernel.ι q).hom.hom k) = 0 := by
        have hqSU : q ≫ SW.g = SU.g := by
          apply pushout.hom_ext
          · change (pushout.inl SP.f β ≫ pushout.desc t (SA.g ≫ SW.f) hpo_comm) ≫ SW.g =
              pushout.inl SP.f β ≫ pushout.desc SP.g 0 (by rw [SP.zero, Limits.comp_zero])
            rw [pushout.inl_desc, ht, pushout.inl_desc]
          · change (pushout.inr SP.f β ≫ pushout.desc t (SA.g ≫ SW.f) hpo_comm) ≫ SW.g =
              pushout.inr SP.f β ≫ pushout.desc SP.g 0 (by rw [SP.zero, Limits.comp_zero])
            rw [pushout.inr_desc, Category.assoc, SW.zero, Limits.comp_zero, pushout.inr_desc]
            rfl
        have hc := congrArg (fun φ : pushout SP.f β ⟶ SC.X₂ => φ.hom.hom ((kernel.ι q).hom.hom k)) hqSU
        change SW.g.hom.hom (q.hom.hom ((kernel.ι q).hom.hom k)) =
          SU.g.hom.hom ((kernel.ι q).hom.hom k) at hc
        rw [← hc, hq0, map_zero]
        rfl
      obtain ⟨u, hu⟩ := ((shortExact_iff_fg SU).mp hSU).2.2 _ hSUg0
      have hSAgu : SA.g.hom.hom u = 0 := by
        have : Mono SW.f := hSW.mono_f
        apply FGModuleCat.injective_of_mono SW.f
        have hc := congrArg (fun φ : SA.X₂ ⟶ SW.X₂ => φ.hom.hom u)
          (pushout.inr_desc t (SA.g ≫ SW.f) hpo_comm)
        change q.hom.hom (SU.f.hom.hom u) = SW.f.hom.hom (SA.g.hom.hom u) at hc
        rw [← hc, hu, hq0, map_zero]
      obtain ⟨y, hy⟩ := ((shortExact_iff_fg SA).mp hSA).2.2 u hSAgu
      refine ⟨y, FGModuleCat.injective_of_mono (kernel.ι q) ?_⟩
      have hc := congrArg (fun φ : SA.X₁ ⟶ pushout SP.f β => φ.hom.hom y)
        (kernel.lift_ι q (SA.f ≫ SU.f) hSAq0)
      change (kernel.ι q).hom.hom (ιY.hom.hom y) = SU.f.hom.hom (SA.f.hom.hom y) at hc
      change (kernel.ι q).hom.hom (ιY.hom.hom y) = (kernel.ι q).hom.hom k
      rw [hc, hy, hu]
    have : IsIso ιY := isIso_of_mono_of_epi ιY
    exact 𝒳.positiveExtRightOrthogonal.prop_of_iso (asIso ιY) hYA
  -- Also `kernel v ≅ SC.X₁` (since `v = pullback.snd SC.g S0.g` is pullback of `SC.g` along `S0.g`)!
  have hKerV : 𝒳.positiveExtRightOrthogonal.{u + 1} (kernel v) := by
    let ιC : SC.X₁ ⟶ kernel v := kernel.lift v (pullback.lift SC.f 0 (by
      rw [SC.zero, Limits.zero_comp])) (by
      rw [pullback.lift_snd])
    have hιC_mono : Mono ιC := by
      have : Mono SC.f := hSC.mono_f
      refine ConcreteCategory.mono_of_injective ιC fun y₁ y₂ hy => ?_
      apply FGModuleCat.injective_of_mono SC.f
      have hcomp : ιC ≫ (kernel.ι v ≫ pullback.fst SC.g S0.g) = SC.f := by
        rw [← Category.assoc, kernel.lift_ι, pullback.lift_fst]
      have hc1 := congrArg (fun φ : SC.X₁ ⟶ SC.X₂ => φ.hom.hom y₁) hcomp
      have hc2 := congrArg (fun φ : SC.X₁ ⟶ SC.X₂ => φ.hom.hom y₂) hcomp
      change (pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom (ιC.hom.hom y₁)) = SC.f.hom.hom y₁ at hc1
      change (pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom (ιC.hom.hom y₂)) = SC.f.hom.hom y₂ at hc2
      change ιC.hom.hom y₁ = ιC.hom.hom y₂ at hy
      rw [← hc1, ← hc2, hy]
    have hιC_epi : Epi ιC := by
      refine ConcreteCategory.epi_of_surjective ιC fun k => ?_
      have hv0 : v.hom.hom ((kernel.ι v).hom.hom k) = 0 :=
        congrArg (fun φ : kernel v ⟶ S.X₂ => φ.hom.hom k) (kernel.condition v)
      have hSCg0 : SC.g.hom.hom ((pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom k)) = 0 := by
        have hc := congrArg (fun φ : SW.X₂ ⟶ SC.X₃ => φ.hom.hom ((kernel.ι v).hom.hom k))
          (pullback.condition (f := SC.g) (g := S0.g))
        change SC.g.hom.hom ((pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom k)) =
          S0.g.hom.hom (v.hom.hom ((kernel.ι v).hom.hom k)) at hc
        rw [hc, hv0, map_zero]
      obtain ⟨y, hy⟩ := ((shortExact_iff_fg SC).mp hSC).2.2 _ hSCg0
      refine ⟨y, FGModuleCat.injective_of_mono (kernel.ι v) ?_⟩
      have heq_fst : (pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom (ιC.hom.hom y)) =
          (pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom k) := by
        have hc := congrArg (fun φ : SC.X₁ ⟶ SC.X₂ => φ.hom.hom y)
          (by rw [← Category.assoc, kernel.lift_ι, pullback.lift_fst] :
            ιC ≫ kernel.ι v ≫ pullback.fst SC.g S0.g = SC.f)
        change (pullback.fst SC.g S0.g).hom.hom ((kernel.ι v).hom.hom (ιC.hom.hom y)) =
          SC.f.hom.hom y at hc
        rw [hc, hy]
      have heq_snd : v.hom.hom ((kernel.ι v).hom.hom (ιC.hom.hom y)) =
          v.hom.hom ((kernel.ι v).hom.hom k) := by
        rw [hv0]
        exact congrArg (fun φ : kernel v ⟶ S.X₂ => φ.hom.hom (ιC.hom.hom y)) (kernel.condition v)
      let m1 : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ SW.X₂ :=
        FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ SW.X₂.obj ((kernel.ι v).hom.hom (ιC.hom.hom y)))
      let m2 : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ SW.X₂ :=
        FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ SW.X₂.obj ((kernel.ι v).hom.hom k))
      have hm : m1 = m2 := pullback.hom_ext
        (by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
            change (pullback.fst SC.g S0.g).hom.hom (r • _) = (pullback.fst SC.g S0.g).hom.hom (r • _)
            rw [map_smul, map_smul, heq_fst])
        (by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
            change v.hom.hom (r • _) = v.hom.hom (r • _)
            rw [map_smul, map_smul, heq_snd])
      have h1 : (1 : Λᵐᵒᵖ) • ((kernel.ι v).hom.hom (ιC.hom.hom y)) =
          (1 : Λᵐᵒᵖ) • ((kernel.ι v).hom.hom k) :=
        congrArg (fun φ : FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⟶ SW.X₂ => φ.hom.hom 1) hm
      change (kernel.ι v).hom.hom (ιC.hom.hom y) = (kernel.ι v).hom.hom k
      simpa only [one_smul] using h1
    have : IsIso ιC := isIso_of_mono_of_epi ιC
    exact 𝒳.positiveExtRightOrthogonal.prop_of_iso (asIso ιC) hYC
  -- Step 6: `q ≫ v : U_B ↠ B` has kernel in `0 → kernel q → kernel (q ≫ v) → kernel v → 0`!
  have : Epi v := hv_epi
  have : Epi (q ≫ v) := epi_comp q v
  let SB : ShortComplex (RightMod Λ) := ShortComplex.kernelSequence (q ≫ v)
  have hSB : SB.ShortExact := TauCeti.kernelSequence_shortExact (q ≫ v)
  let hKq := TauCeti.kernelSequence_shortExact q
  let v' : (ShortComplex.kernelSequence q).X₃ ⟶ S.X₂ := v
  have : Epi v' := hv_epi
  obtain ⟨TK, hTK, hTK1, hTK2, hTK3⟩ := shortExact_kernel_comp_epi hKq v'
  have hYB_orth : 𝒳.positiveExtRightOrthogonal.{u + 1} SB.X₁ := by
    have : (𝒳.positiveExtRightOrthogonal.{u + 1}).IsClosedUnderExtensions := inferInstance
    change 𝒳.positiveExtRightOrthogonal.{u + 1} (kernel ((ShortComplex.kernelSequence q).g ≫ v'))
    rw [← hTK2]
    exact 𝒳.positiveExtRightOrthogonal.prop_X₂_of_shortExact hTK
      (hTK1.symm ▸ hKerQ) (hTK3.symm ▸ hKerV)
  exact ⟨SU, SB, hSU, rfl, rfl, hSB, rfl, rfl, hYB_orth⟩

/-- Every simple right `Λ`-module is isomorphic to a summand of `topObj Λ`. -/
private theorem exists_simple_decomp_topΛ [IsArtinianRing Λᵐᵒᵖ] :
    ∃ (r : ℕ) (S : Fin r → RightMod Λ),
      (∀ j : Fin r, Simple (S j)) ∧
      (∀ M : RightMod Λ, Simple M → ∃ j : Fin r, Nonempty (M ≅ S j)) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  obtain ⟨r, S, hS_loc, ⟨eTop⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct (topObj ΛMod)
  have hSS : IsSemisimpleModule Λᵐᵒᵖ (topObj ΛMod).obj := isSemisimple_top ΛMod
  have hS_simple : ∀ j : Fin r, Simple (S j) := fun j => by
    have : IsLocalRing (End (S j)) := hS_loc j
    have hInd : CategoryTheory.Indecomposable (S j) := TauCeti.indecomposable_of_isLocalRing_end
    have hRet : Retract (S j) (topObj ΛMod) :=
      { i := biproduct.ι S j ≫ eTop.inv
        r := eTop.hom ≫ biproduct.π S j
        retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
    have : Mono hRet.i := ⟨fun g₁ g₂ hg => by
      have := congrArg (· ≫ hRet.r) hg
      simpa only [Category.assoc, hRet.retract, Category.comp_id] using this⟩
    have hInj : Function.Injective hRet.i.hom.hom := FGModuleCat.injective_of_mono hRet.i
    have hSubSS : IsSemisimpleModule Λᵐᵒᵖ (LinearMap.range hRet.i.hom.hom) := inferInstance
    let eR : (S j).obj ≃ₗ[Λᵐᵒᵖ] LinearMap.range hRet.i.hom.hom :=
      LinearEquiv.ofInjective hRet.i.hom.hom hInj
    have hSJ_ss : IsSemisimpleModule Λᵐᵒᵖ (S j).obj :=
      IsSemisimpleModule.congr eR
    -- A nonzero indecomposable semisimple module is simple!
    refine ⟨fun {Z} f _ => ⟨fun hf_iso hf0 => ?_, fun hf0 => ?_⟩⟩
    · have : IsZero Z := by
        rw [IsZero.iff_id_eq_zero]
        apply (cancel_mono f).mp; rw [hf0, Limits.comp_zero, Limits.zero_comp]
      exact hInd.1 (this.of_iso (asIso f).symm)
    · have hinj : Function.Injective f.hom.hom := FGModuleCat.injective_of_mono f
      obtain ⟨ret, hret⟩ := exists_leftInverse_of_injective_semisimple f.hom.hom hinj
      let retHom : S j ⟶ Z := FGModuleCat.ofHom ret
      have hsec : f ≫ retHom = 𝟙 Z := by ext x; exact LinearMap.congr_fun hret x
      have hCS : (ShortComplex.cokernelSequence f).ShortExact := TauCeti.cokernelSequence_shortExact f
      let spl := ShortComplex.Splitting.ofExactOfRetraction _ hCS.exact retHom hsec hCS.epi_g
      let r0 : S j ⟶ Z := spl.r
      let s0 : cokernel f ⟶ S j := spl.s
      let eBip : S j ≅ Z ⊞ cokernel f :=
        { hom := biprod.lift r0 (cokernel.π f)
          inv := biprod.desc f s0
          hom_inv_id := by rw [biprod.lift_desc]; exact spl.id
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                  biprod.inl_fst]; exact spl.f_r
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                  biprod.inl_snd]; exact cokernel.condition f
            · apply biprod.hom_ext
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                  biprod.inr_fst]; exact spl.s_r
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                  biprod.inr_snd]; exact spl.s_g }
      rcases hInd.2 Z (cokernel f) eBip with hZ0 | hC0
      · exfalso; exact hf0 (hZ0.eq_of_src f 0)
      · have hEpi : Epi f := by
          refine ⟨fun {W} g₁ g₂ hg => ?_⟩
          have hsub : f ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, hg, sub_self]
          have hdesc : cokernel.π f ≫ cokernel.desc f (g₁ - g₂) hsub = g₁ - g₂ := cokernel.π_desc _ _ _
          have h0 : cokernel.π f = 0 := hC0.eq_of_tgt _ _
          rw [h0, Limits.zero_comp] at hdesc
          exact sub_eq_zero.mp hdesc.symm
        exact isIso_of_mono_of_epi f
  refine ⟨r, S, hS_simple, fun M hM => ?_⟩
  -- Every simple module `M` is nonzero, hence admits a nonzero map `ΛMod ⟶ M` (which is epi!).
  have hM_nz : ¬ IsZero M := fun h0 =>
    Simple.not_isZero M h0
  have hM_nt : ∃ x : M.obj, x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hM_nz; rw [IsZero.iff_id_eq_zero]; ext x; exact hall x
  obtain ⟨x₀, hx₀⟩ := hM_nt
  let p : ΛMod ⟶ M := FGModuleCat.ofHom (LinearMap.toSpanSingleton Λᵐᵒᵖ M.obj x₀)
  have hp_ne : p ≠ 0 := fun h => hx₀ (by
    have h1 := congrArg (fun φ : ΛMod ⟶ M => φ.hom.hom 1) h
    change (1 : Λᵐᵒᵖ) • x₀ = 0 at h1; rwa [one_smul] at h1)
  have hp_epi : Epi p := epi_of_ne_zero_to_simple hp_ne
  -- Since `M` is simple, `rad M = 0` (`J(Λᵐᵒᵖ)` annihilates every simple module), so `p` factors
  -- through `topProj ΛMod : ΛMod ↠ topObj ΛMod`!
  have hradM : moduleRad M = ⊥ := by
    have hJ : Ring.jacobson Λᵐᵒᵖ • (⊤ : Submodule Λᵐᵒᵖ M.obj) ≤ Module.jacobson Λᵐᵒᵖ M.obj :=
      Ring.jacobson_smul_top_le Λᵐᵒᵖ M.obj
    have hM_simp : IsSimpleModule Λᵐᵒᵖ M.obj := by
      have hbot_top : ∀ N : Submodule Λᵐᵒᵖ M.obj, N = ⊥ ∨ N = ⊤ := fun N => by
        have : Module.Finite Λᵐᵒᵖ N := finite_submodule N
        let incl : FGModuleCat.of Λᵐᵒᵖ N ⟶ M := FGModuleCat.ofHom N.subtype
        have : Mono incl := ConcreteCategory.mono_of_injective incl Subtype.val_injective
        by_cases h0 : incl = 0
        · left; ext x
          refine ⟨fun hx => ?_, fun hx => by rw [Submodule.mem_bot] at hx; rw [hx]; exact N.zero_mem⟩
          have h1 := congrArg (fun φ : FGModuleCat.of Λᵐᵒᵖ N ⟶ M => φ.hom.hom ⟨x, hx⟩) h0
          rw [Submodule.mem_bot]; exact h1
        · right
          have : IsIso incl := isIso_of_mono_of_ne_zero h0
          ext x
          refine ⟨fun _ => trivial, fun _ => ?_⟩
          obtain ⟨⟨y, hy⟩, hxy⟩ := surjective_of_epi_fg incl x
          change y = x at hxy
          rwa [← hxy]
      exact { exists_pair_ne := ⟨⊥, ⊤, fun h => by
                have hx0' : x₀ ∈ (⊥ : Submodule Λᵐᵒᵖ M.obj) := h ▸ trivial
                rw [Submodule.mem_bot] at hx0'
                exact hx₀ hx0'⟩
              eq_bot_or_eq_top := hbot_top }
    have hSS_M : IsSemisimpleModule Λᵐᵒᵖ M.obj := inferInstance
    have hle := IsSemisimpleModule.jacobson_le_ker Λᵐᵒᵖ Λᵐᵒᵖ M.obj M.obj LinearMap.id
    rw [LinearMap.ker_id] at hle
    exact le_bot_iff.mp (hJ.trans hle)
  have hrad_zero : radIncl ΛMod ≫ p = 0 := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, ha⟩
    have hmem : p.hom.hom a ∈ moduleRad M :=
      map_moduleRad_le p ⟨a, ha, rfl⟩
    rw [hradM] at hmem
    exact hmem
  let hRadSE := radShortComplex_shortExact ΛMod
  have : Epi (radShortComplex ΛMod).g := hRadSE.epi_g
  let q : topObj ΛMod ⟶ M := hRadSE.exact.desc p hrad_zero
  have hq_comp : topProj ΛMod ≫ q = p := hRadSE.exact.g_desc p hrad_zero
  have hq_ne : q ≠ 0 := fun h => hp_ne (by rw [← hq_comp, h, Limits.comp_zero])
  have hex_j : ∃ j : Fin r, biproduct.ι S j ≫ eTop.inv ≫ q ≠ 0 := by
    by_contra hall; push Not at hall
    apply hq_ne
    have h0 : eTop.inv ≫ q = 0 := by
      apply biproduct.hom_ext'; intro j; rw [Limits.comp_zero]; exact hall j
    rw [← Category.id_comp q, ← eTop.hom_inv_id, Category.assoc, h0, Limits.comp_zero]
  obtain ⟨j, hj⟩ := hex_j
  have : Simple (S j) := hS_simple j
  have : Epi (biproduct.ι S j ≫ eTop.inv ≫ q) := epi_of_ne_zero_to_simple hj
  have : IsIso (biproduct.ι S j ≫ eTop.inv ≫ q) := isIso_of_epi_of_ne_zero hj
  exact ⟨j, ⟨(asIso (biproduct.ι S j ≫ eTop.inv ≫ q)).symm⟩⟩

/-- Admissible `d`-step filtration in `RightMod Λ` by `InAdd T` (ambient formulation). -/
def HasModFiltration (T : RightMod Λ) : ℕ → RightMod Λ → Prop
  | 0, Y => IsZero Y
  | d + 1, Y => ∃ (S : ShortComplex (RightMod Λ)),
      S.ShortExact ∧ HasModFiltration T d S.X₁ ∧ S.X₂ = Y ∧ InAdd T S.X₃

/-- Every object with a `HasModFiltration T d` lies in `𝒳` when `T ∈ 𝒳` and `𝒳` is extension-
and summand-closed. -/
theorem mem_of_hasModFiltration {𝒳 : ObjectProperty (RightMod Λ)}
    (h𝒞 : IsExtensionSummandClosed 𝒳) {T : RightMod Λ} (hT : 𝒳 T) :
    ∀ {d : ℕ} {Y : RightMod Λ}, HasModFiltration T d Y → 𝒳 Y := by
  have : 𝒳.IsClosedUnderIsomorphisms := h𝒞.1
  have : 𝒳.ContainsZero := h𝒞.2.1
  have : 𝒳.IsClosedUnderExtensions := h𝒞.2.2.1
  have : 𝒳.IsStableUnderRetracts := h𝒞.2.2.2
  have hPow : ∀ n : ℕ, 𝒳 (finPower T n) := by
    intro n
    induction n with
    | zero => exact 𝒳.prop_of_isZero (isZero_zero _)
    | succ n ih =>
      exact 𝒳.prop_X₂_of_shortExact
        (ShortComplex.Splitting.shortExact
          (ShortComplex.Splitting.ofHasBinaryBiproduct (finPower T n) T))
        ih hT
  intro d
  induction d with
  | zero => intro Y hY; exact 𝒳.prop_of_isZero hY
  | succ d ih =>
    rintro Y ⟨S, hS, h1, rfl, n, ⟨r⟩⟩
    exact 𝒳.prop_X₂_of_shortExact hS (ih h1) (𝒳.prop_of_retract r (hPow n))

/-- `HasModFiltration T d` is functorially finite in `RightMod Λ` (by induction via Smalø's
extension lemma). -/
theorem isFunctoriallyFinite_hasModFiltration (k : Type u) [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ] (T : RightMod Λ) (d : ℕ) :
    Statement.IsFunctoriallyFinite (HasModFiltration T d) := by
  induction d with
  | zero =>
    constructor
    · intro M
      refine ⟨0, 0, isZero_zero _, fun U hU g => ⟨0, by rw [Limits.zero_comp]; exact hU.eq_of_src _ _⟩⟩
    · intro M
      refine ⟨0, 0, isZero_zero _, fun U hU g => ⟨0, by rw [Limits.comp_zero]; exact hU.eq_of_tgt _ _⟩⟩
  | succ d ih =>
    have hEq : HasModFiltration T (d + 1) = ExtStep (HasModFiltration T d) (InAdd T) := rfl
    rw [hEq]
    exact ⟨isContravariantlyFinite_extStep k ih.1 (isContravariantlyFinite_inAdd k T),
           isCovariantlyFinite_extStep ih.2 (isCovariantlyFinite_inAdd k T)⟩

/-- **Theorem 2.4 (`c6 → c4`)** in `RightMod Λ`: if `𝒳 ⊆ RightMod Λ` is resolving and every simple
right `Λ`-module admits a right `𝒳`-approximation, then there exist `T ∈ 𝒳` and `d ≥ 1` such that
every `X ∈ 𝒳` is a retract of an object admitting a `HasModFiltration T d`. -/
theorem exists_filtration_of_simple_approx (k : Type u) [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hSimple : ∀ S : RightMod Λ, Simple S →
      ∃ (U : RightMod Λ) (f : U ⟶ S), Statement.IsRightApproximation 𝒳 f) :
    ∃ (T : RightMod Λ) (d : ℕ), 𝒳 T ∧ 1 ≤ d ∧
      ∀ X : RightMod Λ, 𝒳 X → ∃ Y : RightMod Λ, Nonempty (Retract X Y) ∧ HasModFiltration T d Y := by
  let : HasExt.{u + 1} (RightMod Λ) := HasExt.standard (RightMod Λ)
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  have : 𝒳.IsARResolving := isARResolving_of_isResolving hRes
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒳).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
  -- Step 1: Representatives `S : Fin r → RightMod Λ` of all simple modules, and minimal special
  -- right `𝒳`-approximations `0 → Y_j → X_j → S_j → 0`.
  obtain ⟨r, S, hS_simple, hS_cover⟩ := exists_simple_decomp_topΛ (Λ := Λ)
  have hApproxS : ∀ j : Fin r, ∃ (Xj : RightMod Λ) (fj : Xj ⟶ S j),
      𝒳 Xj ∧ (ShortComplex.kernelSequence fj).ShortExact ∧
      𝒳.positiveExtRightOrthogonal.{u + 1} (kernel fj) := fun j => by
    obtain ⟨U₀, f₀, hf₀⟩ := hSimple (S j) (hS_simple j)
    obtain ⟨X, rX, _, ha, hmin⟩ := FGModuleCat.exists_isRightApproximation_isRightMinimal
      ((isRightApproximation_iff_tauCeti 𝒳 f₀).mp hf₀) (TauCeti.isFiniteLength_of_finite Λᵐᵒᵖ U₀)
    obtain ⟨hK, hO⟩ := ha.shortExact_kernel_and_positiveExtRightOrthogonal hmin
    exact ⟨X, rX.i ≫ f₀, ha.prop, hK, hO⟩
  choose Xj fj hXj hKSj hOSj using hApproxS
  let T : RightMod Λ := ⨁ Xj
  have hT_mem : 𝒳 T := by
    have hAux : ∀ (m : ℕ) (F : Fin m → RightMod Λ), (∀ i, 𝒳 (F i)) → 𝒳 (⨁ F) := by
      intro m
      induction m with
      | zero =>
        intro F _
        have hZ : IsZero (⨁ F) := by
          rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
        exact 𝒳.prop_of_isZero hZ
      | succ m ih =>
        intro F hF
        let F' : Fin m → RightMod Λ := fun i => F i.castSucc
        have hPrev := ih F' (fun i => hF i.castSucc)
        let e : (⨁ F') ⊞ F (Fin.last m) ≅ ⨁ F :=
          { hom := biprod.desc
              (biproduct.desc fun i => biproduct.ι F i.castSucc)
              (biproduct.ι F (Fin.last m))
            inv := biproduct.desc (Fin.lastCases biprod.inr (fun i => biproduct.ι F' i ≫ biprod.inl))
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
              · rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, biproduct.ι_desc,
                  Category.comp_id] }
        exact 𝒳.prop_of_iso e (𝒳.prop_X₂_of_shortExact
          (ShortComplex.Splitting.shortExact
            (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPrev (hF (Fin.last m)))
    exact hAux r Xj hXj
  have hXj_inAdd : ∀ j : Fin r, InAdd T (Xj j) := fun j =>
    let rj : Retract (Xj j) (finPower T 1) :=
      { i := biproduct.ι Xj j ≫ (biprod.inr : T ⟶ (0 : RightMod Λ) ⊞ T)
        r := (biprod.snd : (0 : RightMod Λ) ⊞ T ⟶ T) ≫ biproduct.π Xj j
        retract := by
          change biproduct.ι Xj j ≫ (biprod.inr : T ⟶ (0 : RightMod Λ) ⊞ T) ≫
            (biprod.snd : (0 : RightMod Λ) ⊞ T ⟶ T) ≫ biproduct.π Xj j = 𝟙 (Xj j)
          rw [biprod.inr_snd_assoc, biproduct.ι_π_self] }
    ⟨1, ⟨rj⟩⟩
  -- Step 2: Every semisimple module `M` admits `0 → Y → U → M → 0` with `InAdd T U` and `Y ∈ 𝒳^{⊥>0}`!
  have hSS_approx : ∀ M : RightMod Λ, IsSemisimpleModule Λᵐᵒᵖ M.obj →
      ∃ (S : ShortComplex (RightMod Λ)), S.ShortExact ∧ S.X₃ = M ∧ InAdd T S.X₂ ∧
        𝒳.positiveExtRightOrthogonal.{u + 1} S.X₁ := by
    intro M hM
    obtain ⟨m, Cs, hCs_loc, ⟨eM⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct M
    -- Each indecomposable summand `Cs a` is simple, hence `≅ S j` for some `j`!
    have hCs_approx : ∀ a : Fin m, ∃ (Sa : ShortComplex (RightMod Λ)),
        Sa.ShortExact ∧ Sa.X₃ = Cs a ∧ InAdd T Sa.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} Sa.X₁ := fun a => by
      have : IsLocalRing (End (Cs a)) := hCs_loc a
      have hInd : CategoryTheory.Indecomposable (Cs a) := TauCeti.indecomposable_of_isLocalRing_end
      have hRet : Retract (Cs a) M :=
        { i := biproduct.ι Cs a ≫ eM.inv
          r := eM.hom ≫ biproduct.π Cs a
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
      have : Mono hRet.i := ⟨fun g₁ g₂ hg => by
        have := congrArg (· ≫ hRet.r) hg
        simpa only [Category.assoc, hRet.retract, Category.comp_id] using this⟩
      have hInj : Function.Injective hRet.i.hom.hom := FGModuleCat.injective_of_mono hRet.i
      have hSubSS : IsSemisimpleModule Λᵐᵒᵖ (LinearMap.range hRet.i.hom.hom) := inferInstance
      let eR : (Cs a).obj ≃ₗ[Λᵐᵒᵖ] LinearMap.range hRet.i.hom.hom :=
        LinearEquiv.ofInjective hRet.i.hom.hom hInj
      have hCa_ss : IsSemisimpleModule Λᵐᵒᵖ (Cs a).obj := IsSemisimpleModule.congr eR
      have hCa_simp : Simple (Cs a) := by
        refine ⟨fun {Z} f _ => ⟨fun hf_iso hf0 => ?_, fun hf0 => ?_⟩⟩
        · have : IsZero Z := by
            rw [IsZero.iff_id_eq_zero]
            apply (cancel_mono f).mp; rw [hf0, Limits.comp_zero, Limits.zero_comp]
          exact hInd.1 (this.of_iso (asIso f).symm)
        · obtain ⟨ret, hret⟩ := exists_leftInverse_of_injective_semisimple f.hom.hom
            (FGModuleCat.injective_of_mono f)
          let retHom : Cs a ⟶ Z := FGModuleCat.ofHom ret
          have hsec : f ≫ retHom = 𝟙 Z := by ext x; exact LinearMap.congr_fun hret x
          have hCS := TauCeti.cokernelSequence_shortExact f
          let spl := ShortComplex.Splitting.ofExactOfRetraction _ hCS.exact retHom hsec hCS.epi_g
          let r0 : Cs a ⟶ Z := spl.r
          let s0 : cokernel f ⟶ Cs a := spl.s
          let eBip : Cs a ≅ Z ⊞ cokernel f :=
            { hom := biprod.lift r0 (cokernel.π f)
              inv := biprod.desc f s0
              hom_inv_id := by rw [biprod.lift_desc]; exact spl.id
              inv_hom_id := by
                apply biprod.hom_ext'
                · apply biprod.hom_ext
                  · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                      biprod.inl_fst]; exact spl.f_r
                  · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                      biprod.inl_snd]; exact cokernel.condition f
                · apply biprod.hom_ext
                  · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                      biprod.inr_fst]; exact spl.s_r
                  · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                      biprod.inr_snd]; exact spl.s_g }
          rcases hInd.2 Z (cokernel f) eBip with hZ0 | hC0
          · exfalso; exact hf0 (hZ0.eq_of_src f 0)
          · have : Epi f := ⟨fun {W} g₁ g₂ hg => by
              have hsub : f ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, hg, sub_self]
              have hdesc := cokernel.π_desc f (g₁ - g₂) hsub
              rw [hC0.eq_of_tgt (cokernel.π f) 0, Limits.zero_comp] at hdesc
              exact sub_eq_zero.mp hdesc.symm⟩
            exact isIso_of_mono_of_epi f
      obtain ⟨j, ⟨eCS⟩⟩ := hS_cover (Cs a) hCa_simp
      let Sa : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (kernel.ι (fj j)) (fj j ≫ eCS.inv)
          (by rw [← Category.assoc, kernel.condition, Limits.zero_comp])
      have hIsoS : ShortComplex.kernelSequence (fj j) ≅ Sa :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eCS.symm
          (by simp [Sa, ShortComplex.kernelSequence]) (by simp [Sa, ShortComplex.kernelSequence])
      exact ⟨Sa, ShortComplex.shortExact_of_iso hIsoS (hKSj j), rfl, hXj_inAdd j, hOSj j⟩
    -- Take direct sum over `a : Fin m` by induction on `m`!
    have hBipSum : ∀ (n : ℕ) (Fs : Fin n → RightMod Λ),
        (∀ a : Fin n, ∃ (Sa : ShortComplex (RightMod Λ)),
          Sa.ShortExact ∧ Sa.X₃ = Fs a ∧ InAdd T Sa.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} Sa.X₁) →
        ∃ (SB : ShortComplex (RightMod Λ)),
          SB.ShortExact ∧ SB.X₃ = (⨁ Fs) ∧ InAdd T SB.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} SB.X₁ := by
      intro n
      induction n with
      | zero =>
        intro Fs _
        have hZ : IsZero (⨁ Fs) := by
          rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
        have h0eq : ∀ x : (0 : RightMod Λ).obj, x = 0 := fun x =>
          congrArg (fun φ : (0 : RightMod Λ) ⟶ 0 => φ.hom.hom x) ((isZero_zero _).eq_of_src (𝟙 0) 0)
        let S0 : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 : (0 : RightMod Λ) ⟶ 0) (by simp)
        have hS0 : S0.ShortExact := by
          rw [shortExact_iff_fg]
          exact ⟨fun a b _ => (h0eq a).trans (h0eq b).symm,
                 fun z => ⟨0, (h0eq _).trans (h0eq z).symm⟩,
                 fun w _ => ⟨0, (h0eq _).trans (h0eq w).symm⟩⟩
        let eZ : (0 : RightMod Λ) ≅ ⨁ Fs := (isZero_zero _).iso hZ
        let SZ : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 ≫ eZ.hom) (by simp)
        have hIsoZ : S0 ≅ SZ := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eZ (by simp [S0, SZ]) (by simp [S0, SZ])
        exact ⟨SZ, ShortComplex.shortExact_of_iso hIsoZ hS0, rfl, finPower_mem_inAdd T 0,
          𝒳.positiveExtRightOrthogonal.prop_of_isZero (isZero_zero _)⟩
      | succ n ih =>
        intro Fs hFs
        let Fs' : Fin n → RightMod Λ := fun i => Fs i.castSucc
        obtain ⟨S₁, hS₁, hS₁3, hS₁2, hS₁1⟩ := ih Fs' (fun a => hFs a.castSucc)
        obtain ⟨S₂, hS₂, hS₂3, hS₂2, hS₂1⟩ := hFs (Fin.last n)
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
        let e3 : S₁.X₃ ⊞ S₂.X₃ ≅ ⨁ Fs :=
          biprod.mapIso (eqToIso hS₁3) (eqToIso hS₂3) ≪≫ e
        have hBip0 : biprod.map S₁.f S₂.f ≫ biprod.map S₁.g S₂.g = 0 := by
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, biprod.inl_map, S₁.zero_assoc, Limits.zero_comp, Limits.comp_zero]
          · rw [biprod.inr_map_assoc, biprod.inr_map, S₂.zero_assoc, Limits.zero_comp, Limits.comp_zero]
        let SB : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g ≫ e3.hom) (by
            rw [← Category.assoc, hBip0, Limits.zero_comp])
        have hBipSE : (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) hBip0).ShortExact := by
          rw [shortExact_iff_fg]
          have hs1 := (shortExact_iff_fg S₁).mp hS₁
          have hs2 := (shortExact_iff_fg S₂).mp hS₂
          refine ⟨?_, ?_, ?_⟩
          · intro x y h
            have h1 := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₂ => φ.hom.hom (x - y))
              (biprod.map_fst S₁.f S₂.f)
            have h2 := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₂.X₂ => φ.hom.hom (x - y))
              (biprod.map_snd S₁.f S₂.f)
            have hsub : (biprod.map S₁.f S₂.f).hom.hom (x - y) = 0 := by rw [map_sub, h, sub_self]
            change (biprod.fst (X := S₁.X₂) (Y := S₂.X₂)).hom.hom ((biprod.map S₁.f S₂.f).hom.hom (x - y)) =
              S₁.f.hom.hom ((biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) at h1
            change (biprod.snd (X := S₁.X₂) (Y := S₂.X₂)).hom.hom ((biprod.map S₁.f S₂.f).hom.hom (x - y)) =
              S₂.f.hom.hom ((biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) at h2
            rw [hsub, map_zero] at h1 h2
            have hx1 : (biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y) = 0 :=
              hs1.1 (h1.symm.trans (map_zero _).symm)
            have hx2 : (biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y) = 0 :=
              hs2.1 (h2.symm.trans (map_zero _).symm)
            have htot := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁ => φ.hom.hom (x - y))
              (biprod.total (X := S₁.X₁) (Y := S₂.X₁))
            change (biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom
                ((biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) +
              (biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom
                ((biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) = x - y at htot
            rw [hx1, hx2, map_zero, map_zero, add_zero] at htot
            exact sub_eq_zero.mp htot.symm
          · intro z
            obtain ⟨u₁, hu₁⟩ := hs1.2.1 ((biprod.fst (X := S₁.X₃) (Y := S₂.X₃)).hom.hom z)
            obtain ⟨u₂, hu₂⟩ := hs2.2.1 ((biprod.snd (X := S₁.X₃) (Y := S₂.X₃)).hom.hom z)
            refine ⟨(biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₁ +
                (biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₂, ?_⟩
            rw [map_add]
            have h1 := congrArg (fun φ : S₁.X₂ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom u₁) (biprod.inl_map S₁.g S₂.g)
            have h2 := congrArg (fun φ : S₂.X₂ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom u₂) (biprod.inr_map S₁.g S₂.g)
            change (biprod.map S₁.g S₂.g).hom.hom ((biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₁) =
              (biprod.inl (X := S₁.X₃) (Y := S₂.X₃)).hom.hom (S₁.g.hom.hom u₁) at h1
            change (biprod.map S₁.g S₂.g).hom.hom ((biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₂) =
              (biprod.inr (X := S₁.X₃) (Y := S₂.X₃)).hom.hom (S₂.g.hom.hom u₂) at h2
            rw [h1, h2, hu₁, hu₂]
            exact congrArg (fun φ : S₁.X₃ ⊞ S₂.X₃ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom z)
              (biprod.total (X := S₁.X₃) (Y := S₂.X₃))
          · intro w hw
            have h1 := congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₁.X₃ => φ.hom.hom w) (biprod.map_fst S₁.g S₂.g)
            have h2 := congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₂.X₃ => φ.hom.hom w) (biprod.map_snd S₁.g S₂.g)
            change (biprod.fst (X := S₁.X₃) (Y := S₂.X₃)).hom.hom ((biprod.map S₁.g S₂.g).hom.hom w) =
              S₁.g.hom.hom ((biprod.fst (X := S₁.X₂) (Y := S₂.X₂)).hom.hom w) at h1
            change (biprod.snd (X := S₁.X₃) (Y := S₂.X₃)).hom.hom ((biprod.map S₁.g S₂.g).hom.hom w) =
              S₂.g.hom.hom ((biprod.snd (X := S₁.X₂) (Y := S₂.X₂)).hom.hom w) at h2
            rw [hw, map_zero] at h1 h2
            obtain ⟨a₁, ha₁⟩ := hs1.2.2 _ h1.symm
            obtain ⟨a₂, ha₂⟩ := hs2.2.2 _ h2.symm
            refine ⟨(biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₁ +
                (biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₂, ?_⟩
            rw [map_add]
            have hf1 := congrArg (fun φ : S₁.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom a₁) (biprod.inl_map S₁.f S₂.f)
            have hf2 := congrArg (fun φ : S₂.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom a₂) (biprod.inr_map S₁.f S₂.f)
            change (biprod.map S₁.f S₂.f).hom.hom ((biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₁) =
              (biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom (S₁.f.hom.hom a₁) at hf1
            change (biprod.map S₁.f S₂.f).hom.hom ((biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₂) =
              (biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom (S₂.f.hom.hom a₂) at hf2
            rw [hf1, hf2, ha₁, ha₂]
            exact congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom w)
              (biprod.total (X := S₁.X₂) (Y := S₂.X₂))
        have hIsoB : ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) hBip0 ≅ SB :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e3 (by simp [SB]) (by simp [SB])
        have hOrth1 : 𝒳.positiveExtRightOrthogonal.{u + 1} (S₁.X₁ ⊞ S₂.X₁) :=
          𝒳.positiveExtRightOrthogonal.prop_X₂_of_shortExact
            (ShortComplex.Splitting.shortExact
              (ShortComplex.Splitting.ofHasBinaryBiproduct S₁.X₁ S₂.X₁)) hS₁1 hS₂1
        exact ⟨SB, ShortComplex.shortExact_of_iso hIsoB hBipSE, rfl, biprod_mem_inAdd hS₁2 hS₂2, hOrth1⟩
    obtain ⟨SB, hSB, hSB3, hSB2, hSB1⟩ := hBipSum m Cs hCs_approx
    let SM : ShortComplex (RightMod Λ) :=
      ShortComplex.mk SB.f (SB.g ≫ eqToHom hSB3 ≫ eM.inv)
        (by rw [← Category.assoc, ← Category.assoc, SB.zero, Limits.zero_comp, Limits.zero_comp])
    have hIsoM : SB ≅ SM := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hSB3 ≪≫ eM.symm)
      (by simp [SM]) (by simp [SM])
    exact ⟨SM, ShortComplex.shortExact_of_iso hIsoM hSB, rfl, hSB2, hSB1⟩
  -- Step 3: Induction on `ℓ`: every `M` with `annPowRadProp Λᵐᵒᵖ ℓ M` has a special right
  -- `𝒳`-approximation `0 → Y → U → M → 0` with `HasModFiltration T ℓ U`!
  have hInd_ann : ∀ (ℓ : ℕ) (M : RightMod Λ), annPowRadProp Λᵐᵒᵖ ℓ M →
      ∃ (S : ShortComplex (RightMod Λ)), S.ShortExact ∧ S.X₃ = M ∧ HasModFiltration T ℓ S.X₂ ∧
        𝒳.positiveExtRightOrthogonal.{u + 1} S.X₁ := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro M hM
      have hM0 : IsZero M := by
        rw [IsZero.iff_id_eq_zero]; ext x
        have h1 : (1 : Λᵐᵒᵖ) ∈ (Ring.jacobson Λᵐᵒᵖ) ^ 0 := by
          rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
        have hx := hM 1 h1 x
        rwa [one_smul] at hx
      have h0eq : ∀ x : (0 : RightMod Λ).obj, x = 0 := fun x =>
        congrArg (fun φ : (0 : RightMod Λ) ⟶ 0 => φ.hom.hom x) ((isZero_zero _).eq_of_src (𝟙 0) 0)
      let eZ : (0 : RightMod Λ) ≅ M := (isZero_zero _).iso hM0
      let S0 : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 : (0 : RightMod Λ) ⟶ 0) (by simp)
      have hS0 : S0.ShortExact := by
        rw [shortExact_iff_fg]
        exact ⟨fun a b _ => (h0eq a).trans (h0eq b).symm,
               fun z => ⟨0, (h0eq _).trans (h0eq z).symm⟩,
               fun w _ => ⟨0, (h0eq _).trans (h0eq w).symm⟩⟩
      let SM : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 ≫ eZ.hom) (by simp)
      have hIso : S0 ≅ SM := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eZ (by simp [S0, SM]) (by simp [S0, SM])
      exact ⟨SM, ShortComplex.shortExact_of_iso hIso hS0, rfl, isZero_zero _,
        𝒳.positiveExtRightOrthogonal.prop_of_isZero (isZero_zero _)⟩
    | succ ℓ ih =>
      intro M hM
      -- `0 → radObj M → M → topObj M → 0`, with `annPowRadProp Λᵐᵒᵖ ℓ (radObj M)` and `topObj M` semisimple!
      have hRadAnn : annPowRadProp Λᵐᵒᵖ ℓ (radObj M) := by
        intro a ha ⟨x, hx⟩
        apply Subtype.ext
        change a • x = 0
        -- `x ∈ J • ⊤`, so `a • x ∈ J^ℓ • (J • ⊤) = J^(ℓ+1) • ⊤`!
        have hx' : x ∈ Ring.jacobson Λᵐᵒᵖ • (⊤ : Submodule Λᵐᵒᵖ M.obj) := hx
        refine Submodule.smul_induction_on hx' ?_ ?_
        · intro r hr m _
          have har : a * r ∈ (Ring.jacobson Λᵐᵒᵖ) ^ (ℓ + 1) := by
            rw [Submodule.pow_succ]
            exact Ideal.mul_mem_mul ha hr
          rw [← mul_smul]
          exact hM (a * r) har m
        · intro y₁ y₂ h₁ h₂
          rw [smul_add, h₁, h₂, add_zero]
      obtain ⟨SA, hSA, hSA3, hSA_filt, hSA_orth⟩ := ih (radObj M) hRadAnn
      obtain ⟨SC, hSC, hSC3, hSC_add, hSC_orth⟩ := hSS_approx (topObj M) (isSemisimple_top M)
      have hUA_mem : 𝒳 SA.X₂ := mem_of_hasModFiltration hRes.1 hT_mem hSA_filt
      have hUC_mem : 𝒳 SC.X₂ := by
        obtain ⟨n, ⟨rC⟩⟩ := hSC_add
        have hPow : ∀ k : ℕ, 𝒳 (finPower T k) := by
          intro k; induction k with
          | zero => exact 𝒳.prop_of_isZero (isZero_zero _)
          | succ k ihk =>
            exact 𝒳.prop_X₂_of_shortExact
              (ShortComplex.Splitting.shortExact
                (ShortComplex.Splitting.ofHasBinaryBiproduct (finPower T k) T)) ihk hT_mem
        exact 𝒳.prop_of_retract rC (hPow n)
      obtain ⟨SU, SB, hSU, hSU1, hSU3, hSB, hSB2, hSB3, hSB_orth⟩ :=
        special_approx_horseshoe hRes (radShortComplex_shortExact M)
          hSA hSC hSA3 hSC3 hUA_mem hUC_mem hSA_orth hSC_orth
      refine ⟨SB, hSB, hSB3, ?_, hSB_orth⟩
      rw [hSB2]
      exact ⟨SU, hSU, hSU1.symm ▸ hSA_filt, rfl, hSU3.symm ▸ hSC_add⟩
  -- Step 4: Take `d := max (loewyLength Λᵐᵒᵖ) 1`!
  let d : ℕ := max (loewyLength Λᵐᵒᵖ) 1
  have hd_ge : 1 ≤ d := le_max_right _ _
  have hd_ann : ∀ M : RightMod Λ, annPowRadProp Λᵐᵒᵖ d M := fun M a ha x => by
    have hpow : (Ring.jacobson Λᵐᵒᵖ) ^ d = 0 := by
      have hle : loewyLength Λᵐᵒᵖ ≤ d := le_max_left _ _
      have hsub : (Ring.jacobson Λᵐᵒᵖ) ^ d ≤ (Ring.jacobson Λᵐᵒᵖ) ^ (loewyLength Λᵐᵒᵖ) :=
        Ideal.pow_le_pow_right hle
      rw [jacobson_pow_loewyLength_eq_zero Λᵐᵒᵖ] at hsub
      exact le_bot_iff.mp hsub
    rw [hpow, Ideal.zero_eq_bot, Submodule.mem_bot] at ha
    rw [ha, zero_smul]
  refine ⟨T, d, hT_mem, hd_ge, fun X hX => ?_⟩
  obtain ⟨SX, hSX, hSX3, hSX_filt, hSX_orth⟩ := hInd_ann d X (hd_ann X)
  have hOrth1 : 𝒳.extRightOrthogonal.{u + 1} 1 SX.X₁ := by
    rw [𝒳.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]; exact hSX_orth
  obtain ⟨s, hs⟩ := lift_of_extRightOrthogonal_one hOrth1 hSX rfl hX (eqToHom hSX3.symm)
  let rX : Retract X SX.X₂ :=
    { i := s
      r := SX.g ≫ eqToHom hSX3
      retract := by rw [← Category.assoc, hs, eqToHom_trans, eqToHom_refl] }
  exact ⟨SX.X₂, ⟨rX⟩, hSX_filt⟩

/-- **Corollary**: every contravariantly finite resolving subcategory `𝒳 ⊆ RightMod Λ` is
functorially finite and hence its full subcategory is a dualizing `k`-variety! -/
theorem isFunctoriallyFinite_of_resolving_contravariantlyFinite (k : Type u) [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hContra : Statement.IsContravariantlyFinite 𝒳) :
    Statement.IsFunctoriallyFinite 𝒳 := by
  obtain ⟨T, d, hT, _, hFilt⟩ := exists_filtration_of_simple_approx k hRes
    (fun S _ => hContra S)
  have hFF_filt := isFunctoriallyFinite_hasModFiltration k T d
  exact ⟨hContra, isCovariantlyFinite_of_retract_dense
    (fun Y hY => mem_of_hasModFiltration hRes.1 hT hY)
    (fun X hX => let ⟨Y, hR, hF⟩ := hFilt X hX; ⟨Y, hF, hR⟩) hFF_filt.2⟩

/-- Every contravariantly finite resolving subcategory `𝒳 ⊆ RightMod Λ` is a dualizing
`k`-variety. -/
theorem isDualizingVariety_of_resolving_contravariantlyFinite [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hContra : Statement.IsContravariantlyFinite 𝒳) :
    letI := linearFullSubcategoryRightMod (k := k) 𝒳
    IsDualizingVariety k 𝒳.FullSubcategory :=
  isDualizingVariety_of_functoriallyFinite hRes.1
    (isFunctoriallyFinite_of_resolving_contravariantlyFinite k hRes hContra)

/-- **Theorem 2.4 (`Statement.DualizingCharacterizations`)** over every field `k`. -/
theorem dualizingCharacterizations : Statement.DualizingCharacterizations.{u, v} := by
  intro k _ C _ _ _ _ _ _ _ _ E P hGen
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
  -- Core cycle: `c1 → c5 → c6 → c4 → c5' → c2 → c1`, plus `c5 ↔ c3`!
  -- 1. `c1 → c5`
  have h15 : IsDualizingVariety k C → Statement.IsContravariantlyFinite 𝒳 := fun hDual => by
    have hDual𝒳 : IsDualizingVariety k 𝒳.FullSubcategory :=
      (isDualizingVariety_iff_of_linearEquiv (k := k) eqv).mp hDual
    have hΛ_mem : 𝒳 (FGModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ) :=
      hRes.2.1 _ (fgModuleCat_projective_of_module_projective _)
    exact isContravariantlyFinite_of_isDualizingVariety (k := k) hΛ_mem hDual𝒳
  -- 2. `c5 → c6`
  have h56 : Statement.IsContravariantlyFinite 𝒳 →
      (∀ S : RightMod (End P), Simple S → ∃ (U : RightMod (End P)) (f : U ⟶ S),
        Statement.IsRightApproximation 𝒳 f) := fun hContra S _ => hContra S
  -- 3. `c6 → c4`
  have h64 : (∀ S : RightMod (End P), Simple S → ∃ (U : RightMod (End P)) (f : U ⟶ S),
        Statement.IsRightApproximation 𝒳 f) →
      (∃ (T : C) (d : ℕ), 1 ≤ d ∧ ∀ X : C, ∃ Y : C, Nonempty (Retract X Y) ∧
        HasAdmissibleFiltration E T d Y) := fun hSimple => by
    obtain ⟨Tmod, d, hTmod, hd, hFilt⟩ := exists_filtration_of_simple_approx k hRes hSimple
    let T : C := eqv.inverse.obj ⟨Tmod, hTmod⟩
    have hET : eqv.functor.obj T ≅ ⟨Tmod, hTmod⟩ := eqv.counitIso.app ⟨Tmod, hTmod⟩
    -- Transport `HasModFiltration Tmod k Z` to `HasAdmissibleFiltration E T k (eqv.inverse.obj ⟨Z, _⟩)`!
    have hTransFilt : ∀ (m : ℕ) (Z : RightMod (End P)) (hZ : 𝒳 Z),
        HasModFiltration Tmod m Z → HasAdmissibleFiltration E T m (eqv.inverse.obj ⟨Z, hZ⟩) := by
      intro m
      induction m with
      | zero =>
        intro Z hZ hZero
        exact eqv.inverse.map_isZero (show IsZero (⟨Z, hZ⟩ : 𝒳.FullSubcategory) from by
          rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext
          exact (IsZero.iff_id_eq_zero Z).mp hZero)
      | succ m ihm =>
        rintro Z hZ ⟨S, hS, h1, rfl, h3⟩
        have hX1 : 𝒳 S.X₁ := mem_of_hasModFiltration hRes.1 hTmod h1
        have hX3 : 𝒳 S.X₃ := by
          obtain ⟨n, ⟨r3⟩⟩ := h3
          have hPow : ∀ t, 𝒳 (finPower Tmod t) := by
            intro t; induction t with
            | zero => exact 𝒳.prop_of_isZero (isZero_zero _)
            | succ t iht =>
              exact 𝒳.prop_X₂_of_shortExact
                (ShortComplex.Splitting.shortExact
                  (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) iht hTmod
          exact 𝒳.prop_of_retract r3 (hPow n)
        let Ssub : ShortComplex 𝒳.FullSubcategory :=
          ShortComplex.mk (ObjectProperty.homMk S.f : (⟨S.X₁, hX1⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₂, hZ⟩)
            (ObjectProperty.homMk S.g : (⟨S.X₂, hZ⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hX3⟩)
            (by apply ObjectProperty.hom_ext; exact S.zero)
        let SC : ShortComplex C := Ssub.map eqv.inverse
        have hSC_conf : E.Conflation SC := by
          rw [hMor.2]
          have hIso : ((SC.map eqv.functor).map 𝒳.ι) ≅ S :=
            ShortComplex.isoMk
              (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₁, hX1⟩))
              (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₂, hZ⟩))
              (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₃, hX3⟩))
              (by
                have hn := congrArg (fun τ => τ.hom)
                  (eqv.counitIso.hom.naturality (ObjectProperty.homMk S.f :
                    (⟨S.X₁, hX1⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₂, hZ⟩))
                exact hn.symm)
              (by
                have hn := congrArg (fun τ => τ.hom)
                  (eqv.counitIso.hom.naturality (ObjectProperty.homMk S.g :
                    (⟨S.X₂, hZ⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hX3⟩))
                exact hn.symm)
          exact ShortComplex.shortExact_of_iso hIso.symm hS
        have hInAddT : InAdd T (eqv.inverse.obj ⟨S.X₃, hX3⟩) := by
          obtain ⟨n, ⟨r3⟩⟩ := h3
          have hPowIso : ∀ t : ℕ, ∃ (hPt : 𝒳 (finPower Tmod t)),
              Nonempty (eqv.inverse.obj ⟨finPower Tmod t, hPt⟩ ≅ finPower T t) := by
            intro t
            induction t with
            | zero =>
              refine ⟨𝒳.prop_of_isZero (isZero_zero _),
                ⟨(eqv.inverse.map_isZero (show IsZero (⟨0, _⟩ : 𝒳.FullSubcategory) from by
                  rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext; simp)).iso (isZero_zero C)⟩⟩
            | succ t iht =>
              obtain ⟨hPt, ⟨ePt⟩⟩ := iht
              have hSucc : 𝒳 (finPower Tmod t ⊞ Tmod) :=
                𝒳.prop_X₂_of_shortExact
                  (ShortComplex.Splitting.shortExact
                    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPt hTmod
              let eBipSub : (⟨finPower Tmod t ⊞ Tmod, hSucc⟩ : 𝒳.FullSubcategory) ≅
                  ⟨finPower Tmod t, hPt⟩ ⊞ ⟨Tmod, hTmod⟩ :=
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
              let eInvBip : eqv.inverse.obj (⟨finPower Tmod t, hPt⟩ ⊞ ⟨Tmod, hTmod⟩) ≅
                  eqv.inverse.obj ⟨finPower Tmod t, hPt⟩ ⊞ eqv.inverse.obj ⟨Tmod, hTmod⟩ :=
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
              exact ⟨hSucc, ⟨eqv.inverse.mapIso eBipSub ≪≫ eInvBip ≪≫ biprod.mapIso ePt (Iso.refl T)⟩⟩
          obtain ⟨hPn, ⟨ePn⟩⟩ := hPowIso n
          let r3C : Retract (eqv.inverse.obj ⟨S.X₃, hX3⟩) (finPower T n) :=
            { i := eqv.inverse.map (ObjectProperty.homMk r3.i :
                  (⟨S.X₃, hX3⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Tmod n, hPn⟩) ≫ ePn.hom
              r := ePn.inv ≫ eqv.inverse.map (ObjectProperty.homMk r3.r :
                  (⟨finPower Tmod n, hPn⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hX3⟩)
              retract := by
                rw [Category.assoc, Iso.hom_inv_id_assoc, ← eqv.inverse.map_comp]
                have h1 : (ObjectProperty.homMk r3.i :
                    (⟨S.X₃, hX3⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Tmod n, hPn⟩) ≫
                    ObjectProperty.homMk r3.r = 𝟙 _ := by
                  apply ObjectProperty.hom_ext; exact r3.retract
                rw [h1, eqv.inverse.map_id] }
          exact ⟨n, ⟨r3C⟩⟩
        exact ⟨eqv.inverse.obj ⟨S.X₁, hX1⟩, eqv.inverse.obj ⟨S.X₃, hX3⟩,
          SC.f, SC.g, SC.zero, hSC_conf, ihm S.X₁ hX1 h1, hInAddT⟩
    refine ⟨T, d, hd, fun X => ?_⟩
    obtain ⟨Ymod, ⟨rY⟩, hYfilt⟩ := hFilt ((moritaFunctor k P).obj X) (moritaFunctor_mem_moritaImage P X)
    have hYmem : 𝒳 Ymod := mem_of_hasModFiltration hRes.1 hTmod hYfilt
    let Y : C := eqv.inverse.obj ⟨Ymod, hYmem⟩
    let rXY : Retract X Y :=
      { i := (eqv.unitIso.app X).hom ≫ eqv.inverse.map (ObjectProperty.homMk rY.i :
            eqv.functor.obj X ⟶ ⟨Ymod, hYmem⟩)
        r := eqv.inverse.map (ObjectProperty.homMk rY.r :
            ⟨Ymod, hYmem⟩ ⟶ eqv.functor.obj X) ≫ (eqv.unitIso.app X).inv
        retract := by
          rw [Category.assoc, ← Category.assoc (eqv.inverse.map _), ← eqv.inverse.map_comp]
          have h1 : (ObjectProperty.homMk rY.i : eqv.functor.obj X ⟶ ⟨Ymod, hYmem⟩) ≫
              ObjectProperty.homMk rY.r = 𝟙 _ := by
            apply ObjectProperty.hom_ext; exact rY.retract
          rw [h1, eqv.inverse.map_id, Category.id_comp, Iso.hom_inv_id] }
    exact ⟨Y, ⟨rXY⟩, hTransFilt d Ymod hYmem hYfilt⟩
  -- 4. `c4 → c5'`
  have h45' : (∃ (T : C) (d : ℕ), 1 ≤ d ∧ ∀ X : C, ∃ Y : C, Nonempty (Retract X Y) ∧
        HasAdmissibleFiltration E T d Y) → Statement.IsFunctoriallyFinite 𝒳 := by
    rintro ⟨T, d, _, hFilt⟩
    let Tmod : RightMod (End P) := (moritaFunctor k P).obj T
    have hTmod : 𝒳 Tmod := moritaFunctor_mem_moritaImage P T
    have hInAddMap : ∀ {Z : C}, InAdd T Z → InAdd Tmod ((moritaFunctor k P).obj Z) := by
      have hPowIso : ∀ n : ℕ, Nonempty ((moritaFunctor k P).obj (finPower T n) ≅ finPower Tmod n) := by
        intro n
        induction n with
        | zero => exact ⟨((moritaFunctor k P).map_isZero (isZero_zero C)).iso (isZero_zero _)⟩
        | succ n ih =>
          obtain ⟨eN⟩ := ih
          let eBip : (moritaFunctor k P).obj (finPower T n ⊞ T) ≅
              (moritaFunctor k P).obj (finPower T n) ⊞ Tmod :=
            { hom := biprod.lift ((moritaFunctor k P).map biprod.fst) ((moritaFunctor k P).map biprod.snd)
              inv := biprod.desc ((moritaFunctor k P).map biprod.inl) ((moritaFunctor k P).map biprod.inr)
              hom_inv_id := by
                rw [biprod.lift_desc, ← (moritaFunctor k P).map_comp, ← (moritaFunctor k P).map_comp,
                  ← (moritaFunctor k P).map_add, biprod.total, (moritaFunctor k P).map_id]
              inv_hom_id := by
                apply biprod.hom_ext'
                · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
                  · rw [Category.assoc, biprod.lift_fst, ← (moritaFunctor k P).map_comp, biprod.inl_fst,
                      (moritaFunctor k P).map_id, Category.comp_id, biprod.inl_fst]
                  · rw [Category.assoc, biprod.lift_snd, ← (moritaFunctor k P).map_comp, biprod.inl_snd,
                      (moritaFunctor k P).map_zero, Category.comp_id, biprod.inl_snd]
                · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
                  · rw [Category.assoc, biprod.lift_fst, ← (moritaFunctor k P).map_comp, biprod.inr_fst,
                      (moritaFunctor k P).map_zero, Category.comp_id, biprod.inr_fst]
                  · rw [Category.assoc, biprod.lift_snd, ← (moritaFunctor k P).map_comp, biprod.inr_snd,
                      (moritaFunctor k P).map_id, Category.comp_id, biprod.inr_snd] }
          exact ⟨eBip ≪≫ biprod.mapIso eN (Iso.refl Tmod)⟩
      rintro Z ⟨n, ⟨r⟩⟩
      obtain ⟨ePow⟩ := hPowIso n
      let rZ : Retract ((moritaFunctor k P).obj Z) (finPower Tmod n) :=
        { i := (moritaFunctor k P).map r.i ≫ ePow.hom
          r := ePow.inv ≫ (moritaFunctor k P).map r.r
          retract := by
            rw [Category.assoc, Iso.hom_inv_id_assoc, ← (moritaFunctor k P).map_comp,
              r.retract, (moritaFunctor k P).map_id] }
      exact ⟨n, ⟨rZ⟩⟩
    have hFiltMap : ∀ {m : ℕ} {Y : C}, HasAdmissibleFiltration E T m Y →
        HasModFiltration Tmod m ((moritaFunctor k P).obj Y) := by
      intro m
      induction m with
      | zero => intro Y hY; exact (moritaFunctor k P).map_isZero hY
      | succ m ihm =>
        rintro Y ⟨Y', Q, i, p, hip, hConf, hY', hQ⟩
        exact ⟨(ShortComplex.mk i p hip).map (moritaFunctor k P),
          moritaFunctor_exact (k := k) E hGen.1 _ hConf, ihm hY', rfl, hInAddMap hQ⟩
    have hRetDense : ∀ M : RightMod (End P), 𝒳 M →
        ∃ Ymod : RightMod (End P), HasModFiltration Tmod d Ymod ∧ Nonempty (Retract M Ymod) := by
      intro M hM
      obtain ⟨X, ⟨eX⟩⟩ := (moritaImage_iff (k := k) P M).mp hM
      obtain ⟨Y, ⟨rXY⟩, hY⟩ := hFilt X
      let rM : Retract M ((moritaFunctor k P).obj Y) :=
        { i := eX.hom ≫ (moritaFunctor k P).map rXY.i
          r := (moritaFunctor k P).map rXY.r ≫ eX.inv
          retract := by
            rw [Category.assoc, ← Category.assoc ((moritaFunctor k P).map rXY.i),
              ← (moritaFunctor k P).map_comp, rXY.retract, (moritaFunctor k P).map_id,
              Category.id_comp, Iso.hom_inv_id] }
      exact ⟨(moritaFunctor k P).obj Y, hFiltMap hY, ⟨rM⟩⟩
    have hFF_filt := isFunctoriallyFinite_hasModFiltration k Tmod d
    exact ⟨isContravariantlyFinite_of_retract_dense (fun Y hY => mem_of_hasModFiltration hRes.1 hTmod hY)
        hRetDense hFF_filt.1,
      isCovariantlyFinite_of_retract_dense (fun Y hY => mem_of_hasModFiltration hRes.1 hTmod hY)
        hRetDense hFF_filt.2⟩
  -- 5. `c5' → c2`
  have h5'2 : Statement.IsFunctoriallyFinite 𝒳 →
      ∃ (Γ : Type u) (_ : Ring Γ) (_ : Algebra k Γ) (_ : Module.Finite k Γ)
        (𝒞 : ObjectProperty (RightMod Γ)),
        IsExtensionSummandClosed 𝒞 ∧ Statement.IsFunctoriallyFinite 𝒞 ∧
          HasExactLinearEquiv k E Γ 𝒞 := fun hFF =>
    ⟨End P, inferInstance, inferInstance, inferInstance, 𝒳, hRes.1, hFF,
      hasExactLinearEquiv_moritaImage (k := k) E hGen⟩
  -- 6. `c2 → c1`
  have h21 : (∃ (Γ : Type u) (_ : Ring Γ) (_ : Algebra k Γ) (_ : Module.Finite k Γ)
        (𝒞 : ObjectProperty (RightMod Γ)),
        IsExtensionSummandClosed 𝒞 ∧ Statement.IsFunctoriallyFinite 𝒞 ∧
          HasExactLinearEquiv k E Γ 𝒞) → IsDualizingVariety k C := by
    rintro ⟨Γ, _, _, _, 𝒞, h𝒞, hFF, eqvC, hAddC, hLinC, _⟩
    have : Module.Finite k Γᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Γ))
    let : IsNoetherianRing Γᵐᵒᵖ := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    let : Linear k 𝒞.FullSubcategory := linearFullSubcategoryRightMod (k := k) 𝒞
    have : eqvC.functor.Additive := hAddC
    have : eqvC.functor.Linear k :=
      { map_smul := fun {X Y} f c => by
          apply ObjectProperty.hom_ext; apply FGModuleCat.hom_ext
          exact congrArg ModuleCat.Hom.hom (hLinC c f) }
    have hDual𝒞 : IsDualizingVariety k 𝒞.FullSubcategory :=
      isDualizingVariety_of_functoriallyFinite (k := k) h𝒞 hFF
    exact (isDualizingVariety_iff_of_linearEquiv (k := k) eqvC).mpr hDual𝒞
  -- 7. `c5 → c3`
  have h53 : Statement.IsContravariantlyFinite 𝒳 → HasWeakKernels C ∧ E.EnoughInjectives := by
    intro hContra
    constructor
    · -- Weak kernels in `C` from weak kernels in `𝒳`
      refine hasWeakKernels_iff.mpr fun {X Y} f => ?_
      obtain ⟨U, a, hU, ha⟩ := hContra (kernel ((moritaFunctor k P).map f))
      let W : C := eqv.inverse.obj ⟨U, hU⟩
      let eW : eqv.functor.obj W ≅ ⟨U, hU⟩ := eqv.counitIso.app ⟨U, hU⟩
      let w : W ⟶ X := eqv.fullyFaithfulFunctor.preimage
        (eW.hom ≫ ObjectProperty.homMk (a ≫ kernel.ι ((moritaFunctor k P).map f)))
      have hw_map : eqv.functor.map w =
          eW.hom ≫ ObjectProperty.homMk (a ≫ kernel.ι ((moritaFunctor k P).map f)) :=
        eqv.fullyFaithfulFunctor.map_preimage _
      refine ⟨W, w, ?_, fun {Z} g hg => ?_⟩
      · apply eqv.fullyFaithfulFunctor.map_injective
        rw [eqv.functor.map_comp, eqv.functor.map_zero, hw_map]
        apply ObjectProperty.hom_ext
        change eW.hom.hom ≫ (a ≫ kernel.ι ((moritaFunctor k P).map f)) ≫
          (moritaFunctor k P).map f = 0
        rw [Category.assoc, kernel.condition, Limits.comp_zero, Limits.comp_zero]
      · have hgf0 : (moritaFunctor k P).map g ≫ (moritaFunctor k P).map f = 0 := by
          rw [← (moritaFunctor k P).map_comp, hg, (moritaFunctor k P).map_zero]
        obtain ⟨h, hh⟩ := ha ((moritaFunctor k P).obj Z) (moritaFunctor_mem_moritaImage P Z)
          (kernel.lift ((moritaFunctor k P).map f) ((moritaFunctor k P).map g) hgf0)
        let hC : Z ⟶ W := eqv.fullyFaithfulFunctor.preimage
          ((ObjectProperty.homMk h : eqv.functor.obj Z ⟶ ⟨U, hU⟩) ≫ eW.inv)
        refine ⟨hC, eqv.fullyFaithfulFunctor.map_injective ?_⟩
        rw [eqv.functor.map_comp, eqv.fullyFaithfulFunctor.map_preimage, hw_map,
          Category.assoc, Iso.inv_hom_id_assoc]
        apply ObjectProperty.hom_ext
        change h ≫ (a ≫ kernel.ι ((moritaFunctor k P).map f)) = (moritaFunctor k P).map g
        rw [← Category.assoc, hh, kernel.lift_ι]
    · -- Enough injectives in `(C, E)` from `enoughInjectives_of_contravariantlyFinite`!
      intro X
      obtain ⟨Jmod, S, hS, hS1, hS2, hJinj, hS3⟩ :=
        enoughInjectives_of_contravariantlyFinite k hRes.1 hContra
          ((moritaFunctor k P).obj X) (moritaFunctor_mem_moritaImage P X)
      have hJmem : 𝒳 Jmod := hJinj.1
      let J : C := eqv.inverse.obj ⟨Jmod, hJmem⟩
      let Z : C := eqv.inverse.obj ⟨S.X₃, hS3⟩
      have hJ_E : E.IsInjective J := by
        refine (isInjective_iff_of_exactEquiv eqv hMor.2 J).mpr ?_
        have hIso : ((eqv.functor.obj J).obj) ≅ Jmod :=
          𝒳.ι.mapIso (eqv.counitIso.app ⟨Jmod, hJmem⟩)
        exact isSubcatInjective_closedUnderIso.of_iso hIso.symm hJinj
      let fSub : eqv.functor.obj X ⟶ eqv.functor.obj J :=
        ObjectProperty.homMk (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
          (eqv.counitIso.app ⟨Jmod, hJmem⟩).inv
      let gSub : eqv.functor.obj J ⟶ eqv.functor.obj Z :=
        (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom ≫
          ObjectProperty.homMk (eqToHom hS2.symm ≫ S.g) ≫
          (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv
      let iC : X ⟶ J := eqv.fullyFaithfulFunctor.preimage fSub
      let pC : J ⟶ Z := eqv.fullyFaithfulFunctor.preimage gSub
      have hip : iC ≫ pC = 0 := eqv.fullyFaithfulFunctor.map_injective (by
        rw [eqv.functor.map_comp, eqv.functor.map_zero,
          eqv.fullyFaithfulFunctor.map_preimage, eqv.fullyFaithfulFunctor.map_preimage]
        apply ObjectProperty.hom_ext
        dsimp only [fSub, gSub]
        change ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
            (eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom) ≫
          ((eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫
            (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) = 0
        have hinv : (eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom ≫
            (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom = 𝟙 Jmod :=
          congrArg (fun τ : (⟨Jmod, hJmem⟩ : 𝒳.FullSubcategory) ⟶ ⟨Jmod, hJmem⟩ => τ.hom)
            (Iso.inv_hom_id (eqv.counitIso.app ⟨Jmod, hJmem⟩))
        have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
            ((eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom ≫ (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom) ≫
            (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom = 0 := by
          rw [hinv, Category.id_comp]
          simp [Category.assoc, S.zero_assoc]
        simpa only [Category.assoc] using hcomp)
      have hConf : E.Conflation (ShortComplex.mk iC pC hip) := by
        rw [hMor.2]
        let eS : ((ShortComplex.mk iC pC hip).map eqv.functor).map 𝒳.ι ≅ S :=
          ShortComplex.isoMk
            (eqToIso hS1.symm)
            (𝒳.ι.mapIso (eqv.counitIso.app ⟨Jmod, hJmem⟩) ≪≫ eqToIso hS2.symm)
            (𝒳.ι.mapIso (eqv.counitIso.app ⟨S.X₃, hS3⟩))
            (by
              change eqToHom hS1.symm ≫ S.f =
                (eqv.functor.map iC).hom ≫
                  (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫ eqToHom hS2.symm
              rw [eqv.fullyFaithfulFunctor.map_preimage]
              change eqToHom hS1.symm ≫ S.f =
                ((eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                  (eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom) ≫
                (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫ eqToHom hS2.symm
              have hinv : (eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom ≫
                  (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom = 𝟙 Jmod :=
                congrArg (fun τ : (⟨Jmod, hJmem⟩ : 𝒳.FullSubcategory) ⟶ ⟨Jmod, hJmem⟩ => τ.hom)
                  (Iso.inv_hom_id (eqv.counitIso.app ⟨Jmod, hJmem⟩))
              have hcomp : (eqToHom hS1.symm ≫ S.f ≫ eqToHom hS2) ≫
                  ((eqv.counitIso.app ⟨Jmod, hJmem⟩).inv.hom ≫ (eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom) ≫
                  eqToHom hS2.symm = eqToHom hS1.symm ≫ S.f := by
                rw [hinv, Category.id_comp]
                simp [Category.assoc]
              simpa only [Category.assoc] using hcomp.symm)
            (by
              change ((eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
                (eqv.functor.map pC).hom ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
              rw [eqv.fullyFaithfulFunctor.map_preimage]
              change ((eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫ eqToHom hS2.symm) ≫ S.g =
                ((eqv.counitIso.app ⟨Jmod, hJmem⟩).hom.hom ≫
                  (eqToHom hS2.symm ≫ S.g) ≫ (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom) ≫
                (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom
              have hinv : (eqv.counitIso.app ⟨S.X₃, hS3⟩).inv.hom ≫
                  (eqv.counitIso.app ⟨S.X₃, hS3⟩).hom.hom = 𝟙 S.X₃ :=
                congrArg (fun τ : (⟨S.X₃, hS3⟩ : 𝒳.FullSubcategory) ⟶ ⟨S.X₃, hS3⟩ => τ.hom)
                  (Iso.inv_hom_id (eqv.counitIso.app ⟨S.X₃, hS3⟩))
              rw [Category.assoc, Category.assoc, Category.assoc, hinv, Category.comp_id])
        exact ShortComplex.shortExact_of_iso eS.symm hS
      exact ⟨J, iC, hJ_E, ⟨Z, pC, hip, hConf⟩⟩
  -- 8. `c3 → c5`
  have h35 : HasWeakKernels C ∧ E.EnoughInjectives → Statement.IsContravariantlyFinite 𝒳 := by
    rintro ⟨hWK, hInj⟩
    have hWK𝒳 : HasWeakKernels 𝒳.FullSubcategory := hasWeakKernels_iff.mpr fun {X Y} f => by
      obtain ⟨W, w, hw0, hw⟩ := (hasWeakKernels_iff.mp hWK) (eqv.inverse.map f)
      refine ⟨eqv.functor.obj W, eqv.functor.map w ≫ (eqv.counitIso.app X).hom, ?_, fun {Z} g hg => ?_⟩
      · have hnat : eqv.functor.map (eqv.inverse.map f) ≫ (eqv.counitIso.app Y).hom =
            (eqv.counitIso.app X).hom ≫ f := eqv.counit.naturality f
        rw [Category.assoc, ← hnat, ← Category.assoc, ← eqv.functor.map_comp,
          hw0, eqv.functor.map_zero, Limits.zero_comp]
      · have hgf0 : eqv.inverse.map g ≫ eqv.inverse.map f = 0 := by
          rw [← eqv.inverse.map_comp, hg, eqv.inverse.map_zero]
        obtain ⟨h, hh⟩ := hw (eqv.inverse.map g) hgf0
        have hnat : eqv.functor.map (eqv.inverse.map g) ≫ (eqv.counitIso.app X).hom =
            (eqv.counitIso.app Z).hom ≫ g := eqv.counit.naturality g
        refine ⟨(eqv.counitIso.app Z).inv ≫ eqv.functor.map h, ?_⟩
        rw [Category.assoc, ← Category.assoc (eqv.functor.map h), ← eqv.functor.map_comp, hh,
          hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hInj𝒳 : ∀ U : RightMod (End P), 𝒳 U → ∃ (E' : RightMod (End P))
        (S : ShortComplex (RightMod (End P))),
        S.ShortExact ∧ S.X₁ = U ∧ S.X₂ = E' ∧ IsSubcatInjective 𝒳 E' ∧ 𝒳 S.X₃ := by
      intro U hU
      let X : C := eqv.inverse.obj ⟨U, hU⟩
      obtain ⟨J, i, hJ, ⟨Z, p, hip, hConf⟩⟩ := hInj X
      have hS := hMor.2 _ |>.mp hConf
      have hJ_sub : IsSubcatInjective 𝒳 ((eqv.functor.obj J).obj) :=
        (isInjective_iff_of_exactEquiv eqv hMor.2 J).mp hJ
      let eU : (eqv.functor.obj X).obj ≅ U := 𝒳.ι.mapIso (eqv.counitIso.app ⟨U, hU⟩)
      let S : ShortComplex (RightMod (End P)) :=
        ShortComplex.mk (eU.inv ≫ (eqv.functor.map i).hom) (eqv.functor.map p).hom (by
          rw [Category.assoc]
          have h0 : (eqv.functor.map i).hom ≫ (eqv.functor.map p).hom = 0 := by
            change ((eqv.functor.map i ≫ eqv.functor.map p)).hom = 0
            rw [← eqv.functor.map_comp, hip, eqv.functor.map_zero]; rfl
          rw [h0, Limits.comp_zero])
      have hIsoS : ((ShortComplex.mk i p hip).map eqv.functor).map 𝒳.ι ≅ S :=
        ShortComplex.isoMk eU (Iso.refl _) (Iso.refl _) (by simp [S]) (by simp [S])
      exact ⟨(eqv.functor.obj J).obj, S, ShortComplex.shortExact_of_iso hIsoS hS, rfl, rfl, hJ_sub, (eqv.functor.obj Z).property⟩
    exact isContravariantlyFinite_of_hasWeakKernels_enoughInjectives k hRes hWK𝒳 hInj𝒳
  -- Assemble all six biconditionals from the closed cycle `c1 → c5 → c6 → c4 → c5' → c2 → c1` + `c5 ↔ c3`!
  have h5'5 : Statement.IsFunctoriallyFinite 𝒳 → Statement.IsContravariantlyFinite 𝒳 := fun h => h.1
  refine ⟨⟨fun h => h5'2 (h45' (h64 (h56 (h15 h)))), h21⟩,
          ⟨fun h => h53 (h15 (h21 h)), fun h => h5'2 (h45' (h64 (h56 (h35 h))))⟩,
          ⟨fun h => h64 (h56 (h35 h)), fun h => h53 (h5'5 (h45' h))⟩,
          ⟨fun h => h5'5 (h45' h), fun h => h64 (h56 h)⟩,
          ⟨fun h => h45' (h64 (h56 h)), h5'5⟩,
          ⟨fun h => h56 (h5'5 h), fun h => h45' (h64 h)⟩⟩

/-- **Theorem 2.4 ("moreover")**, module-side filtration witness: for any complete family of
pairwise non-isomorphic simple right `Λ`-modules `S : Fin r → RightMod Λ` and any minimal right
`𝒳`-approximations `a j : Xj j ⟶ S j`, every `X ∈ 𝒳` is a direct summand of a module admitting a
`HasModFiltration (⨁ Xj) (loewyLength Λᵐᵒᵖ)`. -/
theorem exists_filtration_of_minimal_simple_family (k : Type u) [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [Module.Finite k Λ] [IsNoetherianRing Λᵐᵒᵖ]
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    {r : ℕ} (S : Fin r → RightMod Λ)
    (hS_cover : ∀ M : RightMod Λ, Simple M → ∃ j : Fin r, Nonempty (M ≅ S j))
    (Xj : Fin r → RightMod Λ) (fj : ∀ j : Fin r, Xj j ⟶ S j)
    (hApprox : ∀ j : Fin r, Statement.IsRightApproximation 𝒳 (fj j))
    (hMin : ∀ j : Fin r, TauCeti.IsRightMinimal (fj j)) :
    have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
    𝒳 (⨁ Xj) ∧
    ∀ X : RightMod Λ, 𝒳 X →
      ∃ Y : RightMod Λ, Nonempty (Retract X Y) ∧ HasModFiltration (⨁ Xj) (loewyLength Λᵐᵒᵖ) Y := by
  let : HasExt.{u + 1} (RightMod Λ) := HasExt.standard (RightMod Λ)
  have : IsArtinianRing Λᵐᵒᵖ := isArtinian_of_tower k inferInstance
  have : 𝒳.IsARResolving := isARResolving_of_isResolving hRes
  have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
  have : 𝒳.ContainsZero := hRes.1.2.1
  have : 𝒳.IsClosedUnderExtensions := hRes.1.2.2.1
  have : 𝒳.IsStableUnderRetracts := hRes.1.2.2.2
  have : 𝒳.IsClosedUnderBinaryProducts :=
    ((TauCeti.ExactStructure.isExtensionClosed_abelian_iff 𝒳).mpr hRes.1.2.2.1).isClosedUnderBinaryProducts
  have hSpec : ∀ j : Fin r, 𝒳 (Xj j) ∧ (ShortComplex.kernelSequence (fj j)).ShortExact ∧
      𝒳.positiveExtRightOrthogonal.{u + 1} (kernel (fj j)) := fun j => by
    have ha := (isRightApproximation_iff_tauCeti 𝒳 (fj j)).mp (hApprox j)
    obtain ⟨hK, hO⟩ := ha.shortExact_kernel_and_positiveExtRightOrthogonal (hMin j)
    exact ⟨ha.prop, hK, hO⟩
  let T : RightMod Λ := ⨁ Xj
  have hT_mem : 𝒳 T := by
    have hAux : ∀ (m : ℕ) (F : Fin m → RightMod Λ), (∀ i, 𝒳 (F i)) → 𝒳 (⨁ F) := by
      intro m
      induction m with
      | zero =>
        intro F _
        have hZ : IsZero (⨁ F) := by
          rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
        exact 𝒳.prop_of_isZero hZ
      | succ m ih =>
        intro F hF
        let F' : Fin m → RightMod Λ := fun i => F i.castSucc
        have hPrev := ih F' (fun i => hF i.castSucc)
        let e : (⨁ F') ⊞ F (Fin.last m) ≅ ⨁ F :=
          { hom := biprod.desc
              (biproduct.desc fun i => biproduct.ι F i.castSucc)
              (biproduct.ι F (Fin.last m))
            inv := biproduct.desc (Fin.lastCases biprod.inr (fun i => biproduct.ι F' i ≫ biprod.inl))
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
              · rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, biproduct.ι_desc,
                  Category.comp_id] }
        exact 𝒳.prop_of_iso e (𝒳.prop_X₂_of_shortExact
          (ShortComplex.Splitting.shortExact
            (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPrev (hF (Fin.last m)))
    exact hAux r Xj (fun j => (hSpec j).1)
  have hXj_inAdd : ∀ j : Fin r, InAdd T (Xj j) := fun j =>
    let rj : Retract (Xj j) (finPower T 1) :=
      { i := biproduct.ι Xj j ≫ (biprod.inr : T ⟶ (0 : RightMod Λ) ⊞ T)
        r := (biprod.snd : (0 : RightMod Λ) ⊞ T ⟶ T) ≫ biproduct.π Xj j
        retract := by
          change biproduct.ι Xj j ≫ (biprod.inr : T ⟶ (0 : RightMod Λ) ⊞ T) ≫
            (biprod.snd : (0 : RightMod Λ) ⊞ T ⟶ T) ≫ biproduct.π Xj j = 𝟙 (Xj j)
          rw [biprod.inr_snd_assoc, biproduct.ι_π_self] }
    ⟨1, ⟨rj⟩⟩
  have hSS_approx : ∀ M : RightMod Λ, IsSemisimpleModule Λᵐᵒᵖ M.obj →
      ∃ (Sc : ShortComplex (RightMod Λ)), Sc.ShortExact ∧ Sc.X₃ = M ∧ InAdd T Sc.X₂ ∧
        𝒳.positiveExtRightOrthogonal.{u + 1} Sc.X₁ := by
    intro M hM
    obtain ⟨m, Cs, hCs_loc, ⟨eM⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct M
    have hCs_approx : ∀ a : Fin m, ∃ (Sa : ShortComplex (RightMod Λ)),
        Sa.ShortExact ∧ Sa.X₃ = Cs a ∧ InAdd T Sa.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} Sa.X₁ := fun a => by
      have : IsLocalRing (End (Cs a)) := hCs_loc a
      have hInd : CategoryTheory.Indecomposable (Cs a) := TauCeti.indecomposable_of_isLocalRing_end
      have hRet : Retract (Cs a) M :=
        { i := biproduct.ι Cs a ≫ eM.inv
          r := eM.hom ≫ biproduct.π Cs a
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
      have : Mono hRet.i := ⟨fun g₁ g₂ hg => by
        have := congrArg (· ≫ hRet.r) hg
        simpa only [Category.assoc, hRet.retract, Category.comp_id] using this⟩
      have hInj : Function.Injective hRet.i.hom.hom := FGModuleCat.injective_of_mono hRet.i
      have hSubSS : IsSemisimpleModule Λᵐᵒᵖ (LinearMap.range hRet.i.hom.hom) := inferInstance
      let eR : (Cs a).obj ≃ₗ[Λᵐᵒᵖ] LinearMap.range hRet.i.hom.hom :=
        LinearEquiv.ofInjective hRet.i.hom.hom hInj
      have hCa_ss : IsSemisimpleModule Λᵐᵒᵖ (Cs a).obj := IsSemisimpleModule.congr eR
      have hCa_simp : Simple (Cs a) := by
        refine ⟨fun {Z} f _ => ⟨fun hf_iso hf0 => ?_, fun hf0 => ?_⟩⟩
        · have : IsZero Z := by
            rw [IsZero.iff_id_eq_zero]
            apply (cancel_mono f).mp; rw [hf0, Limits.comp_zero, Limits.zero_comp]
          exact hInd.1 (this.of_iso (asIso f).symm)
        · obtain ⟨ret, hret⟩ := exists_leftInverse_of_injective_semisimple f.hom.hom
            (FGModuleCat.injective_of_mono f)
          let retHom : Cs a ⟶ Z := FGModuleCat.ofHom ret
          have hsec : f ≫ retHom = 𝟙 Z := by ext x; exact LinearMap.congr_fun hret x
          have hCS := TauCeti.cokernelSequence_shortExact f
          let spl := ShortComplex.Splitting.ofExactOfRetraction _ hCS.exact retHom hsec hCS.epi_g
          let r0 : Cs a ⟶ Z := spl.r
          let s0 : cokernel f ⟶ Cs a := spl.s
          let eBip : Cs a ≅ Z ⊞ cokernel f :=
            { hom := biprod.lift r0 (cokernel.π f)
              inv := biprod.desc f s0
              hom_inv_id := by rw [biprod.lift_desc]; exact spl.id
              inv_hom_id := by
                apply biprod.hom_ext'
                · apply biprod.hom_ext
                  · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                      biprod.inl_fst]; exact spl.f_r
                  · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                      biprod.inl_snd]; exact cokernel.condition f
                · apply biprod.hom_ext
                  · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, Category.comp_id,
                      biprod.inr_fst]; exact spl.s_r
                  · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, Category.comp_id,
                      biprod.inr_snd]; exact spl.s_g }
          rcases hInd.2 Z (cokernel f) eBip with hZ0 | hC0
          · exfalso; exact hf0 (hZ0.eq_of_src f 0)
          · have : Epi f := ⟨fun {W} g₁ g₂ hg => by
              have hsub : f ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, hg, sub_self]
              have hdesc := cokernel.π_desc f (g₁ - g₂) hsub
              rw [hC0.eq_of_tgt (cokernel.π f) 0, Limits.zero_comp] at hdesc
              exact sub_eq_zero.mp hdesc.symm⟩
            exact isIso_of_mono_of_epi f
      obtain ⟨j, ⟨eCS⟩⟩ := hS_cover (Cs a) hCa_simp
      let Sa : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (kernel.ι (fj j)) (fj j ≫ eCS.inv)
          (by rw [← Category.assoc, kernel.condition, Limits.zero_comp])
      have hIsoS : ShortComplex.kernelSequence (fj j) ≅ Sa :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eCS.symm
          (by simp [Sa, ShortComplex.kernelSequence]) (by simp [Sa, ShortComplex.kernelSequence])
      exact ⟨Sa, ShortComplex.shortExact_of_iso hIsoS (hSpec j).2.1, rfl, hXj_inAdd j, (hSpec j).2.2⟩
    have hBipSum : ∀ (n : ℕ) (Fs : Fin n → RightMod Λ),
        (∀ a : Fin n, ∃ (Sa : ShortComplex (RightMod Λ)),
          Sa.ShortExact ∧ Sa.X₃ = Fs a ∧ InAdd T Sa.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} Sa.X₁) →
        ∃ (SB : ShortComplex (RightMod Λ)),
          SB.ShortExact ∧ SB.X₃ = (⨁ Fs) ∧ InAdd T SB.X₂ ∧ 𝒳.positiveExtRightOrthogonal.{u + 1} SB.X₁ := by
      intro n
      induction n with
      | zero =>
        intro Fs _
        have hZ : IsZero (⨁ Fs) := by
          rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext'; intro i; exact i.elim0
        have h0eq : ∀ x : (0 : RightMod Λ).obj, x = 0 := fun x =>
          congrArg (fun φ : (0 : RightMod Λ) ⟶ 0 => φ.hom.hom x) ((isZero_zero _).eq_of_src (𝟙 0) 0)
        let S0 : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 : (0 : RightMod Λ) ⟶ 0) (by simp)
        have hS0 : S0.ShortExact := by
          rw [shortExact_iff_fg]
          exact ⟨fun a b _ => (h0eq a).trans (h0eq b).symm,
                 fun z => ⟨0, (h0eq _).trans (h0eq z).symm⟩,
                 fun w _ => ⟨0, (h0eq _).trans (h0eq w).symm⟩⟩
        let eZ : (0 : RightMod Λ) ≅ ⨁ Fs := (isZero_zero _).iso hZ
        let SZ : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 ≫ eZ.hom) (by simp)
        have hIsoZ : S0 ≅ SZ := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eZ (by simp [S0, SZ]) (by simp [S0, SZ])
        exact ⟨SZ, ShortComplex.shortExact_of_iso hIsoZ hS0, rfl, finPower_mem_inAdd T 0,
          𝒳.positiveExtRightOrthogonal.prop_of_isZero (isZero_zero _)⟩
      | succ n ih =>
        intro Fs hFs
        let Fs' : Fin n → RightMod Λ := fun i => Fs i.castSucc
        obtain ⟨S₁, hS₁, hS₁3, hS₁2, hS₁1⟩ := ih Fs' (fun a => hFs a.castSucc)
        obtain ⟨S₂, hS₂, hS₂3, hS₂2, hS₂1⟩ := hFs (Fin.last n)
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
        let e3 : S₁.X₃ ⊞ S₂.X₃ ≅ ⨁ Fs :=
          biprod.mapIso (eqToIso hS₁3) (eqToIso hS₂3) ≪≫ e
        have hBip0 : biprod.map S₁.f S₂.f ≫ biprod.map S₁.g S₂.g = 0 := by
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, biprod.inl_map, S₁.zero_assoc, Limits.zero_comp, Limits.comp_zero]
          · rw [biprod.inr_map_assoc, biprod.inr_map, S₂.zero_assoc, Limits.zero_comp, Limits.comp_zero]
        let SB : ShortComplex (RightMod Λ) :=
          ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g ≫ e3.hom) (by
            rw [← Category.assoc, hBip0, Limits.zero_comp])
        have hBipSE : (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) hBip0).ShortExact := by
          rw [shortExact_iff_fg]
          have hs1 := (shortExact_iff_fg S₁).mp hS₁
          have hs2 := (shortExact_iff_fg S₂).mp hS₂
          refine ⟨?_, ?_, ?_⟩
          · intro x y h
            have h1 := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₂ => φ.hom.hom (x - y))
              (biprod.map_fst S₁.f S₂.f)
            have h2 := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₂.X₂ => φ.hom.hom (x - y))
              (biprod.map_snd S₁.f S₂.f)
            have hsub : (biprod.map S₁.f S₂.f).hom.hom (x - y) = 0 := by rw [map_sub, h, sub_self]
            change (biprod.fst (X := S₁.X₂) (Y := S₂.X₂)).hom.hom ((biprod.map S₁.f S₂.f).hom.hom (x - y)) =
              S₁.f.hom.hom ((biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) at h1
            change (biprod.snd (X := S₁.X₂) (Y := S₂.X₂)).hom.hom ((biprod.map S₁.f S₂.f).hom.hom (x - y)) =
              S₂.f.hom.hom ((biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) at h2
            rw [hsub, map_zero] at h1 h2
            have hx1 : (biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y) = 0 :=
              hs1.1 (h1.symm.trans (map_zero _).symm)
            have hx2 : (biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y) = 0 :=
              hs2.1 (h2.symm.trans (map_zero _).symm)
            have htot := congrArg (fun φ : S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁ => φ.hom.hom (x - y))
              (biprod.total (X := S₁.X₁) (Y := S₂.X₁))
            change (biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom
                ((biprod.fst (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) +
              (biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom
                ((biprod.snd (X := S₁.X₁) (Y := S₂.X₁)).hom.hom (x - y)) = x - y at htot
            rw [hx1, hx2, map_zero, map_zero, add_zero] at htot
            exact sub_eq_zero.mp htot.symm
          · intro z
            obtain ⟨u₁, hu₁⟩ := hs1.2.1 ((biprod.fst (X := S₁.X₃) (Y := S₂.X₃)).hom.hom z)
            obtain ⟨u₂, hu₂⟩ := hs2.2.1 ((biprod.snd (X := S₁.X₃) (Y := S₂.X₃)).hom.hom z)
            refine ⟨(biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₁ +
                (biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₂, ?_⟩
            rw [map_add]
            have h1 := congrArg (fun φ : S₁.X₂ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom u₁) (biprod.inl_map S₁.g S₂.g)
            have h2 := congrArg (fun φ : S₂.X₂ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom u₂) (biprod.inr_map S₁.g S₂.g)
            change (biprod.map S₁.g S₂.g).hom.hom ((biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₁) =
              (biprod.inl (X := S₁.X₃) (Y := S₂.X₃)).hom.hom (S₁.g.hom.hom u₁) at h1
            change (biprod.map S₁.g S₂.g).hom.hom ((biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom u₂) =
              (biprod.inr (X := S₁.X₃) (Y := S₂.X₃)).hom.hom (S₂.g.hom.hom u₂) at h2
            rw [h1, h2, hu₁, hu₂]
            exact congrArg (fun φ : S₁.X₃ ⊞ S₂.X₃ ⟶ S₁.X₃ ⊞ S₂.X₃ => φ.hom.hom z)
              (biprod.total (X := S₁.X₃) (Y := S₂.X₃))
          · intro w hw
            have h1 := congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₁.X₃ => φ.hom.hom w) (biprod.map_fst S₁.g S₂.g)
            have h2 := congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₂.X₃ => φ.hom.hom w) (biprod.map_snd S₁.g S₂.g)
            change (biprod.fst (X := S₁.X₃) (Y := S₂.X₃)).hom.hom ((biprod.map S₁.g S₂.g).hom.hom w) =
              S₁.g.hom.hom ((biprod.fst (X := S₁.X₂) (Y := S₂.X₂)).hom.hom w) at h1
            change (biprod.snd (X := S₁.X₃) (Y := S₂.X₃)).hom.hom ((biprod.map S₁.g S₂.g).hom.hom w) =
              S₂.g.hom.hom ((biprod.snd (X := S₁.X₂) (Y := S₂.X₂)).hom.hom w) at h2
            rw [hw, map_zero] at h1 h2
            obtain ⟨a₁, ha₁⟩ := hs1.2.2 _ h1.symm
            obtain ⟨a₂, ha₂⟩ := hs2.2.2 _ h2.symm
            refine ⟨(biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₁ +
                (biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₂, ?_⟩
            rw [map_add]
            have hf1 := congrArg (fun φ : S₁.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom a₁) (biprod.inl_map S₁.f S₂.f)
            have hf2 := congrArg (fun φ : S₂.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom a₂) (biprod.inr_map S₁.f S₂.f)
            change (biprod.map S₁.f S₂.f).hom.hom ((biprod.inl (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₁) =
              (biprod.inl (X := S₁.X₂) (Y := S₂.X₂)).hom.hom (S₁.f.hom.hom a₁) at hf1
            change (biprod.map S₁.f S₂.f).hom.hom ((biprod.inr (X := S₁.X₁) (Y := S₂.X₁)).hom.hom a₂) =
              (biprod.inr (X := S₁.X₂) (Y := S₂.X₂)).hom.hom (S₂.f.hom.hom a₂) at hf2
            rw [hf1, hf2, ha₁, ha₂]
            exact congrArg (fun φ : S₁.X₂ ⊞ S₂.X₂ ⟶ S₁.X₂ ⊞ S₂.X₂ => φ.hom.hom w)
              (biprod.total (X := S₁.X₂) (Y := S₂.X₂))
        have hIsoB : ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) hBip0 ≅ SB :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e3 (by simp [SB]) (by simp [SB])
        have hOrth1 : 𝒳.positiveExtRightOrthogonal.{u + 1} (S₁.X₁ ⊞ S₂.X₁) :=
          𝒳.positiveExtRightOrthogonal.prop_X₂_of_shortExact
            (ShortComplex.Splitting.shortExact
              (ShortComplex.Splitting.ofHasBinaryBiproduct S₁.X₁ S₂.X₁)) hS₁1 hS₂1
        exact ⟨SB, ShortComplex.shortExact_of_iso hIsoB hBipSE, rfl, biprod_mem_inAdd hS₁2 hS₂2, hOrth1⟩
    obtain ⟨SB, hSB, hSB3, hSB2, hSB1⟩ := hBipSum m Cs hCs_approx
    let SM : ShortComplex (RightMod Λ) :=
      ShortComplex.mk SB.f (SB.g ≫ eqToHom hSB3 ≫ eM.inv)
        (by rw [← Category.assoc, ← Category.assoc, SB.zero, Limits.zero_comp, Limits.zero_comp])
    have hIsoM : SB ≅ SM := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hSB3 ≪≫ eM.symm)
      (by simp [SM]) (by simp [SM])
    exact ⟨SM, ShortComplex.shortExact_of_iso hIsoM hSB, rfl, hSB2, hSB1⟩
  have hInd_ann : ∀ (ℓ : ℕ) (M : RightMod Λ), annPowRadProp Λᵐᵒᵖ ℓ M →
      ∃ (Sc : ShortComplex (RightMod Λ)), Sc.ShortExact ∧ Sc.X₃ = M ∧ HasModFiltration T ℓ Sc.X₂ ∧
        𝒳.positiveExtRightOrthogonal.{u + 1} Sc.X₁ := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro M hM
      have hM0 : IsZero M := by
        rw [IsZero.iff_id_eq_zero]; ext x
        have h1 : (1 : Λᵐᵒᵖ) ∈ (Ring.jacobson Λᵐᵒᵖ) ^ 0 := by
          rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
        have hx := hM 1 h1 x
        rwa [one_smul] at hx
      have h0eq : ∀ x : (0 : RightMod Λ).obj, x = 0 := fun x =>
        congrArg (fun φ : (0 : RightMod Λ) ⟶ 0 => φ.hom.hom x) ((isZero_zero _).eq_of_src (𝟙 0) 0)
      let eZ : (0 : RightMod Λ) ≅ M := (isZero_zero _).iso hM0
      let S0 : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 : (0 : RightMod Λ) ⟶ 0) (by simp)
      have hS0 : S0.ShortExact := by
        rw [shortExact_iff_fg]
        exact ⟨fun a b _ => (h0eq a).trans (h0eq b).symm,
               fun z => ⟨0, (h0eq _).trans (h0eq z).symm⟩,
               fun w _ => ⟨0, (h0eq _).trans (h0eq w).symm⟩⟩
      let SM : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) (0 ≫ eZ.hom) (by simp)
      have hIso : S0 ≅ SM := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eZ (by simp [S0, SM]) (by simp [S0, SM])
      exact ⟨SM, ShortComplex.shortExact_of_iso hIso hS0, rfl, isZero_zero _,
        𝒳.positiveExtRightOrthogonal.prop_of_isZero (isZero_zero _)⟩
    | succ ℓ ih =>
      intro M hM
      have hRadAnn : annPowRadProp Λᵐᵒᵖ ℓ (radObj M) := by
        intro a ha ⟨x, hx⟩
        apply Subtype.ext
        change a • x = 0
        have hx' : x ∈ Ring.jacobson Λᵐᵒᵖ • (⊤ : Submodule Λᵐᵒᵖ M.obj) := hx
        refine Submodule.smul_induction_on hx' ?_ ?_
        · intro r hr m _
          have har : a * r ∈ (Ring.jacobson Λᵐᵒᵖ) ^ (ℓ + 1) := by
            rw [Submodule.pow_succ]
            exact Ideal.mul_mem_mul ha hr
          rw [← mul_smul]
          exact hM (a * r) har m
        · intro y₁ y₂ h₁ h₂
          rw [smul_add, h₁, h₂, add_zero]
      obtain ⟨SA, hSA, hSA3, hSA_filt, hSA_orth⟩ := ih (radObj M) hRadAnn
      obtain ⟨SC, hSC, hSC3, hSC_add, hSC_orth⟩ := hSS_approx (topObj M) (isSemisimple_top M)
      have hUA_mem : 𝒳 SA.X₂ := mem_of_hasModFiltration hRes.1 hT_mem hSA_filt
      have hUC_mem : 𝒳 SC.X₂ := by
        obtain ⟨n, ⟨rC⟩⟩ := hSC_add
        have hPow : ∀ t : ℕ, 𝒳 (finPower T t) := by
          intro t; induction t with
          | zero => exact 𝒳.prop_of_isZero (isZero_zero _)
          | succ t iht =>
            exact 𝒳.prop_X₂_of_shortExact
              (ShortComplex.Splitting.shortExact
                (ShortComplex.Splitting.ofHasBinaryBiproduct (finPower T t) T)) iht hT_mem
        exact 𝒳.prop_of_retract rC (hPow n)
      obtain ⟨SU, SB, hSU, hSU1, hSU3, hSB, hSB2, hSB3, hSB_orth⟩ :=
        special_approx_horseshoe hRes (radShortComplex_shortExact M)
          hSA hSC hSA3 hSC3 hUA_mem hUC_mem hSA_orth hSC_orth
      refine ⟨SB, hSB, hSB3, ?_, hSB_orth⟩
      rw [hSB2]
      exact ⟨SU, hSU, hSU1.symm ▸ hSA_filt, rfl, hSU3.symm ▸ hSC_add⟩
  have hd_ann : ∀ M : RightMod Λ, annPowRadProp Λᵐᵒᵖ (loewyLength Λᵐᵒᵖ) M := fun M a ha x => by
    rw [jacobson_pow_loewyLength_eq_zero Λᵐᵒᵖ, Ideal.zero_eq_bot, Submodule.mem_bot] at ha
    rw [ha, zero_smul]
  refine ⟨hT_mem, fun X hX => ?_⟩
  obtain ⟨SX, hSX, hSX3, hSX_filt, hSX_orth⟩ := hInd_ann (loewyLength Λᵐᵒᵖ) X (hd_ann X)
  have hOrth1 : 𝒳.extRightOrthogonal.{u + 1} 1 SX.X₁ := by
    rw [𝒳.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]; exact hSX_orth
  obtain ⟨s, hs⟩ := lift_of_extRightOrthogonal_one hOrth1 hSX rfl hX (eqToHom hSX3.symm)
  let rX : Retract X SX.X₂ :=
    { i := s
      r := SX.g ≫ eqToHom hSX3
      retract := by rw [← Category.assoc, hs, eqToHom_trans, eqToHom_refl] }
  exact ⟨SX.X₂, ⟨rX⟩, hSX_filt⟩

/-- **Theorem 2.4 ("moreover")**: When `ℰ` is nonzero and satisfies the equivalent conditions of
Theorem 2.4, for any complete pairwise non-isomorphic family of simple right `(End P)`-modules
`S : Fin |End P| → RightMod (End P)` (one per isomorphism class), there exist minimal right
`MoritaImage P`-approximations `Xj j → S j` and an object `T : C` with
`(moritaFunctor k P).obj T ≅ ⨁ Xj` such that every `X : C` is a direct summand of an object
admitting an admissible `T`-filtration of exact length `d = loewyLength (End P)ᵐᵒᵖ ≥ 1`. -/
theorem dualizingCharacterizations_moreover
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [EssentiallySmall.{u} C] [IsIdempotentComplete C] [Linear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (E : Statement.ExactStructure C) (P : C)
    (hGen : IsProjectiveGenerator E P)
    (hNonzero : ∃ X : C, ¬ IsZero X)
    (hDual : IsDualizingVariety k C) :
    have : Module.Finite k (End P) := module_finite_end_cat P
    have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
    letI : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
    letI : IsArtinianRing (End P)ᵐᵒᵖ := isArtinian_of_tower k inferInstance
    let r := Nat.card (SimpleClasses (End P))
    1 ≤ loewyLength (End P)ᵐᵒᵖ ∧
    ∃ (S : Fin r → RightMod (End P)),
      (∀ j, Simple (S j)) ∧
      (∀ {i j}, i ≠ j → IsEmpty (S i ≅ S j)) ∧
      (∀ M : RightMod (End P), Simple M → ∃ j, Nonempty (M ≅ S j)) ∧
      (∀ j, ∃ (X : RightMod (End P)) (f : X ⟶ S j),
        Statement.IsRightApproximation (MoritaImage P) f ∧ TauCeti.IsRightMinimal f) ∧
      ∀ (Xj : Fin r → RightMod (End P)) (fj : ∀ j, Xj j ⟶ S j),
        (∀ j, Statement.IsRightApproximation (MoritaImage P) (fj j)) →
        (∀ j, TauCeti.IsRightMinimal (fj j)) →
        ∃ T : C, Nonempty ((moritaFunctor k P).obj T ≅ ⨁ Xj) ∧
          ∀ X : C, ∃ Y : C, Nonempty (Retract X Y) ∧
            HasAdmissibleFiltration E T (loewyLength (End P)ᵐᵒᵖ) Y := by
  have : Module.Finite k (End P) := module_finite_end_cat P
  have : Module.Finite k (End P)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End P))
  let : IsNoetherianRing (End P)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End P)ᵐᵒᵖ
  have : IsArtinianRing (End P)ᵐᵒᵖ := isArtinian_of_tower k inferInstance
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
  -- 1. `loewyLength (End P)ᵐᵒᵖ ≥ 1` because `C` is nonzero (so `P` is nonzero, hence `1 ≠ 0` in `(End P)ᵐᵒᵖ`).
  have hd_ge : 1 ≤ loewyLength (End P)ᵐᵒᵖ := by
    by_contra hlt
    have h0 : loewyLength (End P)ᵐᵒᵖ = 0 := by omega
    have hpow := jacobson_pow_loewyLength_eq_zero (End P)ᵐᵒᵖ
    rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at hpow
    have h10 : (1 : (End P)ᵐᵒᵖ) = 0 := by
      have h1mem : (1 : (End P)ᵐᵒᵖ) ∈ (0 : Ideal (End P)ᵐᵒᵖ) := hpow ▸ Submodule.mem_top
      exact Ideal.mem_bot.mp h1mem
    have hP0 : IsZero P := (IsZero.iff_id_eq_zero P).mpr (congrArg (fun x : (End P)ᵐᵒᵖ => x.unop.asHom) h10)
    obtain ⟨X, hX⟩ := hNonzero
    obtain ⟨Q, p, ⟨n, ⟨rQ⟩⟩, K, i, hip, hConf⟩ := hGen.2 X
    have hPow0 : ∀ m : ℕ, IsZero (finPower P m) := by
      intro m; induction m with
      | zero => exact isZero_zero C
      | succ m ih =>
        rw [IsZero.iff_id_eq_zero]; apply biprod.hom_ext'
        · exact ih.eq_of_src _ _
        · exact hP0.eq_of_src _ _
    have hQ0 : IsZero Q := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 Q = rQ.i ≫ rQ.r := rQ.retract.symm
        _ = 0 := by rw [(hPow0 n).eq_of_tgt rQ.i 0, Limits.zero_comp]
    have : Epi p := ((exactStructureToTauCeti E).isKernelCokernelPair _ hConf).epi_g
    exact hX ((IsZero.iff_id_eq_zero X).mpr ((cancel_epi p).mp (by
      rw [Category.comp_id, Limits.comp_zero]; exact hQ0.eq_of_src _ _)))
  -- 2. Enumerate the finitely many distinct isomorphism classes of simple right `(End P)`-modules.
  obtain ⟨_, _, hFinS, _, _⟩ := morita_proj_simple_card_eq (k := k) E hGen
  have : Finite (SimpleClasses (End P)) := hFinS
  let : Fintype (SimpleClasses (End P)) := Fintype.ofFinite _
  let eFin : SimpleClasses (End P) ≃ Fin (Nat.card (SimpleClasses (End P))) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := SimpleClasses (End P))).symm
  let S : Fin (Nat.card (SimpleClasses (End P))) → RightMod (End P) :=
    fun j => (eFin.symm j).2.choose
  have hS_simp : ∀ j, Simple (S j) := fun j => (eFin.symm j).2.choose_spec.2
  have hS_cls : ∀ j, isoClassOf (S j) = (eFin.symm j).1 := fun j => (eFin.symm j).2.choose_spec.1
  have hS_neq : ∀ {i j}, i ≠ j → IsEmpty (S i ≅ S j) := fun {i j} hne =>
    ⟨fun e => hne (eFin.symm.injective (Subtype.ext ((hS_cls i).symm.trans
      ((isoClassOf_eq_iff.mpr ⟨e⟩).trans (hS_cls j)))))⟩
  have hS_cover : ∀ M : RightMod (End P), Simple M →
      ∃ j, Nonempty (M ≅ S j) := fun M hM => by
    let c : SimpleClasses (End P) := ⟨isoClassOf M, ⟨M, rfl, hM⟩⟩
    refine ⟨eFin c, ?_⟩
    have hc : (eFin.symm (eFin c)).1 = isoClassOf M := congrArg Subtype.val (eFin.symm_apply_apply c)
    exact isoClassOf_eq_iff.mp (hc.symm.trans (hS_cls (eFin c)).symm)
  have hCF : Statement.IsContravariantlyFinite 𝒳 := by
    have : eqv.functor.Linear k :=
      { map_smul := fun {X Y} f c => by
          apply ObjectProperty.hom_ext
          change (moritaFunctor k P).map (c • f) = c • (moritaFunctor k P).map f
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u; apply MoritaHom.ext
          change u.val ≫ (c • f) = (c • 𝟙 P) ≫ (u.val ≫ f)
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp] }
    have hDual𝒳 : IsDualizingVariety k 𝒳.FullSubcategory :=
      (isDualizingVariety_iff_of_linearEquiv (k := k) eqv).mp hDual
    have hΛ_mem : 𝒳 (FGModuleCat.of (End P)ᵐᵒᵖ (End P)ᵐᵒᵖ) :=
      hRes.2.1 _ (fgModuleCat_projective_of_module_projective _)
    exact isContravariantlyFinite_of_isDualizingVariety (k := k) hΛ_mem hDual𝒳
  have hMinExists : ∀ j, ∃ (X : RightMod (End P)) (f : X ⟶ S j),
      Statement.IsRightApproximation 𝒳 f ∧ TauCeti.IsRightMinimal f := fun j => by
    obtain ⟨U₀, f₀, hf₀⟩ := hCF (S j)
    obtain ⟨X, rX, _, ha, hmin⟩ := FGModuleCat.exists_isRightApproximation_isRightMinimal
      ((isRightApproximation_iff_tauCeti 𝒳 f₀).mp hf₀) (TauCeti.isFiniteLength_of_finite (End P)ᵐᵒᵖ U₀)
    exact ⟨X, rX.i ≫ f₀, (isRightApproximation_iff_tauCeti 𝒳 (rX.i ≫ f₀)).mpr ha, hmin⟩
  refine ⟨hd_ge, S, hS_simp, hS_neq, hS_cover, hMinExists, fun Xj fj hApprox hMin => ?_⟩
  obtain ⟨hTmod, hFilt⟩ := exists_filtration_of_minimal_simple_family k hRes S hS_cover Xj fj hApprox hMin
  let Tmod : RightMod (End P) := ⨁ Xj
  let T : C := eqv.inverse.obj ⟨Tmod, hTmod⟩
  have hET : (moritaFunctor k P).obj T ≅ Tmod :=
    𝒳.ι.mapIso (eqv.counitIso.app ⟨Tmod, hTmod⟩)
  have hTransFilt : ∀ (m : ℕ) (Z : RightMod (End P)) (hZ : 𝒳 Z),
      HasModFiltration Tmod m Z → HasAdmissibleFiltration E T m (eqv.inverse.obj ⟨Z, hZ⟩) := by
    intro m
    induction m with
    | zero =>
      intro Z hZ hZero
      exact eqv.inverse.map_isZero (show IsZero (⟨Z, hZ⟩ : 𝒳.FullSubcategory) from by
        rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext
        exact (IsZero.iff_id_eq_zero Z).mp hZero)
    | succ m ihm =>
      rintro Z hZ ⟨Sc, hSc, h1, rfl, h3⟩
      have hX1 : 𝒳 Sc.X₁ := mem_of_hasModFiltration hRes.1 hTmod h1
      have hX3 : 𝒳 Sc.X₃ := by
        obtain ⟨n, ⟨r3⟩⟩ := h3
        have hPow : ∀ t, 𝒳 (finPower Tmod t) := by
          intro t; induction t with
          | zero => exact 𝒳.prop_of_isZero (isZero_zero _)
          | succ t iht =>
            exact 𝒳.prop_X₂_of_shortExact
              (ShortComplex.Splitting.shortExact
                (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) iht hTmod
        exact 𝒳.prop_of_retract r3 (hPow n)
      let Ssub : ShortComplex 𝒳.FullSubcategory :=
        ShortComplex.mk (ObjectProperty.homMk Sc.f : (⟨Sc.X₁, hX1⟩ : 𝒳.FullSubcategory) ⟶ ⟨Sc.X₂, hZ⟩)
          (ObjectProperty.homMk Sc.g : (⟨Sc.X₂, hZ⟩ : 𝒳.FullSubcategory) ⟶ ⟨Sc.X₃, hX3⟩)
          (by apply ObjectProperty.hom_ext; exact Sc.zero)
      let SC : ShortComplex C := Ssub.map eqv.inverse
      have hSC_conf : E.Conflation SC := by
        rw [hMor.2]
        have hIso : ((SC.map eqv.functor).map 𝒳.ι) ≅ Sc :=
          ShortComplex.isoMk
            (𝒳.ι.mapIso (eqv.counitIso.app ⟨Sc.X₁, hX1⟩))
            (𝒳.ι.mapIso (eqv.counitIso.app ⟨Sc.X₂, hZ⟩))
            (𝒳.ι.mapIso (eqv.counitIso.app ⟨Sc.X₃, hX3⟩))
            (by
              have hn := congrArg (fun τ => τ.hom)
                (eqv.counitIso.hom.naturality (ObjectProperty.homMk Sc.f :
                  (⟨Sc.X₁, hX1⟩ : 𝒳.FullSubcategory) ⟶ ⟨Sc.X₂, hZ⟩))
              exact hn.symm)
            (by
              have hn := congrArg (fun τ => τ.hom)
                (eqv.counitIso.hom.naturality (ObjectProperty.homMk Sc.g :
                  (⟨Sc.X₂, hZ⟩ : 𝒳.FullSubcategory) ⟶ ⟨Sc.X₃, hX3⟩))
              exact hn.symm)
        exact ShortComplex.shortExact_of_iso hIso.symm hSc
      have hInAddT : InAdd T (eqv.inverse.obj ⟨Sc.X₃, hX3⟩) := by
        obtain ⟨n, ⟨r3⟩⟩ := h3
        have hPowIso : ∀ t : ℕ, ∃ (hPt : 𝒳 (finPower Tmod t)),
            Nonempty (eqv.inverse.obj ⟨finPower Tmod t, hPt⟩ ≅ finPower T t) := by
          intro t
          induction t with
          | zero =>
            refine ⟨𝒳.prop_of_isZero (isZero_zero _),
              ⟨(eqv.inverse.map_isZero (show IsZero (⟨0, _⟩ : 𝒳.FullSubcategory) from by
                rw [IsZero.iff_id_eq_zero]; apply ObjectProperty.hom_ext; simp)).iso (isZero_zero C)⟩⟩
          | succ t iht =>
            obtain ⟨hPt, ⟨ePt⟩⟩ := iht
            have hSucc : 𝒳 (finPower Tmod t ⊞ Tmod) :=
              𝒳.prop_X₂_of_shortExact
                (ShortComplex.Splitting.shortExact
                  (ShortComplex.Splitting.ofHasBinaryBiproduct _ _)) hPt hTmod
            let eBipSub : (⟨finPower Tmod t ⊞ Tmod, hSucc⟩ : 𝒳.FullSubcategory) ≅
                ⟨finPower Tmod t, hPt⟩ ⊞ ⟨Tmod, hTmod⟩ :=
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
            let eInvBip : eqv.inverse.obj (⟨finPower Tmod t, hPt⟩ ⊞ ⟨Tmod, hTmod⟩) ≅
                eqv.inverse.obj ⟨finPower Tmod t, hPt⟩ ⊞ eqv.inverse.obj ⟨Tmod, hTmod⟩ :=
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
            exact ⟨hSucc, ⟨eqv.inverse.mapIso eBipSub ≪≫ eInvBip ≪≫ biprod.mapIso ePt (Iso.refl T)⟩⟩
        obtain ⟨hPn, ⟨ePn⟩⟩ := hPowIso n
        let r3C : Retract (eqv.inverse.obj ⟨Sc.X₃, hX3⟩) (finPower T n) :=
          { i := eqv.inverse.map (ObjectProperty.homMk r3.i :
                (⟨Sc.X₃, hX3⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Tmod n, hPn⟩) ≫ ePn.hom
            r := ePn.inv ≫ eqv.inverse.map (ObjectProperty.homMk r3.r :
                (⟨finPower Tmod n, hPn⟩ : 𝒳.FullSubcategory) ⟶ ⟨Sc.X₃, hX3⟩)
            retract := by
              rw [Category.assoc, Iso.hom_inv_id_assoc, ← eqv.inverse.map_comp]
              have h1 : (ObjectProperty.homMk r3.i :
                  (⟨Sc.X₃, hX3⟩ : 𝒳.FullSubcategory) ⟶ ⟨finPower Tmod n, hPn⟩) ≫
                  ObjectProperty.homMk r3.r = 𝟙 _ := by
                apply ObjectProperty.hom_ext; exact r3.retract
              rw [h1, eqv.inverse.map_id] }
        exact ⟨n, ⟨r3C⟩⟩
      exact ⟨eqv.inverse.obj ⟨Sc.X₁, hX1⟩, eqv.inverse.obj ⟨Sc.X₃, hX3⟩,
        SC.f, SC.g, SC.zero, hSC_conf, ihm Sc.X₁ hX1 h1, hInAddT⟩
  refine ⟨T, ⟨hET⟩, fun X => ?_⟩
  obtain ⟨Ymod, ⟨rY⟩, hYfilt⟩ := hFilt ((moritaFunctor k P).obj X) (moritaFunctor_mem_moritaImage P X)
  have hYmem : 𝒳 Ymod := mem_of_hasModFiltration hRes.1 hTmod hYfilt
  let Y : C := eqv.inverse.obj ⟨Ymod, hYmem⟩
  let rXY : Retract X Y :=
    { i := (eqv.unitIso.app X).hom ≫ eqv.inverse.map (ObjectProperty.homMk rY.i :
          eqv.functor.obj X ⟶ ⟨Ymod, hYmem⟩)
      r := eqv.inverse.map (ObjectProperty.homMk rY.r :
          ⟨Ymod, hYmem⟩ ⟶ eqv.functor.obj X) ≫ (eqv.unitIso.app X).inv
      retract := by
        rw [Category.assoc, ← Category.assoc (eqv.inverse.map _), ← eqv.inverse.map_comp]
        have h1 : (ObjectProperty.homMk rY.i : eqv.functor.obj X ⟶ ⟨Ymod, hYmem⟩) ≫
            ObjectProperty.homMk rY.r = 𝟙 _ := by
          apply ObjectProperty.hom_ext; exact rY.retract
        rw [h1, eqv.inverse.map_id, Category.id_comp, Iso.hom_inv_id] }
  exact ⟨Y, ⟨rXY⟩, hTransFilt (loewyLength (End P)ᵐᵒᵖ) Ymod hYmem hYfilt⟩

end SimpleApproxAndTheorem24

end ExactCategoriesProjectiveInjective.Exact
