module

public import ExactCategoriesProjectiveInjective.Approximations.ExactApproximation
public import ExactCategoriesProjectiveInjective.Modules.DualityAndK0

/-!
# Lemma 4.3: Structure and natural splitting of exact functors into `ℐ(𝒳)`

This file formalizes the dual-Yoneda representation for exact `k`-linear functors on `RightMod Λ`
(where `Λ` is a split finite-dimensional `k`-algebra with split Wedderburn data `D : SplitData k Λ`):

1. **Exact vector-space dual-Yoneda (`exactHomYY_iso_dualHom`)**: for any `X ∈ 𝒳` and exact
   approximation package `E`, the exact functor `M ↦ (X ⟶ E.YY.obj M)` is naturally `k`-linearly
   isomorphic to `M ↦ ∀ j : Fin D.m, ((M ⟶ injEnv D j) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D j)))`.
2. **Exact module dual-Yoneda (`DualHomFunctor`)**: for any `U : RightMod Λ` and `j : Fin D.m`,
   `DualHomFunctor D j U : RightMod Λ ⥤ RightMod Λ` sends `M` to `((M ⟶ injEnv D j) →ₗ[k] U.obj)`
   (with pointwise right `Λ`-action on `U.obj`). It is an exact `k`-linear functor.
3. **Lemma 4.3(1) (`injFunctor_iso_biproduct_dualHom`)**: every exact `k`-linear functor
   `Θ : RightMod Λ ⥤ RightMod Λ` taking values in `IsSubcatInjective 𝒳` is naturally isomorphic
   to `⨁_{j : Fin D.m} DualHomFunctor D j (Θ.obj (simpleRight D j))`.
4. **Lemma 4.3(2) (`injFunctor_natRetraction`)**: if `η : Θ ⟶ Θ'` is a natural transformation
   from such `Θ` to a `k`-linear functor `Θ'` taking values in `𝒳` such that every
   `η.app (injEnv D j)` is an inflation in `𝒳` (monomorphism with cokernel in `𝒳`), then `η`
   admits a natural retraction `ρ : Θ' ⟶ Θ` with `η ≫ ρ = 𝟙 Θ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.ExactStructure
open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules ExactCategoriesProjectiveInjective.Approximations ExactCategoriesProjectiveInjective.Bimodule
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Reduction

universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-! ### 1. Exactness of `Hom(-, injEnv D j)` and the elementary 5-lemma in `RightMod Λ` -/

section HomInjEnvExact

/-- For any short exact sequence `0 → M₁ → M₂ → M₃ → 0` in `RightMod Λ` and any `j : Fin D.m`,
the contravariant `k`-linear Hom sequence
`0 → (M₃ ⟶ E(S_j)) → (M₂ ⟶ E(S_j)) → (M₁ ⟶ E(S_j)) → 0` is exact. -/
theorem hom_injEnv_exact (D : SplitData k Λ) (j : Fin D.m)
    (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact) :
    Function.Injective (fun f : S.X₃ ⟶ injEnv D j => S.g ≫ f) ∧
    Function.Surjective (fun f : S.X₂ ⟶ injEnv D j => S.f ≫ f) ∧
    ∀ f : S.X₂ ⟶ injEnv D j, S.f ≫ f = 0 → ∃ h : S.X₃ ⟶ injEnv D j, S.g ≫ h = f := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  refine ⟨fun f₁ f₂ hf => (cancel_epi S.g).mp hf, ?_, ?_⟩
  · intro u
    exact ⟨Injective.factorThru u S.f, Injective.comp_factorThru u S.f⟩
  · intro f hf
    exact ⟨hS.exact.desc f hf, hS.exact.g_desc f hf⟩

/-- Elementary 5-lemma (3-lemma) for short exact sequences of `k`-vector spaces. -/
theorem bijective_of_shortExact_vec {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃]
    (f₁ : V₁ →+ V₂) (g₁ : V₂ →+ V₃)
    (f₂ : W₁ →+ W₂) (g₂ : W₂ →+ W₃)
    (_hf₁ : Function.Injective f₁) (hg₁ : Function.Surjective g₁)
    (hex₁ : ∀ y, g₁ y = 0 → ∃ x, f₁ x = y) (hcomp₁ : ∀ x, g₁ (f₁ x) = 0)
    (hf₂ : Function.Injective f₂) (hex₂ : ∀ y, g₂ y = 0 → ∃ x, f₂ x = y)
    (α₁ : V₁ →+ W₁) (α₂ : V₂ →+ W₂) (α₃ : V₃ →+ W₃)
    (hcomm₁ : ∀ x, α₂ (f₁ x) = f₂ (α₁ x)) (hcomm₂ : ∀ y, α₃ (g₁ y) = g₂ (α₂ y))
    (h₁ : Function.Bijective α₁) (h₃ : Function.Bijective α₃) :
    Function.Bijective α₂ := by
  have _ := hcomp₁
  constructor
  · intro y₁ y₂ hEq
    suffices h0 : ∀ y, α₂ y = 0 → y = 0 by
      have := h0 (y₁ - y₂) (by rw [map_sub, hEq, sub_self])
      exact sub_eq_zero.mp this
    intro y hy
    have hg : α₃ (g₁ y) = 0 := by rw [hcomm₂, hy, map_zero]
    have hg0 : g₁ y = 0 := h₃.1 (hg.trans (map_zero α₃).symm)
    obtain ⟨x, rfl⟩ := hex₁ y hg0
    have hfx : f₂ (α₁ x) = 0 := by rw [← hcomm₁, hy]
    have hx1 : α₁ x = 0 := hf₂ (hfx.trans (map_zero f₂).symm)
    have hx0 : x = 0 := h₁.1 (hx1.trans (map_zero α₁).symm)
    rw [hx0, map_zero]
  · intro w₂
    obtain ⟨v₃, hv₃⟩ := h₃.2 (g₂ w₂)
    obtain ⟨v₂, hv₂⟩ := hg₁ v₃
    have hdiff : g₂ (w₂ - α₂ v₂) = 0 := by
      rw [map_sub, ← hcomm₂, hv₂, hv₃, sub_self]
    obtain ⟨w₁, hw₁⟩ := hex₂ (w₂ - α₂ v₂) hdiff
    obtain ⟨v₁, hv₁⟩ := h₁.2 w₁
    refine ⟨v₂ + f₁ v₁, ?_⟩
    rw [map_add, hcomm₁, hv₁, hw₁, add_sub_cancel]

/-- Elementary 5-lemma for a morphism of short exact sequences in `RightMod Λ`. -/
theorem isIso_of_shortExact_rightMod [IsNoetherianRing Λᵐᵒᵖ] {S T : ShortComplex (RightMod Λ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)
    [IsIso φ.τ₁] [IsIso φ.τ₃] : IsIso φ.τ₂ := by
  obtain ⟨hSf, hSg, hSex⟩ := (shortExact_iff_fg S).mp hS
  obtain ⟨hTf, _, hTex⟩ := (shortExact_iff_fg T).mp hT
  have h1 : Function.Bijective φ.τ₁.hom.hom := by
    let e := asIso φ.τ₁
    exact ⟨fun x y h => by
        have h1 := congrArg (fun z => e.inv.hom.hom z) h
        have hx := congrArg (fun u : S.X₁ ⟶ S.X₁ => u.hom.hom x) e.hom_inv_id
        have hy := congrArg (fun u : S.X₁ ⟶ S.X₁ => u.hom.hom y) e.hom_inv_id
        exact hx.symm.trans (h1.trans hy),
      fun y => ⟨e.inv.hom.hom y, congrArg (fun u : T.X₁ ⟶ T.X₁ => u.hom.hom y) e.inv_hom_id⟩⟩
  have h3 : Function.Bijective φ.τ₃.hom.hom := by
    let e := asIso φ.τ₃
    exact ⟨fun x y h => by
        have h1 := congrArg (fun z => e.inv.hom.hom z) h
        have hx := congrArg (fun u : S.X₃ ⟶ S.X₃ => u.hom.hom x) e.hom_inv_id
        have hy := congrArg (fun u : S.X₃ ⟶ S.X₃ => u.hom.hom y) e.hom_inv_id
        exact hx.symm.trans (h1.trans hy),
      fun y => ⟨e.inv.hom.hom y, congrArg (fun u : T.X₃ ⟶ T.X₃ => u.hom.hom y) e.inv_hom_id⟩⟩
  have hbij := bijective_of_shortExact_vec
    S.f.hom.hom.toAddMonoidHom S.g.hom.hom.toAddMonoidHom
    T.f.hom.hom.toAddMonoidHom T.g.hom.hom.toAddMonoidHom
    hSf hSg hSex (fun x => congrArg (fun u : S.X₁ ⟶ S.X₃ => u.hom.hom x) S.zero)
    hTf hTex
    φ.τ₁.hom.hom.toAddMonoidHom φ.τ₂.hom.hom.toAddMonoidHom φ.τ₃.hom.hom.toAddMonoidHom
    (fun x => congrArg (fun u : S.X₁ ⟶ T.X₂ => u.hom.hom x) φ.comm₁₂.symm)
    (fun y => congrArg (fun u : S.X₂ ⟶ T.X₃ => u.hom.hom y) φ.comm₂₃.symm)
    h1 h3
  let e2 : S.X₂ ≅ T.X₂ := fgModuleCatIsoOfLinearEquiv (LinearEquiv.ofBijective φ.τ₂.hom.hom hbij)
  have heq : φ.τ₂ = e2.hom := by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  rw [heq]; infer_instance

end HomInjEnvExact

/-! ### 2. Exact vector-space dual-Yoneda for `M ↦ (X ⟶ E.YY.obj M)` -/

section ExactHomYY

variable [IsArtinianRing Λᵐᵒᵖ]

omit [Module.Finite k Λ] in
/-- For a resolving subcategory `𝒳`, an exact approximation package `E`, and `X ∈ 𝒳`, the functor
`M ↦ (X ⟶ E.YY.obj M)` is exact on short exact sequences of `RightMod Λ`. -/
theorem hom_YY_shortExact {𝒳 : ObjectProperty (RightMod Λ)}
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {X : RightMod Λ} (hX : 𝒳 X) (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact) :
    Function.Injective (fun u : X ⟶ E.YY.obj S.X₁ => u ≫ E.YY.map S.f) ∧
    Function.Surjective (fun u : X ⟶ E.YY.obj S.X₂ => u ≫ E.YY.map S.g) ∧
    ∀ u : X ⟶ E.YY.obj S.X₂, u ≫ E.YY.map S.g = 0 →
      ∃ v : X ⟶ E.YY.obj S.X₁, v ≫ E.YY.map S.f = u := by
  let : HasExt.{u} (RightMod Λ) := hasExt_of_enoughProjectives _
  have : 𝒳.IsARResolving := isARResolving_of_statement 𝒳 hRes
  have hYYS : (S.map E.YY).ShortExact := E.exact_YY S hS
  have : Mono (S.map E.YY).f := hYYS.mono_f
  refine ⟨fun u₁ u₂ hu => (cancel_mono (S.map E.YY).f).mp hu, ?_, ?_⟩
  · intro w
    let e : (ExactStructure.abelian (RightMod Λ)).Extension (E.YY.obj S.X₃) (E.YY.obj S.X₁) :=
      ⟨E.YY.obj S.X₂, E.YY.map S.f, E.YY.map S.g, (S.map E.YY).zero,
        (ExactStructure.abelian_conflation _).mpr hYYS⟩
    have h0 : (Ext1.mk e).pullback w = 0 := by
      apply Ext1.toExt_injective
      rw [Ext1.toExt_zero]
      have h1 := ObjectProperty.positiveExtRightOrthogonal_iff.mp (E.YY_orth S.X₁) 0
      exact (ObjectProperty.extRightOrthogonal_iff.mp h1) hX _
    exact (Ext1.mk_pullback_eq_zero_iff e w).mp h0
  · intro u hu
    exact ⟨hYYS.exact.lift u hu, hYYS.exact.lift_f u hu⟩

/-- **Exact vector-space dual-Yoneda**: for `X ∈ 𝒳`, there is a family of `k`-linear isomorphisms
`(X ⟶ E.YY.obj M) ≃ₗ[k] ∀ j : Fin D.m, ((M ⟶ injEnv D j) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D j)))`
natural in `M : RightMod Λ`. -/
theorem exists_natEquiv_hom_YY (D : SplitData k Λ) {𝒳 : ObjectProperty (RightMod Λ)}
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    {X : RightMod Λ} (hX : 𝒳 X) :
    ∃ (ψ : ∀ M : RightMod Λ,
      (X ⟶ E.YY.obj M) ≃ₗ[k]
        ∀ j : Fin D.m, ((M ⟶ injEnv D j) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D j)))),
      ∀ {M N : RightMod Λ} (g : M ⟶ N) (u : X ⟶ E.YY.obj M) (j : Fin D.m)
        (f : N ⟶ injEnv D j),
        ψ N (u ≫ E.YY.map g) j f = ψ M u j (g ≫ f) := by
  -- For each `j`, `u ↦ u ≫ E.YY.map (socleIncl D j)` is an injective `k`-linear map between
  -- `k`-vector spaces, hence admits a `k`-linear retraction `r j`.
  have hRet : ∀ j : Fin D.m, ∃ r : (X ⟶ E.YY.obj (injEnv D j)) →ₗ[k]
      (X ⟶ E.YY.obj (simpleRight D j)),
      ∀ u : X ⟶ E.YY.obj (simpleRight D j), r (u ≫ E.YY.map (socleIncl D j)) = u := by
    intro j
    let s := socleIncl D j
    let CokS : ShortComplex (RightMod Λ) := ShortComplex.mk s (cokernel.π s) (cokernel.condition s)
    have hCokS : CokS.ShortExact :=
      ShortComplex.ShortExact.mk' (CokS.exact_of_g_is_cokernel (cokernelIsCokernel s))
        inferInstance inferInstance
    let inc : (X ⟶ E.YY.obj (simpleRight D j)) →ₗ[k] (X ⟶ E.YY.obj (injEnv D j)) :=
      { toFun := fun u => u ≫ E.YY.map s
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c u => Linear.smul_comp _ _ _ c u _ }
    have hinc_inj : Function.Injective inc := (hom_YY_shortExact E hRes hX CokS hCokS).1
    obtain ⟨r, hr⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinc_inj)
    exact ⟨r, fun u => LinearMap.congr_fun hr u⟩
  choose r hr using hRet
  let φ (M : RightMod Λ) : (X ⟶ E.YY.obj M) →ₗ[k]
      ∀ j : Fin D.m, ((M ⟶ injEnv D j) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D j))) :=
    { toFun := fun u j =>
        { toFun := fun f => r j (u ≫ E.YY.map f)
          map_add' := fun f₁ f₂ => by rw [E.YY.map_add, Preadditive.comp_add, map_add]
          map_smul' := fun c f => by
            dsimp only [RingHom.id_apply]
            rw [E.YY.map_smul, Linear.comp_smul, map_smul] }
      map_add' := fun u₁ u₂ => by
        funext j; apply LinearMap.ext; intro f
        change r j ((u₁ + u₂) ≫ E.YY.map f) = r j (u₁ ≫ E.YY.map f) + r j (u₂ ≫ E.YY.map f)
        rw [Preadditive.add_comp, map_add]
      map_smul' := fun c u => by
        funext j; apply LinearMap.ext; intro f
        change r j ((c • u) ≫ E.YY.map f) = c • r j (u ≫ E.YY.map f)
        rw [Linear.smul_comp, map_smul] }
  have hnat : ∀ {M N : RightMod Λ} (g : M ⟶ N) (u : X ⟶ E.YY.obj M) (j : Fin D.m)
      (f : N ⟶ injEnv D j), φ N (u ≫ E.YY.map g) j f = φ M u j (g ≫ f) := fun g u j f => by
    change r j ((u ≫ E.YY.map g) ≫ E.YY.map f) = r j (u ≫ E.YY.map (g ≫ f))
    rw [Category.assoc, ← E.YY.map_comp]
  have hbij_simple : ∀ i : Fin D.m, Function.Bijective (φ (simpleRight D i)) := by
    intro i
    let ev : (∀ j : Fin D.m, ((simpleRight D i ⟶ injEnv D j) →ₗ[k]
        (X ⟶ E.YY.obj (simpleRight D j)))) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D i)) :=
      { toFun := fun F => F i (socleIncl D i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_left : ∀ u, ev (φ (simpleRight D i) u) = u := fun u => hr i u
    have hev_inj : Function.Injective ev := by
      intro F₁ F₂ hEq
      funext j; apply LinearMap.ext; intro f
      by_cases hji : i = j
      · subst hji
        obtain ⟨c, rfl⟩ := hom_simpleRight_injEnv_eq_smul_socleIncl D i f
        rw [map_smul, map_smul]
        exact congrArg (c • ·) hEq
      · have hf0 : f = 0 := hom_simpleRight_injEnv_eq_zero_of_ne D hji f
        rw [hf0, map_zero, map_zero]
    refine ⟨Function.LeftInverse.injective hev_left, fun F => ⟨ev F, hev_inj (hev_left (ev F))⟩⟩
  have hbij : ∀ M : RightMod Λ, Function.Bijective (φ M) := by
    suffices hInd : ∀ n : ℕ, ∀ M : RightMod Λ,
        (letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
         Module.finrank k M.obj) ≤ n → Function.Bijective (φ M) by
      intro M
      let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
      exact hInd (Module.finrank k M.obj) M le_rfl
    intro n
    induction n with
    | zero =>
      intro M hle
      let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
      let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
      have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
      have : Module.Finite k M.obj := Module.Finite.trans Λᵐᵒᵖ M.obj
      have h0 : Module.finrank k M.obj = 0 := Nat.eq_zero_of_le_zero hle
      have hsubM : Subsingleton M.obj := (Module.finrank_zero_iff (R := k)).mp h0
      have hZM : IsZero M := (IsZero.iff_id_eq_zero M).mpr (by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _)
      have hZYY : IsZero (E.YY.obj M) := E.YY.map_isZero hZM
      have hsubL : Subsingleton (X ⟶ E.YY.obj M) := ⟨fun a b => hZYY.eq_of_tgt a b⟩
      have hsubR : Subsingleton (∀ j : Fin D.m, ((M ⟶ injEnv D j) →ₗ[k]
          (X ⟶ E.YY.obj (simpleRight D j)))) :=
        ⟨fun F₁ F₂ => by
          funext j; apply LinearMap.ext; intro f
          rw [hZM.eq_of_src f 0, map_zero, map_zero]⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun F => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ n ih =>
      intro M hle
      let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
      by_cases hpos : 0 < Module.finrank k M.obj
      · obtain ⟨i, Q, S, hS, h1, h2, h3, hlt⟩ :=
          exists_shortExact_simpleRight_of_finrank_pos D M hpos
        have hbij₁ : Function.Bijective (φ S.X₁) := h1.symm ▸ hbij_simple i
        have hbij₃ : Function.Bijective (φ S.X₃) := h3.symm ▸ ih Q (by omega)
        obtain ⟨hLf, hLg, hLex⟩ := hom_YY_shortExact E hRes hX S hS
        -- Exactness of the right-hand side on `S`:
        let R (Y : RightMod Λ) :=
          ∀ j : Fin D.m, ((Y ⟶ injEnv D j) →ₗ[k] (X ⟶ E.YY.obj (simpleRight D j)))
        let Rf : R S.X₁ →+ R S.X₂ :=
          { toFun := fun F j =>
              { toFun := fun h => F j (S.f ≫ h)
                map_add' := fun h₁ h₂ => by rw [Preadditive.comp_add, map_add]
                map_smul' := fun c h => by
                  dsimp only [RingHom.id_apply]; rw [Linear.comp_smul, map_smul] }
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        let Rg : R S.X₂ →+ R S.X₃ :=
          { toFun := fun F j =>
              { toFun := fun h => F j (S.g ≫ h)
                map_add' := fun h₁ h₂ => by rw [Preadditive.comp_add, map_add]
                map_smul' := fun c h => by
                  dsimp only [RingHom.id_apply]; rw [Linear.comp_smul, map_smul] }
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hRf_inj : Function.Injective Rf := by
          intro F₁ F₂ hEq
          funext j; apply LinearMap.ext; intro u
          obtain ⟨h, rfl⟩ := (hom_injEnv_exact D j S hS).2.1 u
          exact LinearMap.congr_fun (congrFun hEq j) h
        have hRex : ∀ F : R S.X₂, Rg F = 0 → ∃ G : R S.X₁, Rf G = F := by
          intro F hFg
          have hStep : ∀ j : Fin D.m, ∃ Gj : (S.X₁ ⟶ injEnv D j) →ₗ[k]
              (X ⟶ E.YY.obj (simpleRight D j)),
              ∀ h : S.X₂ ⟶ injEnv D j, Gj (S.f ≫ h) = F j h := by
            intro j
            let preF : (S.X₂ ⟶ injEnv D j) →ₗ[k] (S.X₁ ⟶ injEnv D j) :=
              { toFun := fun h => S.f ≫ h
                map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
                map_smul' := fun c h => Linear.comp_smul _ _ _ _ c h }
            have hsurj : Function.Surjective preF := (hom_injEnv_exact D j S hS).2.1
            have hker : LinearMap.ker preF ≤ LinearMap.ker (F j) := by
              intro h hh
              obtain ⟨t, rfl⟩ := (hom_injEnv_exact D j S hS).2.2 h hh
              exact LinearMap.congr_fun (congrFun hFg j) t
            let qEquiv : ((S.X₂ ⟶ injEnv D j) ⧸ LinearMap.ker preF) ≃ₗ[k] (S.X₁ ⟶ injEnv D j) :=
              preF.quotKerEquivOfSurjective hsurj
            let desc : ((S.X₂ ⟶ injEnv D j) ⧸ LinearMap.ker preF) →ₗ[k]
                (X ⟶ E.YY.obj (simpleRight D j)) :=
              Submodule.liftQ (LinearMap.ker preF) (F j) hker
            refine ⟨desc.comp qEquiv.symm.toLinearMap, fun h => ?_⟩
            have hq : qEquiv.symm (preF h) = Submodule.Quotient.mk h :=
              qEquiv.injective (by rw [qEquiv.apply_symm_apply]; rfl)
            change desc (qEquiv.symm (preF h)) = F j h
            rw [hq]; rfl
          choose G hG using hStep
          exact ⟨G, by funext j; apply LinearMap.ext; intro h; exact hG j h⟩
        let Lf : (X ⟶ E.YY.obj S.X₁) →+ (X ⟶ E.YY.obj S.X₂) :=
          { toFun := fun u => u ≫ E.YY.map S.f
            map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
            map_zero' := Limits.zero_comp }
        let Lg : (X ⟶ E.YY.obj S.X₂) →+ (X ⟶ E.YY.obj S.X₃) :=
          { toFun := fun u => u ≫ E.YY.map S.g
            map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
            map_zero' := Limits.zero_comp }
        have hbij₂ := bijective_of_shortExact_vec Lf Lg Rf Rg
          hLf hLg hLex
          (fun u => by change (u ≫ E.YY.map S.f) ≫ E.YY.map S.g = 0
                       rw [Category.assoc, ← E.YY.map_comp, S.zero, E.YY.map_zero, Limits.comp_zero])
          hRf_inj hRex
          (φ S.X₁).toAddMonoidHom (φ S.X₂).toAddMonoidHom (φ S.X₃).toAddMonoidHom
          (fun u => by funext j; apply LinearMap.ext; intro h; exact hnat S.f u j h)
          (fun u => by funext j; apply LinearMap.ext; intro h; exact hnat S.g u j h)
          hbij₁ hbij₃
        exact h2 ▸ hbij₂
      · exact ih M (by omega)
  exact ⟨fun M => LinearEquiv.ofBijective (φ M) (hbij M), hnat⟩

end ExactHomYY

/-! ### 3. The exact module functor `DualHomFunctor D j U` and Lemma 4.3 -/

section DualHomModule

/-- Carrier type for `DualHomFunctor D j U M`: `k`-linear maps `(M ⟶ injEnv D j) →ₗ[k] U.obj`,
with right `Λ`-module structure given pointwise on `U.obj`. -/
structure DualHomMod (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
    (D : SplitData k Λ) (j : Fin D.m) (U M : RightMod Λ) where
  toLin : letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
          (M ⟶ injEnv D j) →ₗ[k] U.obj

namespace DualHomMod

variable {D : SplitData k Λ} {j : Fin D.m} {U M : RightMod Λ}

@[ext]
theorem ext {x y : DualHomMod k Λ D j U M} (h : x.toLin = y.toLin) : x = y := by
  cases x; cases y; exact congrArg mk h

noncomputable instance : AddCommGroup (DualHomMod k Λ D j U M) where
  add x y := ⟨x.toLin + y.toLin⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toLin⟩
  sub x y := ⟨x.toLin - y.toLin⟩
  nsmul n x := ⟨n • x.toLin⟩
  zsmul n x := ⟨n • x.toLin⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n _ := ext (succ_nsmul _ n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n _ := ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ext (SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Right `Λ`-module (`Λᵐᵒᵖ`-module) structure on `DualHomMod k Λ D j U M`, pointwise on `U.obj`. -/
noncomputable instance : Module Λᵐᵒᵖ (DualHomMod k Λ D j U M) where
  smul r x :=
    letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    ⟨{ toFun := fun f => r • x.toLin f
       map_add' := fun f₁ f₂ => by rw [map_add, smul_add]
       map_smul' := fun c f => by
         dsimp only [RingHom.id_apply]
         rw [x.toLin.map_smul c f]
         change r • (algebraMap k Λᵐᵒᵖ c • x.toLin f) = algebraMap k Λᵐᵒᵖ c • (r • x.toLin f)
         rw [smul_smul, smul_smul, Algebra.commutes] }⟩
  one_smul x := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun f => one_smul Λᵐᵒᵖ (x.toLin f))
  mul_smul r s x := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun f => mul_smul r s (x.toLin f))
  smul_zero r := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun _ => smul_zero r)
  smul_add r x y := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun f => smul_add r (x.toLin f) (y.toLin f))
  add_smul r s x := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun f => add_smul r s (x.toLin f))
  zero_smul x := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    exact ext (LinearMap.ext fun f => zero_smul Λᵐᵒᵖ (x.toLin f))

instance : Module.Finite Λᵐᵒᵖ (DualHomMod k Λ D j U M) := by
  let : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
  have : IsScalarTower k Λᵐᵒᵖ U.obj := isScalarTower_compHom k Λᵐᵒᵖ U.obj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  have : Module.Finite k U.obj := Module.Finite.trans Λᵐᵒᵖ U.obj
  have : Module.Finite k (M ⟶ injEnv D j) := inferInstance
  let : Module k (DualHomMod k Λ D j U M) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
  have : IsScalarTower k Λᵐᵒᵖ (DualHomMod k Λ D j U M) := isScalarTower_compHom k Λᵐᵒᵖ _
  let e : DualHomMod k Λ D j U M ≃ₗ[k] ((M ⟶ injEnv D j) →ₗ[k] U.obj) :=
    { toFun := DualHomMod.toLin
      invFun := DualHomMod.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by apply LinearMap.ext; intro f; rfl }
  have : Module.Finite k (DualHomMod k Λ D j U M) := Module.Finite.equiv e.symm
  exact Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ _

end DualHomMod

/-- The exact `k`-linear functor `M ↦ ((M ⟶ E(S_j)) →ₗ[k] U) ≅ U ⊗_k Hom_Λ(P_j, M)` on
`RightMod Λ`. -/
noncomputable def DualHomFunctor (D : SplitData k Λ) (j : Fin D.m) (U : RightMod Λ) :
    RightMod Λ ⥤ RightMod Λ where
  obj M := FGModuleCat.of Λᵐᵒᵖ (DualHomMod k Λ D j U M)
  map {M N} g :=
    letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    FGModuleCat.ofHom
      { toFun := fun x =>
          ⟨{ toFun := fun f => x.toLin (g ≫ f)
             map_add' := fun f₁ f₂ => by rw [Preadditive.comp_add, map_add]
             map_smul' := fun c f => by
               dsimp only [RingHom.id_apply]; rw [Linear.comp_smul, map_smul] }⟩
        map_add' := fun _ _ => by apply DualHomMod.ext; apply LinearMap.ext; intro f; rfl
        map_smul' := fun _ _ => by apply DualHomMod.ext; apply LinearMap.ext; intro f; rfl }
  map_id M := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply DualHomMod.ext; apply LinearMap.ext; intro f
    change x.toLin (𝟙 M ≫ f) = x.toLin f
    rw [Category.id_comp]
  map_comp g h := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply DualHomMod.ext; apply LinearMap.ext; intro f
    change x.toLin ((g ≫ h) ≫ f) = x.toLin (g ≫ h ≫ f)
    rw [Category.assoc]

instance DualHomFunctor_additive (D : SplitData k Λ) (j : Fin D.m) (U : RightMod Λ) :
    (DualHomFunctor D j U).Additive where
  map_add {M N} g₁ g₂ := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply DualHomMod.ext; apply LinearMap.ext; intro f
    change x.toLin ((g₁ + g₂) ≫ f) = x.toLin (g₁ ≫ f) + x.toLin (g₂ ≫ f)
    rw [Preadditive.add_comp, map_add]

instance DualHomFunctor_linear (D : SplitData k Λ) (j : Fin D.m) (U : RightMod Λ) :
    (DualHomFunctor D j U).Linear k where
  map_smul {M N} g c := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply DualHomMod.ext; apply LinearMap.ext; intro f
    change x.toLin ((c • g) ≫ f) = algebraMap k Λᵐᵒᵖ c • x.toLin (g ≫ f)
    rw [Linear.smul_comp]
    exact x.toLin.map_smul c (g ≫ f)

/-- `DualHomFunctor D j U` preserves short exact sequences. -/
theorem DualHomFunctor_exact (D : SplitData k Λ) (j : Fin D.m) (U : RightMod Λ)
    (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact) :
    (S.map (DualHomFunctor D j U)).ShortExact := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
  obtain ⟨hginj, hfsurj, hfex⟩ := hom_injEnv_exact D j S hS
  rw [shortExact_iff_fg]
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `(DualHomFunctor D j U).map S.f`
    intro (x₁ : DualHomMod k Λ D j U S.X₁) (x₂ : DualHomMod k Λ D j U S.X₁) hEq
    apply DualHomMod.ext; apply LinearMap.ext; intro u
    obtain ⟨h, rfl⟩ := hfsurj u
    exact congrArg (fun z : DualHomMod k Λ D j U S.X₂ => z.toLin h) hEq
  · -- Surjectivity of `(DualHomFunctor D j U).map S.g`
    intro (z : DualHomMod k Λ D j U S.X₃)
    let preG : (S.X₃ ⟶ injEnv D j) →ₗ[k] (S.X₂ ⟶ injEnv D j) :=
      { toFun := fun h => S.g ≫ h
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun c h => Linear.comp_smul _ _ _ _ c h }
    obtain ⟨ret, hret⟩ := preG.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hginj)
    refine ⟨⟨z.toLin.comp ret⟩, ?_⟩
    apply DualHomMod.ext; apply LinearMap.ext; intro h
    have hret' : ret (preG h) = h := LinearMap.congr_fun hret h
    change z.toLin (ret (preG h)) = z.toLin h
    rw [hret']
  · -- Exactness in the middle
    intro (y : DualHomMod k Λ D j U S.X₂) hy
    let preF : (S.X₂ ⟶ injEnv D j) →ₗ[k] (S.X₁ ⟶ injEnv D j) :=
      { toFun := fun h => S.f ≫ h
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun c h => Linear.comp_smul _ _ _ _ c h }
    have hker : LinearMap.ker preF ≤ LinearMap.ker y.toLin := by
      intro h hh
      obtain ⟨t, rfl⟩ := hfex h hh
      exact congrArg (fun z : DualHomMod k Λ D j U S.X₃ => z.toLin t) hy
    let qEquiv : ((S.X₂ ⟶ injEnv D j) ⧸ LinearMap.ker preF) ≃ₗ[k] (S.X₁ ⟶ injEnv D j) :=
      preF.quotKerEquivOfSurjective hfsurj
    let desc : ((S.X₂ ⟶ injEnv D j) ⧸ LinearMap.ker preF) →ₗ[k] U.obj :=
      Submodule.liftQ (LinearMap.ker preF) y.toLin hker
    refine ⟨⟨desc.comp qEquiv.symm.toLinearMap⟩, ?_⟩
    apply DualHomMod.ext; apply LinearMap.ext; intro h
    have hq : qEquiv.symm (preF h) = Submodule.Quotient.mk h :=
      qEquiv.injective (by rw [qEquiv.apply_symm_apply]; rfl)
    change desc (qEquiv.symm (preF h)) = y.toLin h
    rw [hq]; rfl

/-- The dual-Yoneda natural transformation `F ⟶ DualHomFunctor D j U` induced by any morphism
`t : F.obj (injEnv D j) ⟶ U`, for any `k`-linear functor `F : RightMod Λ ⥤ RightMod Λ`. -/
noncomputable def dualYonedaNat (D : SplitData k Λ) (j : Fin D.m)
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    (U : RightMod Λ) (t : F.obj (injEnv D j) ⟶ U) :
    F ⟶ DualHomFunctor D j U where
  app M :=
    letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    FGModuleCat.ofHom
      { toFun := fun x =>
          ⟨{ toFun := fun f => (F.map f ≫ t).hom.hom x
             map_add' := fun f₁ f₂ => by
               rw [F.map_add, Preadditive.add_comp]; rfl
             map_smul' := fun c f => by
               dsimp only [RingHom.id_apply]
               rw [F.map_smul, Linear.smul_comp]; rfl }⟩
        map_add' := fun x₁ x₂ => by
          apply DualHomMod.ext; apply LinearMap.ext; intro f
          exact map_add (F.map f ≫ t).hom.hom x₁ x₂
        map_smul' := fun r x => by
          apply DualHomMod.ext; apply LinearMap.ext; intro f
          exact (F.map f ≫ t).hom.hom.map_smul r x }
  naturality {M N} g := by
    let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply DualHomMod.ext; apply LinearMap.ext; intro f
    change (F.map f ≫ t).hom.hom ((F.map g).hom.hom x) = (F.map (g ≫ f) ≫ t).hom.hom x
    rw [F.map_comp, Category.assoc]; rfl

/-- Compatibility of `dualYonedaNat` with precomposition by a natural transformation `η : F ⟶ F'`. -/
theorem comp_dualYonedaNat (D : SplitData k Λ) (j : Fin D.m)
    {F F' : RightMod Λ ⥤ RightMod Λ} [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k]
    (η : F ⟶ F') (U : RightMod Λ) (t' : F'.obj (injEnv D j) ⟶ U) :
    η ≫ dualYonedaNat D j F' U t' =
      dualYonedaNat D j F U (η.app (injEnv D j) ≫ t') := by
  let _ : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
  apply NatTrans.ext; funext M
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply DualHomMod.ext; apply LinearMap.ext; intro f
  change (F'.map f ≫ t').hom.hom ((η.app M).hom.hom x) =
    (F.map f ≫ η.app (injEnv D j) ≫ t').hom.hom x
  have hnat : η.app M ≫ F'.map f ≫ t' = F.map f ≫ η.app (injEnv D j) ≫ t' := by
    rw [← Category.assoc, ← η.naturality f, Category.assoc]
  exact congrArg (fun h : F.obj M ⟶ U => h.hom.hom x) hnat

/-- The biproduct functor `M ↦ ⨁_{j : Fin D.m} DualHomFunctor D j (U j) M`. -/
noncomputable abbrev biproductDualHomFunctor (D : SplitData k Λ) (U : Fin D.m → RightMod Λ) :
    RightMod Λ ⥤ RightMod Λ where
  obj M := ⨁ fun j : Fin D.m => (DualHomFunctor D j (U j)).obj M
  map {M N} g := biproduct.map fun j => (DualHomFunctor D j (U j)).map g
  map_id M := by
    apply biproduct.hom_ext'; intro j
    rw [biproduct.ι_map, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp g h := by
    apply biproduct.hom_ext'; intro j
    simp [biproduct.ι_map, biproduct.ι_map_assoc]

instance biproductDualHomFunctor_additive (D : SplitData k Λ) (U : Fin D.m → RightMod Λ) :
    (biproductDualHomFunctor D U).Additive where
  map_add {M N} g₁ g₂ := by
    dsimp only [biproductDualHomFunctor]
    apply biproduct.hom_ext'; intro j
    rw [biproduct.ι_map, Preadditive.comp_add, biproduct.ι_map, biproduct.ι_map,
      Functor.map_add, Preadditive.add_comp]

/-- `biproductDualHomFunctor D U` preserves short exact sequences. -/
theorem biproductDualHomFunctor_exact (D : SplitData k Λ) (U : Fin D.m → RightMod Λ)
    (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact) :
    (S.map (biproductDualHomFunctor D U)).ShortExact := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have hComp : ∀ j : Fin D.m, (S.map (DualHomFunctor D j (U j))).ShortExact :=
    fun j => DualHomFunctor_exact D j (U j) S hS
  let G (X : RightMod Λ) : Fin D.m → RightMod Λ := fun j => (DualHomFunctor D j (U j)).obj X
  let fm : (⨁ G S.X₁) ⟶ (⨁ G S.X₂) :=
    biproduct.map fun j => (DualHomFunctor D j (U j)).map S.f
  let gm : (⨁ G S.X₂) ⟶ (⨁ G S.X₃) :=
    biproduct.map fun j => (DualHomFunctor D j (U j)).map S.g
  have hMono : Mono fm := by
    refine ⟨fun {W} a b hab => ?_⟩
    apply biproduct.hom_ext; intro j
    have : Mono ((DualHomFunctor D j (U j)).map S.f) := (hComp j).mono_f
    apply (cancel_mono ((DualHomFunctor D j (U j)).map S.f)).mp
    have h1 := congrArg (· ≫ biproduct.π (G S.X₂) j) hab
    simpa [fm, G, Category.assoc] using h1
  have hEpi : Epi gm := by
    refine ⟨fun {W} a b hab => ?_⟩
    apply biproduct.hom_ext'; intro j
    have : Epi ((DualHomFunctor D j (U j)).map S.g) := (hComp j).epi_g
    apply (cancel_epi ((DualHomFunctor D j (U j)).map S.g)).mp
    have h1 := congrArg (biproduct.ι (G S.X₂) j ≫ ·) hab
    simpa [gm, G, Category.assoc] using h1
  have hkj : ∀ {W : RightMod Λ} (k : W ⟶ ⨁ G S.X₂), k ≫ gm = 0 → ∀ j : Fin D.m,
      (k ≫ biproduct.π (G S.X₂) j) ≫ (DualHomFunctor D j (U j)).map S.g = 0 := by
    intro W k hk j
    have h1 := congrArg (· ≫ biproduct.π (G S.X₃) j) hk
    simpa [gm, G, Category.assoc] using h1
  let liftK {W : RightMod Λ} (k : W ⟶ ⨁ G S.X₂) (hk : k ≫ gm = 0) : W ⟶ ⨁ G S.X₁ :=
    biproduct.lift fun j =>
      have : Mono (S.map (DualHomFunctor D j (U j))).f := (hComp j).mono_f
      (hComp j).exact.lift (k ≫ biproduct.π (G S.X₂) j) (hkj k hk j)
  have hliftK : ∀ {W : RightMod Λ} (k : W ⟶ ⨁ G S.X₂) (hk : k ≫ gm = 0),
      liftK k hk ≫ fm = k := by
    intro W k hk
    apply biproduct.hom_ext; intro j
    dsimp only [liftK, fm]
    rw [Category.assoc, biproduct.map_π, biproduct.lift_π_assoc]
    have : Mono (S.map (DualHomFunctor D j (U j))).f := (hComp j).mono_f
    exact (hComp j).exact.lift_f (k ≫ biproduct.π (G S.X₂) j) (hkj k hk j)
  refine ShortComplex.ShortExact.mk' ?_ hMono hEpi
  refine ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι fm (S.map (biproductDualHomFunctor D U)).zero
      (fun {W} k hk => liftK k hk)
      (fun {W} k hk => hliftK k hk)
      (fun {W} k hk m hm => (cancel_mono fm).mp (hm.trans (hliftK k hk).symm)))

/-- Assembled natural transformation `F ⟶ biproductDualHomFunctor D U` from a family of maps
`t j : F.obj (injEnv D j) ⟶ U j`. -/
noncomputable def biproductDualYonedaNat (D : SplitData k Λ)
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    (U : Fin D.m → RightMod Λ) (t : ∀ j : Fin D.m, F.obj (injEnv D j) ⟶ U j) :
    F ⟶ biproductDualHomFunctor D U where
  app M := biproduct.lift fun j => (dualYonedaNat D j F (U j) (t j)).app M
  naturality {M N} g := by
    let G (X : RightMod Λ) : Fin D.m → RightMod Λ := fun j => (DualHomFunctor D j (U j)).obj X
    apply biproduct.hom_ext; intro j
    change (F.map g ≫ biproduct.lift (f := G N) (fun j => (dualYonedaNat D j F (U j) (t j)).app N)) ≫
        biproduct.π (G N) j =
      (biproduct.lift (f := G M) (fun j => (dualYonedaNat D j F (U j) (t j)).app M) ≫
        biproduct.map (fun j => (DualHomFunctor D j (U j)).map g)) ≫ biproduct.π (G N) j
    rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π, biproduct.lift_π_assoc]
    exact (dualYonedaNat D j F (U j) (t j)).naturality g

theorem comp_biproductDualYonedaNat (D : SplitData k Λ)
    {F F' : RightMod Λ ⥤ RightMod Λ} [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k]
    (η : F ⟶ F') (U : Fin D.m → RightMod Λ)
    (t' : ∀ j : Fin D.m, F'.obj (injEnv D j) ⟶ U j) :
    η ≫ biproductDualYonedaNat D F' U t' =
      biproductDualYonedaNat D F U (fun j => η.app (injEnv D j) ≫ t' j) := by
  apply NatTrans.ext; funext M
  let G : Fin D.m → RightMod Λ := fun j => (DualHomFunctor D j (U j)).obj M
  apply biproduct.hom_ext; intro j
  change (η.app M ≫ biproduct.lift (f := G) _) ≫ biproduct.π G j =
    biproduct.lift (f := G) _ ≫ biproduct.π G j
  rw [Category.assoc, biproduct.lift_π, biproduct.lift_π]
  exact congrArg (fun τ : F ⟶ DualHomFunctor D j (U j) => τ.app M)
    (comp_dualYonedaNat D j η (U j) (t' j))

/-- **Lemma 4.3(1)**: If `Θ : RightMod Λ ⥤ RightMod Λ` is an exact `k`-linear functor and
`t j : Θ.obj (injEnv D j) ⟶ Θ.obj (simpleRight D j)` satisfies `Θ.map (socleIncl D j) ≫ t j = 𝟙`,
then `biproductDualYonedaNat D Θ (fun j => Θ.obj (simpleRight D j)) t` is a natural isomorphism. -/
theorem isIso_biproductDualYonedaNat (D : SplitData k Λ)
    (Θ : RightMod Λ ⥤ RightMod Λ) [Θ.Additive] [Θ.Linear k]
    (hΘ_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map Θ).ShortExact)
    (t : ∀ j : Fin D.m, Θ.obj (injEnv D j) ⟶ Θ.obj (simpleRight D j))
    (ht : ∀ j : Fin D.m, Θ.map (socleIncl D j) ≫ t j = 𝟙 (Θ.obj (simpleRight D j))) :
    IsIso (biproductDualYonedaNat D Θ (fun j => Θ.obj (simpleRight D j)) t) := by
  let U : Fin D.m → RightMod Λ := fun j => Θ.obj (simpleRight D j)
  let ξ := biproductDualYonedaNat D Θ U t
  suffices hObj : ∀ M : RightMod Λ, IsIso (ξ.app M) by
    exact NatIso.isIso_of_isIso_app ξ
  have hSimple : ∀ i : Fin D.m, IsIso (ξ.app (simpleRight D i)) := by
    intro i
    -- Evaluation at `socleIncl D i` on the `i`-th summand gives an inverse to `ξ.app (simpleRight D i)`.
    let ev_i : (DualHomFunctor D i (U i)).obj (simpleRight D i) ⟶ U i :=
      FGModuleCat.ofHom
        { toFun := fun x => x.toLin (socleIncl D i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let G_i : Fin D.m → RightMod Λ := fun j => (DualHomFunctor D j (U j)).obj (simpleRight D i)
    let inv_i : (biproductDualHomFunctor D U).obj (simpleRight D i) ⟶ Θ.obj (simpleRight D i) :=
      show (⨁ G_i) ⟶ U i from biproduct.π G_i i ≫ ev_i
    refine ⟨⟨inv_i, ?_, ?_⟩⟩
    · change biproduct.lift (f := G_i) _ ≫ biproduct.π G_i i ≫ ev_i = 𝟙 (Θ.obj (simpleRight D i))
      rw [biproduct.lift_π_assoc]
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
      change (Θ.map (socleIncl D i) ≫ t i).hom.hom x = x
      rw [ht i]; rfl
    · change (biproduct.π G_i i ≫ ev_i) ≫ biproduct.lift (f := G_i) _ = 𝟙 (⨁ G_i)
      apply biproduct.hom_ext; intro j
      rw [Category.id_comp, Category.assoc, Category.assoc, biproduct.lift_π]
      by_cases hij : i = j
      · subst hij
        apply biproduct.hom_ext'; intro l
        by_cases hli : l = i
        · rcases hli with rfl
          rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self]
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          let _ : Module k (U l).obj := Module.compHom (U l).obj (algebraMap k Λᵐᵒᵖ)
          apply DualHomMod.ext; apply LinearMap.ext; intro f
          obtain ⟨c, rfl⟩ := hom_simpleRight_injEnv_eq_smul_socleIncl D l f
          change (Θ.map (c • socleIncl D l) ≫ t l).hom.hom (x.toLin (socleIncl D l)) =
            x.toLin (c • socleIncl D l)
          rw [Θ.map_smul, Linear.smul_comp]
          have h1 : (Θ.map (socleIncl D l) ≫ t l).hom.hom (x.toLin (socleIncl D l)) =
              x.toLin (socleIncl D l) := by rw [ht l]; rfl
          change algebraMap k Λᵐᵒᵖ c •
              (Θ.map (socleIncl D l) ≫ t l).hom.hom (x.toLin (socleIncl D l)) =
            x.toLin (c • socleIncl D l)
          rw [h1, x.toLin.map_smul c (socleIncl D l)]; rfl
        · rw [biproduct.ι_π_ne_assoc _ hli, Limits.zero_comp, biproduct.ι_π_ne _ hli]
      · have hzero : IsZero ((DualHomFunctor D j (U j)).obj (simpleRight D i)) :=
          (IsZero.iff_id_eq_zero _).mpr (by
            let _ : Module k (U j).obj := Module.compHom (U j).obj (algebraMap k Λᵐᵒᵖ)
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
            apply DualHomMod.ext; apply LinearMap.ext; intro f
            rw [hom_simpleRight_injEnv_eq_zero_of_ne D hij f, map_zero]; rfl)
        exact hzero.eq_of_tgt _ _
  suffices hInd : ∀ n : ℕ, ∀ M : RightMod Λ,
      (letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
       Module.finrank k M.obj) ≤ n → IsIso (ξ.app M) by
    intro M
    let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
    exact hInd (Module.finrank k M.obj) M le_rfl
  intro n
  induction n with
  | zero =>
    intro M hle
    let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
    let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
    have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
    have : Module.Finite k M.obj := Module.Finite.trans Λᵐᵒᵖ M.obj
    have h0 : Module.finrank k M.obj = 0 := Nat.eq_zero_of_le_zero hle
    have hsub : Subsingleton M.obj := (Module.finrank_zero_iff (R := k)).mp h0
    have hZM : IsZero M := (IsZero.iff_id_eq_zero M).mpr (by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _)
    have hZ1 : IsZero (Θ.obj M) := Θ.map_isZero hZM
    have hZ2 : IsZero ((biproductDualHomFunctor D U).obj M) := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      apply biproduct.hom_ext; intro j
      have hZj : IsZero ((DualHomFunctor D j (U j)).obj M) :=
        (DualHomFunctor D j (U j)).map_isZero hZM
      exact hZj.eq_of_tgt _ _
    exact ⟨⟨0, hZ1.eq_of_src _ _, hZ2.eq_of_src _ _⟩⟩
  | succ n ih =>
    intro M hle
    let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
    by_cases hpos : 0 < Module.finrank k M.obj
    · obtain ⟨i, Q, S, hS, h1, h2, h3, hlt⟩ :=
        exists_shortExact_simpleRight_of_finrank_pos D M hpos
      have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
      have : IsIso (ξ.app S.X₁) := h1.symm ▸ hSimple i
      have : IsIso (ξ.app S.X₃) := h3.symm ▸ ih Q (by omega)
      let φ : S.map Θ ⟶ S.map (biproductDualHomFunctor D U) :=
        ⟨ξ.app S.X₁, ξ.app S.X₂, ξ.app S.X₃, (ξ.naturality S.f).symm, (ξ.naturality S.g).symm⟩
      have hIso₂ : IsIso (ξ.app S.X₂) :=
        isIso_of_shortExact_rightMod (hΘ_exact S hS) (biproductDualHomFunctor_exact D U S hS) φ
      exact h2 ▸ hIso₂
    · exact ih M (by omega)

/-- **Lemma 4.3 (existence of retractions `t j`)**: for an exact `k`-linear functor `Θ` taking
values in `IsSubcatInjective 𝒳`, each `Θ.map (socleIncl D j)` admits a retraction. -/
theorem injFunctor_exists_retraction_socle (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)}
    (Θ : RightMod Λ ⥤ RightMod Λ) [Θ.Additive] [Θ.Linear k]
    (hΘ_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map Θ).ShortExact)
    (hΘ_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (Θ.obj M))
    (j : Fin D.m) :
    ∃ t : Θ.obj (injEnv D j) ⟶ Θ.obj (simpleRight D j),
      Θ.map (socleIncl D j) ≫ t = 𝟙 (Θ.obj (simpleRight D j)) := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let s := socleIncl D j
  let CokS : ShortComplex (RightMod Λ) := ShortComplex.mk s (cokernel.π s) (cokernel.condition s)
  have hCokS : CokS.ShortExact :=
    ShortComplex.ShortExact.mk' (CokS.exact_of_g_is_cokernel (cokernelIsCokernel s))
      inferInstance inferInstance
  have hΘS : (CokS.map Θ).ShortExact := hΘ_exact CokS hCokS
  exact (hΘ_inj (simpleRight D j)).2 (CokS.map Θ) hΘS
    (hΘ_inj _).1 (hΘ_inj _).1 (hΘ_inj _).1 (𝟙 (Θ.obj (simpleRight D j)))

/-- **Lemma 4.3(1) (bundled)**: Every exact `k`-linear functor `Θ` into `IsSubcatInjective 𝒳`
admits a natural isomorphism `Θ ≅ biproductDualHomFunctor D (fun j => Θ.obj (simpleRight D j))`. -/
theorem injFunctor_iso_biproduct_dualHom (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)}
    (Θ : RightMod Λ ⥤ RightMod Λ) [Θ.Additive] [Θ.Linear k]
    (hΘ_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map Θ).ShortExact)
    (hΘ_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (Θ.obj M)) :
    Nonempty (Θ ≅ biproductDualHomFunctor D (fun j => Θ.obj (simpleRight D j))) := by
  choose t ht using injFunctor_exists_retraction_socle D Θ hΘ_exact hΘ_inj
  have := isIso_biproductDualYonedaNat D Θ hΘ_exact t ht
  exact ⟨asIso (biproductDualYonedaNat D Θ (fun j => Θ.obj (simpleRight D j)) t)⟩

/-- **Lemma 4.3(2)**: Let `Θ, Θ' : RightMod Λ ⥤ RightMod Λ` be `k`-linear functors where `Θ` is
exact and lands in `IsSubcatInjective 𝒳`, and `η : Θ ⟶ Θ'` is a natural transformation such that
for every `j : Fin D.m`, `η.app (injEnv D j)` fits into a short exact sequence in `𝒳`.
Then `η` admits a natural retraction `ρ : Θ' ⟶ Θ` with `η ≫ ρ = 𝟙 Θ`. -/
theorem injFunctor_natRetraction (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)}
    (Θ Θ' : RightMod Λ ⥤ RightMod Λ) [Θ.Additive] [Θ.Linear k] [Θ'.Additive] [Θ'.Linear k]
    (hΘ_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map Θ).ShortExact)
    (hΘ_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (Θ.obj M))
    (η : Θ ⟶ Θ')
    (hη_inf : ∀ j : Fin D.m, ∃ (Q : RightMod Λ) (q : Θ'.obj (injEnv D j) ⟶ Q)
      (h : η.app (injEnv D j) ≫ q = 0),
      (ShortComplex.mk (η.app (injEnv D j)) q h).ShortExact ∧
      𝒳 (Θ'.obj (injEnv D j)) ∧ 𝒳 Q) :
    ∃ ρ : Θ' ⟶ Θ, η ≫ ρ = 𝟙 Θ := by
  choose t ht using injFunctor_exists_retraction_socle D Θ hΘ_exact hΘ_inj
  have hExt : ∀ j : Fin D.m, ∃ t' : Θ'.obj (injEnv D j) ⟶ Θ.obj (simpleRight D j),
      η.app (injEnv D j) ≫ t' = t j := by
    intro j
    obtain ⟨Q, q, hzero, hSE, hX₂, hQ⟩ := hη_inf j
    exact (hΘ_inj (simpleRight D j)).2 (ShortComplex.mk (η.app (injEnv D j)) q hzero)
      hSE (hΘ_inj _).1 hX₂ hQ (t j)
  choose t' ht' using hExt
  let U : Fin D.m → RightMod Λ := fun j => Θ.obj (simpleRight D j)
  let ξ := biproductDualYonedaNat D Θ U t
  let ξ' := biproductDualYonedaNat D Θ' U t'
  have : IsIso ξ := isIso_biproductDualYonedaNat D Θ hΘ_exact t ht
  have hcomp : η ≫ ξ' = ξ := by
    rw [comp_biproductDualYonedaNat]
    congr 1; funext j; exact ht' j
  refine ⟨ξ' ≫ inv ξ, ?_⟩
  rw [← Category.assoc, hcomp, IsIso.hom_inv_id]

end DualHomModule

end ExactCategoriesProjectiveInjective.Reduction
