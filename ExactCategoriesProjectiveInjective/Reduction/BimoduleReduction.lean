module

public import ExactCategoriesProjectiveInjective.Bimodule.TraceTheorem
public import ExactCategoriesProjectiveInjective.Reduction.InjFunctors

/-!
# Section 4 & Theorem 5.14: Bimodule reduction and the resolving `K₀` rank theorem

This file formalizes Section 4 and Theorem 5.14 of the paper:
1. **Definition 4.1 (`BimodOfFunctor`)**: for `N = Λ ⊞ I` and `Γ = End N`, every `k`-linear
   endofunctor `F` of `RightMod Λ` defines a finite-dimensional `Γ`-bimodule
   `B_F = Hom_Λ(N, F N)` with `a • b = b ≫ F(a)` and `op c • b = c ≫ b`.
2. **Splitness of `Γ = End N`** (`isSplitAlgebra_end_N`): via `isSplitAlgebra_end_of_isSplitEnd`.
3. **Yoneda equivalences on `InAdd N`**: `PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isRightProj Γ)`
   and `PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isLeftProj Γ)`, with tensor identifications
   `YonR X ⊗_Γ B_F ≃ₗ[Γᵐᵒᵖ] YonR (F X)` and `B_F ⊗_Γ YonL X ≃ₗ[Γ] (X ⟶ F N)`.
4. **Proposition 4.2**: `B_YY` and `B = B_XX` are biprojective `Γ`-bimodules,
   `tr(rightMatrix B_YY) = tr(YY_* | K₀^sp(ℐ(𝒳)))`,
   `tr(leftMatrix B_YY) = tr(YY_* | K₀(mod Λ))`, and
   `rank K₀(𝒳) - |Λ| = tr(leftMatrix B) - tr(rightMatrix B)`.
5. **Proposition 4.4**: the contractions `εL, εR : B ⊗_Γ B → B` are stably invertible modulo
   projective `Γ`-bimodules (`IsStablyIso k Γ εL` and `IsStablyIso k Γ εR`).
6. **Theorem 5.14 (`resolvingCountingSplit_main`)**: combining Proposition 4.2, Proposition 4.4, and
   the all-characteristic Bimodule Trace Theorem (`trace_leftMatrix_eq_rightMatrix`) proves that
   `𝒳` has an injective cogenerator `I` and `SubcatExactK0 𝒳 ≃+ (Fin D.m → ℤ)` where
   `D.m = Nat.card (SubcatIndClasses (isRightProj Λ))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Modules ExactCategoriesProjectiveInjective.Approximations ExactCategoriesProjectiveInjective.Bimodule
open scoped TensorProduct ZeroObject ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod

namespace ExactCategoriesProjectiveInjective.Reduction

universe u

/-! ### 1. Endomorphism bimodules `BimodOfFunctor` and Yoneda modules `YonR`, `YonL` -/

section YonedaAndBimod

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- The `(End N)`-bimodule `B_F := (N ⟶ F.obj N)` associated to an endofunctor `F` of
`RightMod Λ`, with actions `a • ⟨b⟩ = ⟨b ≫ F.map a.asHom⟩` and `op c • ⟨b⟩ = ⟨c.asHom ≫ b⟩`. -/
structure BimodOfFunctor (N : RightMod Λ) (F : RightMod Λ ⥤ RightMod Λ) where
  val : N ⟶ F.obj N

namespace BimodOfFunctor

variable {N : RightMod Λ} {F : RightMod Λ ⥤ RightMod Λ}

@[ext]
theorem ext {x y : BimodOfFunctor N F} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h

instance : AddCommGroup (BimodOfFunctor N F) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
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

noncomputable instance : Module k (BimodOfFunctor N F) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

instance : Module.Finite k (BimodOfFunctor N F) := by
  let e : BimodOfFunctor N F ≃ₗ[k] (N ⟶ F.obj N) :=
    { toFun := BimodOfFunctor.val, invFun := BimodOfFunctor.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

noncomputable instance [F.Additive] : Module (End N) (BimodOfFunctor N F) where
  smul a x := ⟨x.val ≫ F.map a.asHom⟩
  one_smul x := ext (by change x.val ≫ F.map (𝟙 N) = x.val; rw [F.map_id, Category.comp_id])
  mul_smul a b x := ext (by
    change x.val ≫ F.map (b.asHom ≫ a.asHom) = (x.val ≫ F.map b.asHom) ≫ F.map a.asHom
    rw [F.map_comp, Category.assoc])
  smul_zero a := ext (Limits.zero_comp)
  smul_add a x y := ext (Preadditive.add_comp _ _ _ _ _ _)
  add_smul a b x := ext (by
    change x.val ≫ F.map (a.asHom + b.asHom) = x.val ≫ F.map a.asHom + x.val ≫ F.map b.asHom
    rw [F.map_add, Preadditive.comp_add])
  zero_smul x := ext (by change x.val ≫ F.map 0 = 0; rw [F.map_zero, Limits.comp_zero])

noncomputable instance : Module (End N)ᵐᵒᵖ (BimodOfFunctor N F) where
  smul c x := ⟨c.unop.asHom ≫ x.val⟩
  one_smul x := ext (Category.id_comp x.val)
  mul_smul c₁ c₂ x := ext (Category.assoc c₁.unop.asHom c₂.unop.asHom x.val)
  smul_zero _ := ext Limits.comp_zero
  smul_add _ _ _ := ext (Preadditive.comp_add _ _ _ _ _ _)
  add_smul _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul _ := ext Limits.zero_comp

instance [F.Additive] : SMulCommClass (End N) (End N)ᵐᵒᵖ (BimodOfFunctor N F) where
  smul_comm a c x := ext (Category.assoc c.unop.asHom x.val (F.map a.asHom)).symm

instance [F.Additive] [F.Linear k] : IsScalarTower k (End N) (BimodOfFunctor N F) where
  smul_assoc c a x := ext (by
    change x.val ≫ F.map (c • a.asHom) = c • (x.val ≫ F.map a.asHom)
    rw [F.map_smul, Linear.comp_smul])

instance : IsScalarTower k (End N)ᵐᵒᵖ (BimodOfFunctor N F) where
  smul_assoc c a x := ext (Linear.smul_comp _ _ _ c a.unop.asHom x.val)

end BimodOfFunctor

/-- Right `(End N)`-module `(N ⟶ X)` with `op c • u = c.asHom ≫ u`. -/
structure YonRMod (N X : RightMod Λ) where
  val : N ⟶ X

namespace YonRMod

variable {N X : RightMod Λ}

@[ext]
theorem ext {u v : YonRMod N X} (h : u.val = v.val) : u = v := by
  cases u; cases v; exact congrArg mk h

instance : AddCommGroup (YonRMod N X) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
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

noncomputable instance : Module k (YonRMod N X) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

noncomputable instance : Module (End N)ᵐᵒᵖ (YonRMod N X) where
  smul c u := ⟨c.unop.asHom ≫ u.val⟩
  one_smul u := ext (Category.id_comp u.val)
  mul_smul c₁ c₂ u := ext (Category.assoc c₁.unop.asHom c₂.unop.asHom u.val)
  smul_zero _ := ext Limits.comp_zero
  smul_add _ _ _ := ext (Preadditive.comp_add _ _ _ _ _ _)
  add_smul _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul _ := ext Limits.zero_comp

instance : IsScalarTower k (End N)ᵐᵒᵖ (YonRMod N X) where
  smul_assoc c a u := ext (Linear.smul_comp _ _ _ c a.unop.asHom u.val)

instance : Module.Finite k (YonRMod N X) := by
  let e : YonRMod N X ≃ₗ[k] (N ⟶ X) :=
    { toFun := YonRMod.val, invFun := YonRMod.mk, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

theorem finite (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ] :
    Module.Finite (End N)ᵐᵒᵖ (YonRMod N X) :=
  Module.Finite.of_restrictScalars_finite k (End N)ᵐᵒᵖ _

end YonRMod

/-- Left `(End N)`-module `(X ⟶ N)` with `a • v = v ≫ a.asHom`. -/
structure YonLMod (N X : RightMod Λ) where
  val : X ⟶ N

namespace YonLMod

variable {N X : RightMod Λ}

@[ext]
theorem ext {u v : YonLMod N X} (h : u.val = v.val) : u = v := by
  cases u; cases v; exact congrArg mk h

instance : AddCommGroup (YonLMod N X) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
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

noncomputable instance : Module k (YonLMod N X) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

noncomputable instance : Module (End N) (YonLMod N X) where
  smul a u := ⟨u.val ≫ a.asHom⟩
  one_smul u := ext (Category.comp_id u.val)
  mul_smul a b u := ext (Category.assoc u.val b.asHom a.asHom)
  smul_zero _ := ext Limits.zero_comp
  smul_add _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  add_smul _ _ _ := ext (Preadditive.comp_add _ _ _ _ _ _)
  zero_smul _ := ext Limits.comp_zero

instance : IsScalarTower k (End N) (YonLMod N X) where
  smul_assoc c a u := ext (Linear.comp_smul _ _ _ u.val c a.asHom)

instance : Module.Finite k (YonLMod N X) := by
  let e : YonLMod N X ≃ₗ[k] (X ⟶ N) :=
    { toFun := YonLMod.val, invFun := YonLMod.mk, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

theorem finite (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ] :
    Module.Finite (End N) (YonLMod N X) :=
  Module.Finite.of_restrictScalars_finite k (End N) _

end YonLMod

/-- Finite-dimensionality of `End N` over `k`. -/
theorem module_finite_end (N : RightMod Λ) : Module.Finite k (End N) := by
  let e : End N ≃ₗ[k] (N ⟶ N) :=
    { toFun := End.asHom, invFun := End.of, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

/-- Right `(End N)`-module functor `YonR k N : RightMod Λ ⥤ RightMod (End N)`. -/
noncomputable def yonRFunctor (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) : RightMod Λ ⥤ RightMod (End N) where
  obj X :=
    letI : Module.Finite (End N)ᵐᵒᵖ (YonRMod N X) := YonRMod.finite k
    FGModuleCat.of (End N)ᵐᵒᵖ (YonRMod N X)
  map {X Y} f :=
    letI : Module.Finite (End N)ᵐᵒᵖ (YonRMod N X) := YonRMod.finite k
    letI : Module.Finite (End N)ᵐᵒᵖ (YonRMod N Y) := YonRMod.finite k
    FGModuleCat.ofHom
      { toFun := fun u => ⟨u.val ≫ f⟩
        map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
        map_smul' := fun c u => YonRMod.ext (Category.assoc c.unop.asHom u.val f).symm }
  map_id _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u; exact YonRMod.ext (Category.comp_id _)
  map_comp _ _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact YonRMod.ext (Category.assoc _ _ _).symm

/-- Contravariant left `(End N)`-module functor `YonL k N : (RightMod Λ)ᵒᵖ ⥤ LeftMod (End N)`. -/
noncomputable def yonLFunctor (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) : (RightMod Λ)ᵒᵖ ⥤ LeftMod (End N) where
  obj X :=
    letI : Module.Finite (End N) (YonLMod N X.unop) := YonLMod.finite k
    FGModuleCat.of (End N) (YonLMod N X.unop)
  map {X Y} f :=
    letI : Module.Finite (End N) (YonLMod N X.unop) := YonLMod.finite k
    letI : Module.Finite (End N) (YonLMod N Y.unop) := YonLMod.finite k
    FGModuleCat.ofHom
      { toFun := fun u => ⟨f.unop ≫ u.val⟩
        map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
        map_smul' := fun a u => YonLMod.ext (Category.assoc f.unop u.val a.asHom).symm }
  map_id _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u; exact YonLMod.ext (Category.id_comp _)
  map_comp _ _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact YonLMod.ext (Category.assoc _ _ _)

/-- `YonRMod N N ≃ₗ[(End N)ᵐᵒᵖ] (End N)ᵐᵒᵖ`. -/
noncomputable def yonRModSelfEquiv (N : RightMod Λ) : YonRMod N N ≃ₗ[(End N)ᵐᵒᵖ] (End N)ᵐᵒᵖ where
  toFun u := MulOpposite.op (End.of u.val)
  invFun a := ⟨a.unop.asHom⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c u := by
    change MulOpposite.op (End.of (c.unop.asHom ≫ u.val)) = c * MulOpposite.op (End.of u.val)
    rfl

/-- `YonLMod N N ≃ₗ[End N] End N`. -/
noncomputable def yonLModSelfEquiv (N : RightMod Λ) : YonLMod N N ≃ₗ[End N] End N where
  toFun u := End.of u.val
  invFun a := ⟨a.asHom⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `YonRMod N (finPower N n) ≃ₗ[(End N)ᵐᵒᵖ] (Fin n → (End N)ᵐᵒᵖ)`. -/
noncomputable def yonRModFinPowerEquiv (N : RightMod Λ) :
    ∀ n : ℕ, YonRMod N (finPower N n) ≃ₗ[(End N)ᵐᵒᵖ] (Fin n → (End N)ᵐᵒᵖ)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun u => YonRMod.ext ((isZero_zero _).eq_of_tgt _ _)
      right_inv := fun v => funext fun i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim0
      map_smul' := fun _ _ => funext fun i => i.elim0 }
  | n + 1 => by
    let ih := yonRModFinPowerEquiv N n
    let eBip : YonRMod N (finPower N n ⊞ N) ≃ₗ[(End N)ᵐᵒᵖ] (Fin (n + 1) → (End N)ᵐᵒᵖ) :=
      { toFun := fun u => Fin.snoc (α := fun _ => (End N)ᵐᵒᵖ)
          (ih ⟨u.val ≫ biprod.fst⟩) (yonRModSelfEquiv N ⟨u.val ≫ biprod.snd⟩)
        invFun := fun v => ⟨biprod.lift (ih.symm (Fin.init v)).val
          ((yonRModSelfEquiv N).symm (v (Fin.last n))).val⟩
        left_inv := fun u => by
          apply YonRMod.ext
          apply biprod.hom_ext
          · rw [biprod.lift_fst]
            have hinit : Fin.init (Fin.snoc (α := fun _ => (End N)ᵐᵒᵖ)
                (ih ⟨u.val ≫ biprod.fst⟩) (yonRModSelfEquiv N ⟨u.val ≫ biprod.snd⟩)) =
                ih ⟨u.val ≫ biprod.fst⟩ := by ext j; simp
            rw [hinit, ih.symm_apply_apply]
          · rw [biprod.lift_snd]
            dsimp only
            have hlast : Fin.snoc (α := fun _ => (End N)ᵐᵒᵖ)
                (ih ⟨u.val ≫ biprod.fst⟩) (yonRModSelfEquiv N ⟨u.val ≫ biprod.snd⟩) (Fin.last n) =
                yonRModSelfEquiv N ⟨u.val ≫ biprod.snd⟩ := by simp
            rw [hlast, (yonRModSelfEquiv N).symm_apply_apply]
        right_inv := fun v => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            have h1 : (⟨biprod.lift (ih.symm (Fin.init v)).val
                ((yonRModSelfEquiv N).symm (v (Fin.last n))).val ≫ biprod.snd⟩ : YonRMod N N) =
                (yonRModSelfEquiv N).symm (v (Fin.last n)) := YonRMod.ext (biprod.lift_snd _ _)
            rw [h1, (yonRModSelfEquiv N).apply_symm_apply]
          · simp only [Fin.snoc_castSucc]
            have h1 : (⟨biprod.lift (ih.symm (Fin.init v)).val
                ((yonRModSelfEquiv N).symm (v (Fin.last n))).val ≫ biprod.fst⟩ :
                YonRMod N (finPower N n)) = ih.symm (Fin.init v) := YonRMod.ext (biprod.lift_fst _ _)
            rw [h1, ih.apply_symm_apply]; rfl
        map_add' := fun u₁ u₂ => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, Pi.add_apply]
            have h1 : (⟨(u₁ + u₂).val ≫ biprod.snd⟩ : YonRMod N N) =
                ⟨u₁.val ≫ biprod.snd⟩ + ⟨u₂.val ≫ biprod.snd⟩ :=
              YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
            rw [h1, map_add]
          · simp only [Fin.snoc_castSucc, Pi.add_apply]
            have h1 : (⟨(u₁ + u₂).val ≫ biprod.fst⟩ : YonRMod N (finPower N n)) =
                ⟨u₁.val ≫ biprod.fst⟩ + ⟨u₂.val ≫ biprod.fst⟩ :=
              YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
            rw [h1, map_add, Pi.add_apply]
        map_smul' := fun c u => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, Pi.smul_apply, RingHom.id_apply]
            have h1 : (⟨(c • u).val ≫ biprod.snd⟩ : YonRMod N N) =
                c • ⟨u.val ≫ biprod.snd⟩ := YonRMod.ext (Category.assoc _ _ _)
            exact (congrArg (yonRModSelfEquiv N) h1).trans ((yonRModSelfEquiv N).map_smul c _)
          · simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
            have h1 : (⟨(c • u).val ≫ biprod.fst⟩ : YonRMod N (finPower N n)) =
                c • ⟨u.val ≫ biprod.fst⟩ := YonRMod.ext (Category.assoc _ _ _)
            exact congrFun ((congrArg ih h1).trans (ih.map_smul c _)) j }
    exact eBip

/-- `YonLMod N (finPower N n) ≃ₗ[End N] (Fin n → End N)`. -/
noncomputable def yonLModFinPowerEquiv (N : RightMod Λ) :
    ∀ n : ℕ, YonLMod N (finPower N n) ≃ₗ[End N] (Fin n → End N)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun u => YonLMod.ext ((isZero_zero _).eq_of_src _ _)
      right_inv := fun v => funext fun i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim0
      map_smul' := fun _ _ => funext fun i => i.elim0 }
  | n + 1 => by
    let ih := yonLModFinPowerEquiv N n
    let eBip : YonLMod N (finPower N n ⊞ N) ≃ₗ[End N] (Fin (n + 1) → End N) :=
      { toFun := fun u => Fin.snoc (α := fun _ => End N)
          (ih ⟨biprod.inl ≫ u.val⟩) (yonLModSelfEquiv N ⟨biprod.inr ≫ u.val⟩)
        invFun := fun v => ⟨biprod.desc (ih.symm (Fin.init v)).val
          ((yonLModSelfEquiv N).symm (v (Fin.last n))).val⟩
        left_inv := fun u => by
          apply YonLMod.ext
          apply biprod.hom_ext'
          · rw [biprod.inl_desc]
            have hinit : Fin.init (Fin.snoc (α := fun _ => End N)
                (ih ⟨biprod.inl ≫ u.val⟩) (yonLModSelfEquiv N ⟨biprod.inr ≫ u.val⟩)) =
                ih ⟨biprod.inl ≫ u.val⟩ := by ext j; simp
            rw [hinit, ih.symm_apply_apply]
          · rw [biprod.inr_desc]
            dsimp only
            have hlast : Fin.snoc (α := fun _ => End N)
                (ih ⟨biprod.inl ≫ u.val⟩) (yonLModSelfEquiv N ⟨biprod.inr ≫ u.val⟩) (Fin.last n) =
                yonLModSelfEquiv N ⟨biprod.inr ≫ u.val⟩ := by simp
            rw [hlast, (yonLModSelfEquiv N).symm_apply_apply]
        right_inv := fun v => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            have h1 : (⟨biprod.inr ≫ biprod.desc (ih.symm (Fin.init v)).val
                ((yonLModSelfEquiv N).symm (v (Fin.last n))).val⟩ : YonLMod N N) =
                (yonLModSelfEquiv N).symm (v (Fin.last n)) := YonLMod.ext (biprod.inr_desc _ _)
            rw [h1, (yonLModSelfEquiv N).apply_symm_apply]
          · simp only [Fin.snoc_castSucc]
            have h1 : (⟨biprod.inl ≫ biprod.desc (ih.symm (Fin.init v)).val
                ((yonLModSelfEquiv N).symm (v (Fin.last n))).val⟩ :
                YonLMod N (finPower N n)) = ih.symm (Fin.init v) := YonLMod.ext (biprod.inl_desc _ _)
            rw [h1, ih.apply_symm_apply]; rfl
        map_add' := fun u₁ u₂ => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, Pi.add_apply]
            have h1 : (⟨biprod.inr ≫ (u₁ + u₂).val⟩ : YonLMod N N) =
                ⟨biprod.inr ≫ u₁.val⟩ + ⟨biprod.inr ≫ u₂.val⟩ :=
              YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
            rw [h1, map_add]
          · simp only [Fin.snoc_castSucc, Pi.add_apply]
            have h1 : (⟨biprod.inl ≫ (u₁ + u₂).val⟩ : YonLMod N (finPower N n)) =
                ⟨biprod.inl ≫ u₁.val⟩ + ⟨biprod.inl ≫ u₂.val⟩ :=
              YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
            rw [h1, map_add, Pi.add_apply]
        map_smul' := fun a u => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, Pi.smul_apply, RingHom.id_apply]
            have h1 : (⟨biprod.inr ≫ (a • u).val⟩ : YonLMod N N) =
                a • ⟨biprod.inr ≫ u.val⟩ :=
              YonLMod.ext (by
                change biprod.inr ≫ (u.val ≫ a.asHom) = (biprod.inr ≫ u.val) ≫ a.asHom
                exact (Category.assoc _ _ _).symm)
            exact (congrArg (yonLModSelfEquiv N) h1).trans ((yonLModSelfEquiv N).map_smul a _)
          · simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
            have h1 : (⟨biprod.inl ≫ (a • u).val⟩ : YonLMod N (finPower N n)) =
                a • ⟨biprod.inl ≫ u.val⟩ :=
              YonLMod.ext (by
                change biprod.inl ≫ (u.val ≫ a.asHom) = (biprod.inl ≫ u.val) ≫ a.asHom
                exact (Category.assoc _ _ _).symm)
            exact congrFun ((congrArg ih h1).trans (ih.map_smul a _)) j }
    exact eBip

/-- Helper to build an isomorphism in `FGModuleCat R` from an isomorphism of underlying `ModuleCat R` objects. -/
def fgIsoMk {R : Type u} [Ring R] {X Y : FGModuleCat.{u} R} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := FGModuleCat.hom_ext (congrArg ModuleCat.Hom.hom e.hom_inv_id)
  inv_hom_id := FGModuleCat.hom_ext (congrArg ModuleCat.Hom.hom e.inv_hom_id)

/-- For `X ∈ InAdd N`, `YonRMod N X` is projective as a right `End N`-module. -/
theorem yonRMod_projective (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    Module.Projective (End N)ᵐᵒᵖ (YonRMod N X) := by
  obtain ⟨n, ⟨r⟩⟩ := hX
  let e := yonRModFinPowerEquiv N n
  let fi : YonRMod N X →ₗ[(End N)ᵐᵒᵖ] YonRMod N (finPower N n) :=
    { toFun := fun u => ⟨u.val ≫ r.i⟩
      map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun c u => YonRMod.ext (Category.assoc c.unop.asHom u.val r.i).symm }
  let fr : YonRMod N (finPower N n) →ₗ[(End N)ᵐᵒᵖ] YonRMod N X :=
    { toFun := fun u => ⟨u.val ≫ r.r⟩
      map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun c u => YonRMod.ext (Category.assoc c.unop.asHom u.val r.r).symm }
  let s : YonRMod N X →ₗ[(End N)ᵐᵒᵖ] (Fin n → (End N)ᵐᵒᵖ) := e.toLinearMap.comp fi
  let p : (Fin n → (End N)ᵐᵒᵖ) →ₗ[(End N)ᵐᵒᵖ] YonRMod N X := fr.comp e.symm.toLinearMap
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext; intro u
    change (⟨(e.symm (e ⟨u.val ≫ r.i⟩)).val ≫ r.r⟩ : YonRMod N X) = u
    rw [e.symm_apply_apply]
    exact YonRMod.ext (by rw [Category.assoc, r.retract, Category.comp_id])
  exact Module.Projective.of_split s p hps

/-- For `X ∈ InAdd N`, `YonLMod N X` is projective as a left `End N`-module. -/
theorem yonLMod_projective (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    Module.Projective (End N) (YonLMod N X) := by
  obtain ⟨n, ⟨r⟩⟩ := hX
  let e := yonLModFinPowerEquiv N n
  let fr : YonLMod N X →ₗ[End N] YonLMod N (finPower N n) :=
    { toFun := fun u => ⟨r.r ≫ u.val⟩
      map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun a u => YonLMod.ext (Category.assoc r.r u.val a.asHom).symm }
  let fi : YonLMod N (finPower N n) →ₗ[End N] YonLMod N X :=
    { toFun := fun u => ⟨r.i ≫ u.val⟩
      map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun a u => YonLMod.ext (Category.assoc r.i u.val a.asHom).symm }
  let s : YonLMod N X →ₗ[End N] (Fin n → End N) := e.toLinearMap.comp fr
  let p : (Fin n → End N) →ₗ[End N] YonLMod N X := fi.comp e.symm.toLinearMap
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext; intro u
    change (⟨r.i ≫ (e.symm (e ⟨r.r ≫ u.val⟩)).val⟩ : YonLMod N X) = u
    rw [e.symm_apply_apply]
    exact YonLMod.ext (by rw [← Category.assoc, r.retract, Category.id_comp])
  exact Module.Projective.of_split s p hps

/-- For `X ∈ InAdd N`, `(yonRFunctor k N).obj X` is in `isRightProj (End N)`. -/
theorem yonRFunctor_isRightProj (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    isRightProj (End N) ((yonRFunctor k N).obj X) := by
  have : Module.Finite k (End N) := module_finite_end N
  have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  let _ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  have : Module.Projective (End N)ᵐᵒᵖ ((yonRFunctor k N).obj X).obj := yonRMod_projective N hX
  exact fgModuleCat_projective_of_module_projective ((yonRFunctor k N).obj X)

/-- For `X ∈ InAdd N`, `(yonLFunctor k N).obj (Opposite.op X)` is in `isLeftProj (End N)`. -/
theorem yonLFunctor_isLeftProj (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    isLeftProj (End N) ((yonLFunctor k N).obj (Opposite.op X)) := by
  have : Module.Finite k (End N) := module_finite_end N
  let _ := IsNoetherianRing.of_finite k (End N)
  have : Module.Projective (End N) ((yonLFunctor k N).obj (Opposite.op X)).obj :=
    yonLMod_projective N hX
  exact fgModuleCat_projective_of_module_projective ((yonLFunctor k N).obj (Opposite.op X))

/-- `yonRFunctor N` is fully faithful on `InAdd N`: for `X ∈ InAdd N` and any `Y : RightMod Λ`,
`(X ⟶ Y) ≃ₗ[k] ((yonRFunctor k N).obj X ⟶ (yonRFunctor k N).obj Y)`. -/
theorem yonRFunctor_map_bijective (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X)
    (Y : RightMod Λ) :
    Function.Bijective (fun f : X ⟶ Y => (yonRFunctor k N).map f) := by
  have hSelf : ∀ Z : RightMod Λ, Function.Bijective (fun f : N ⟶ Z => (yonRFunctor k N).map f) := by
    intro Z
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ⟨(φ.hom.hom ⟨𝟙 N⟩).val, ?_⟩⟩
    · have h1 := congrArg (fun g : (yonRFunctor k N).obj N ⟶ (yonRFunctor k N).obj Z =>
        (g.hom.hom ⟨𝟙 N⟩).val) hf
      change 𝟙 N ≫ f₁ = 𝟙 N ≫ f₂ at h1
      simpa using h1
    · apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      apply YonRMod.ext
      have hsm : u = MulOpposite.op (End.of u.val) • (⟨𝟙 N⟩ : YonRMod N N) :=
        YonRMod.ext (Category.comp_id u.val).symm
      calc u.val ≫ (φ.hom.hom ⟨𝟙 N⟩).val
          = (MulOpposite.op (End.of u.val) • φ.hom.hom ⟨𝟙 N⟩).val := rfl
        _ = (φ.hom.hom (MulOpposite.op (End.of u.val) • ⟨𝟙 N⟩)).val :=
            congrArg YonRMod.val (φ.hom.hom.map_smul (MulOpposite.op (End.of u.val)) ⟨𝟙 N⟩).symm
        _ = (φ.hom.hom u).val := congrArg (fun x => (φ.hom.hom x).val) hsm.symm
  have hBip : ∀ {A B : RightMod Λ},
      Function.Bijective (fun f : A ⟶ Y => (yonRFunctor k N).map f) →
      Function.Bijective (fun f : B ⟶ Y => (yonRFunctor k N).map f) →
      Function.Bijective (fun f : A ⊞ B ⟶ Y => (yonRFunctor k N).map f) := by
    intro A B hA hB
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
    · apply biprod.hom_ext'
      · exact hA.1 (by
          dsimp only at hf
          change (yonRFunctor k N).map (biprod.inl ≫ f₁) = (yonRFunctor k N).map (biprod.inl ≫ f₂)
          rw [(yonRFunctor k N).map_comp, (yonRFunctor k N).map_comp, hf])
      · exact hB.1 (by
          dsimp only at hf
          change (yonRFunctor k N).map (biprod.inr ≫ f₁) = (yonRFunctor k N).map (biprod.inr ≫ f₂)
          rw [(yonRFunctor k N).map_comp, (yonRFunctor k N).map_comp, hf])
    · obtain ⟨f₁, hf₁⟩ := hA.2 ((yonRFunctor k N).map biprod.inl ≫ φ)
      obtain ⟨f₂, hf₂⟩ := hB.2 ((yonRFunctor k N).map biprod.inr ≫ φ)
      refine ⟨biprod.desc f₁ f₂, ?_⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      have hu : u = ((yonRFunctor k N).map biprod.inl).hom.hom ⟨u.val ≫ biprod.fst⟩ +
          ((yonRFunctor k N).map biprod.inr).hom.hom ⟨u.val ≫ biprod.snd⟩ := by
        apply YonRMod.ext
        change u.val = (u.val ≫ biprod.fst) ≫ biprod.inl + (u.val ≫ biprod.snd) ≫ biprod.inr
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
      conv_lhs => rw [hu]
      conv_rhs => rw [hu]
      rw [map_add, map_add]
      have h1 : ((yonRFunctor k N).map (biprod.desc f₁ f₂)).hom.hom
          (((yonRFunctor k N).map biprod.inl).hom.hom ⟨u.val ≫ biprod.fst⟩) =
          φ.hom.hom (((yonRFunctor k N).map biprod.inl).hom.hom ⟨u.val ≫ biprod.fst⟩) := by
        have hcomp : (yonRFunctor k N).map biprod.inl ≫ (yonRFunctor k N).map (biprod.desc f₁ f₂) =
            (yonRFunctor k N).map biprod.inl ≫ φ := by
          rw [← (yonRFunctor k N).map_comp, biprod.inl_desc]; exact hf₁
        exact congrArg (fun g : (yonRFunctor k N).obj A ⟶ (yonRFunctor k N).obj Y =>
          g.hom.hom ⟨u.val ≫ biprod.fst⟩) hcomp
      have h2 : ((yonRFunctor k N).map (biprod.desc f₁ f₂)).hom.hom
          (((yonRFunctor k N).map biprod.inr).hom.hom ⟨u.val ≫ biprod.snd⟩) =
          φ.hom.hom (((yonRFunctor k N).map biprod.inr).hom.hom ⟨u.val ≫ biprod.snd⟩) := by
        have hcomp : (yonRFunctor k N).map biprod.inr ≫ (yonRFunctor k N).map (biprod.desc f₁ f₂) =
            (yonRFunctor k N).map biprod.inr ≫ φ := by
          rw [← (yonRFunctor k N).map_comp, biprod.inr_desc]; exact hf₂
        exact congrArg (fun g : (yonRFunctor k N).obj B ⟶ (yonRFunctor k N).obj Y =>
          g.hom.hom ⟨u.val ≫ biprod.snd⟩) hcomp
      rw [h1, h2]
  have hPow : ∀ n : ℕ, Function.Bijective (fun f : finPower N n ⟶ Y => (yonRFunctor k N).map f) := by
    intro n
    induction n with
    | zero =>
      dsimp only [finPower]
      refine ⟨fun f₁ f₂ _ => (isZero_zero _).eq_of_src f₁ f₂, fun φ => ⟨0, ?_⟩⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      have hu : u = 0 := YonRMod.ext ((isZero_zero _).eq_of_tgt _ _)
      rw [hu, map_zero, map_zero]
    | succ n ih => exact hBip ih (hSelf Y)
  obtain ⟨n, ⟨r⟩⟩ := hX
  refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
  · dsimp only at hf
    have h1 : (yonRFunctor k N).map (r.r ≫ f₁) = (yonRFunctor k N).map (r.r ≫ f₂) := by
      rw [(yonRFunctor k N).map_comp, (yonRFunctor k N).map_comp, hf]
    have h2 : r.r ≫ f₁ = r.r ≫ f₂ := (hPow n).1 h1
    calc f₁ = (r.i ≫ r.r) ≫ f₁ := by rw [r.retract, Category.id_comp]
      _ = r.i ≫ (r.r ≫ f₁) := Category.assoc _ _ _
      _ = r.i ≫ (r.r ≫ f₂) := by rw [h2]
      _ = (r.i ≫ r.r) ≫ f₂ := (Category.assoc _ _ _).symm
      _ = f₂ := by rw [r.retract, Category.id_comp]
  · obtain ⟨g, hg⟩ := (hPow n).2 ((yonRFunctor k N).map r.r ≫ φ)
    refine ⟨r.i ≫ g, ?_⟩
    change (yonRFunctor k N).map (r.i ≫ g) = φ
    rw [(yonRFunctor k N).map_comp, show (yonRFunctor k N).map g = _ from hg,
      ← Category.assoc, ← (yonRFunctor k N).map_comp, r.retract, (yonRFunctor k N).map_id,
      Category.id_comp]

/-- `yonLFunctor N` is fully faithful on `InAdd N`: for `X ∈ InAdd N` and any `Y : RightMod Λ`,
`(Y ⟶ X) ≃ₗ[k] ((yonLFunctor k N).obj (Opposite.op X) ⟶ (yonLFunctor k N).obj (Opposite.op Y))`. -/
theorem yonLFunctor_map_bijective (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X)
    (Y : RightMod Λ) :
    Function.Bijective (fun f : Y ⟶ X => (yonLFunctor k N).map f.op) := by
  have hSelf : ∀ Z : RightMod Λ, Function.Bijective (fun f : Z ⟶ N => (yonLFunctor k N).map f.op) := by
    intro Z
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ⟨(φ.hom.hom ⟨𝟙 N⟩).val, ?_⟩⟩
    · have h1 := congrArg (fun g : (yonLFunctor k N).obj (Opposite.op N) ⟶
        (yonLFunctor k N).obj (Opposite.op Z) => (g.hom.hom ⟨𝟙 N⟩).val) hf
      change f₁ ≫ 𝟙 N = f₂ ≫ 𝟙 N at h1
      simpa using h1
    · apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      apply YonLMod.ext
      have hsm : u = End.of u.val • (⟨𝟙 N⟩ : YonLMod N N) :=
        YonLMod.ext (Category.id_comp u.val).symm
      calc (φ.hom.hom ⟨𝟙 N⟩).val ≫ u.val
          = (End.of u.val • φ.hom.hom ⟨𝟙 N⟩).val := rfl
        _ = (φ.hom.hom (End.of u.val • ⟨𝟙 N⟩)).val :=
            congrArg YonLMod.val (φ.hom.hom.map_smul (End.of u.val) ⟨𝟙 N⟩).symm
        _ = (φ.hom.hom u).val := congrArg (fun x => (φ.hom.hom x).val) hsm.symm
  have hBip : ∀ {A B : RightMod Λ},
      Function.Bijective (fun f : Y ⟶ A => (yonLFunctor k N).map f.op) →
      Function.Bijective (fun f : Y ⟶ B => (yonLFunctor k N).map f.op) →
      Function.Bijective (fun f : Y ⟶ A ⊞ B => (yonLFunctor k N).map f.op) := by
    intro A B hA hB
    refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
    · apply biprod.hom_ext
      · exact hA.1 (by
          dsimp only at hf
          change (yonLFunctor k N).map (f₁ ≫ biprod.fst).op = (yonLFunctor k N).map (f₂ ≫ biprod.fst).op
          rw [op_comp, op_comp, (yonLFunctor k N).map_comp, (yonLFunctor k N).map_comp, hf])
      · exact hB.1 (by
          dsimp only at hf
          change (yonLFunctor k N).map (f₁ ≫ biprod.snd).op = (yonLFunctor k N).map (f₂ ≫ biprod.snd).op
          rw [op_comp, op_comp, (yonLFunctor k N).map_comp, (yonLFunctor k N).map_comp, hf])
    · obtain ⟨f₁, hf₁⟩ := hA.2 ((yonLFunctor k N).map biprod.fst.op ≫ φ)
      obtain ⟨f₂, hf₂⟩ := hB.2 ((yonLFunctor k N).map biprod.snd.op ≫ φ)
      refine ⟨biprod.lift f₁ f₂, ?_⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      have hu : u = ((yonLFunctor k N).map biprod.fst.op).hom.hom ⟨biprod.inl ≫ u.val⟩ +
          ((yonLFunctor k N).map biprod.snd.op).hom.hom ⟨biprod.inr ≫ u.val⟩ := by
        apply YonLMod.ext
        change u.val = biprod.fst ≫ (biprod.inl ≫ u.val) + biprod.snd ≫ (biprod.inr ≫ u.val)
        rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
      conv_lhs => rw [hu]
      conv_rhs => rw [hu]
      rw [map_add, map_add]
      have h1 : ((yonLFunctor k N).map (biprod.lift f₁ f₂).op).hom.hom
          (((yonLFunctor k N).map biprod.fst.op).hom.hom ⟨biprod.inl ≫ u.val⟩) =
          φ.hom.hom (((yonLFunctor k N).map biprod.fst.op).hom.hom ⟨biprod.inl ≫ u.val⟩) := by
        have hcomp : (yonLFunctor k N).map biprod.fst.op ≫ (yonLFunctor k N).map (biprod.lift f₁ f₂).op =
            (yonLFunctor k N).map biprod.fst.op ≫ φ := by
          rw [← (yonLFunctor k N).map_comp, ← op_comp, biprod.lift_fst]; exact hf₁
        exact congrArg (fun g : (yonLFunctor k N).obj (Opposite.op A) ⟶
          (yonLFunctor k N).obj (Opposite.op Y) => g.hom.hom ⟨biprod.inl ≫ u.val⟩) hcomp
      have h2 : ((yonLFunctor k N).map (biprod.lift f₁ f₂).op).hom.hom
          (((yonLFunctor k N).map biprod.snd.op).hom.hom ⟨biprod.inr ≫ u.val⟩) =
          φ.hom.hom (((yonLFunctor k N).map biprod.snd.op).hom.hom ⟨biprod.inr ≫ u.val⟩) := by
        have hcomp : (yonLFunctor k N).map biprod.snd.op ≫ (yonLFunctor k N).map (biprod.lift f₁ f₂).op =
            (yonLFunctor k N).map biprod.snd.op ≫ φ := by
          rw [← (yonLFunctor k N).map_comp, ← op_comp, biprod.lift_snd]; exact hf₂
        exact congrArg (fun g : (yonLFunctor k N).obj (Opposite.op B) ⟶
          (yonLFunctor k N).obj (Opposite.op Y) => g.hom.hom ⟨biprod.inr ≫ u.val⟩) hcomp
      rw [h1, h2]
  have hPow : ∀ n : ℕ, Function.Bijective (fun f : Y ⟶ finPower N n => (yonLFunctor k N).map f.op) := by
    intro n
    induction n with
    | zero =>
      dsimp only [finPower]
      refine ⟨fun f₁ f₂ _ => (isZero_zero _).eq_of_tgt f₁ f₂, fun φ => ⟨0, ?_⟩⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
      have hu : u = 0 := YonLMod.ext ((isZero_zero _).eq_of_src _ _)
      rw [hu, map_zero, map_zero]
    | succ n ih => exact hBip ih (hSelf Y)
  obtain ⟨n, ⟨r⟩⟩ := hX
  refine ⟨fun f₁ f₂ hf => ?_, fun φ => ?_⟩
  · dsimp only at hf
    have h1 : (yonLFunctor k N).map (f₁ ≫ r.i).op = (yonLFunctor k N).map (f₂ ≫ r.i).op := by
      rw [op_comp, op_comp, (yonLFunctor k N).map_comp, (yonLFunctor k N).map_comp, hf]
    have h2 : f₁ ≫ r.i = f₂ ≫ r.i := (hPow n).1 h1
    calc f₁ = f₁ ≫ (r.i ≫ r.r) := by rw [r.retract, Category.comp_id]
      _ = (f₁ ≫ r.i) ≫ r.r := (Category.assoc _ _ _).symm
      _ = (f₂ ≫ r.i) ≫ r.r := by rw [h2]
      _ = f₂ ≫ (r.i ≫ r.r) := Category.assoc _ _ _
      _ = f₂ := by rw [r.retract, Category.comp_id]
  · obtain ⟨g, hg⟩ := (hPow n).2 ((yonLFunctor k N).map r.i.op ≫ φ)
    refine ⟨g ≫ r.r, ?_⟩
    change (yonLFunctor k N).map (g ≫ r.r).op = φ
    rw [op_comp, (yonLFunctor k N).map_comp, show (yonLFunctor k N).map g.op = _ from hg,
      ← Category.assoc, ← (yonLFunctor k N).map_comp, ← op_comp, r.retract, op_id,
      (yonLFunctor k N).map_id, Category.id_comp]

/-- `yonRFunctor N` is essentially surjective from `InAdd N` onto `isRightProj (End N)`. -/
theorem yonRFunctor_essSurj_isRightProj (N : RightMod Λ)
    (P : RightMod (End N)) (hP : isRightProj (End N) P) :
    ∃ (X : RightMod Λ), InAdd N X ∧ Nonempty ((yonRFunctor k N).obj X ≅ P) := by
  have : Module.Finite k (End N) := module_finite_end N
  have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  let _ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have hPmod : Module.Projective (End N)ᵐᵒᵖ P.obj := module_projective_of_fgModuleCat_projective P hP
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := (End N)ᵐᵒᵖ) (M := P.obj)
  let n := s.card
  let eIdx : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let surj : (Fin n → (End N)ᵐᵒᵖ) →ₗ[(End N)ᵐᵒᵖ] P.obj :=
    { toFun := fun v => ∑ i : Fin n, v i • (eIdx i).1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_smul] }
  have hsurj : Function.Surjective surj := by
    intro x
    have hx : x ∈ Submodule.span (End N)ᵐᵒᵖ (s : Set P.obj) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => c (eIdx i), ?_⟩
    change ∑ i : Fin n, c (eIdx i) • (eIdx i).1 = Finsupp.linearCombination _ (fun x : s => x.1) c
    rw [Finsupp.linearCombination_apply]
    change _ = c.sum (fun x a => a • x.1)
    rw [Finsupp.sum_fintype c (fun x a => a • x.1) (fun _ => zero_smul _ _)]
    exact Fintype.sum_equiv eIdx (fun i => c (eIdx i) • (eIdx i).1) (fun x => c x • x.1) (fun _ => rfl)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surj LinearMap.id hsurj
  let eFP := yonRModFinPowerEquiv N n
  have : Module.Finite (End N)ᵐᵒᵖ (YonRMod N (finPower N n)) := YonRMod.finite k
  let pHom : (yonRFunctor k N).obj (finPower N n) ⟶ P := FGModuleCat.ofHom (surj.comp eFP.toLinearMap)
  let sHom : P ⟶ (yonRFunctor k N).obj (finPower N n) := FGModuleCat.ofHom (eFP.symm.toLinearMap.comp sec)
  have hsp : sHom ≫ pHom = 𝟙 P := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    change surj (eFP (eFP.symm (sec x))) = x
    rw [eFP.apply_symm_apply]; exact LinearMap.congr_fun hsec x
  let idemP : (yonRFunctor k N).obj (finPower N n) ⟶ (yonRFunctor k N).obj (finPower N n) := pHom ≫ sHom
  have hidemP : idemP ≫ idemP = idemP := by
    dsimp only [idemP]; rw [Category.assoc, reassoc_of% hsp]
  have hFP_mem : InAdd N (finPower N n) := ⟨n, ⟨Retract.refl _⟩⟩
  obtain ⟨e, he⟩ := (yonRFunctor_map_bijective (k := k) N hFP_mem (finPower N n)).2 idemP
  have he_eq : (yonRFunctor k N).map e = idemP := he
  have he_idem : e ≫ e = e := (yonRFunctor_map_bijective (k := k) N hFP_mem (finPower N n)).1 (by
    change (yonRFunctor k N).map (e ≫ e) = (yonRFunctor k N).map e
    rw [(yonRFunctor k N).map_comp, he_eq, hidemP])
  -- Split the idempotent `e : finPower N n ⟶ finPower N n` in the abelian category `RightMod Λ`:
  -- `X := Limits.image e`, with `i := Limits.image.ι e` and `r := Limits.factorThruImage e`.
  let X : RightMod Λ := Limits.image e
  let rX : Retract X (finPower N n) :=
    { i := Limits.image.ι e
      r := Limits.factorThruImage e
      retract := by
        apply (cancel_mono (Limits.image.ι e)).mp
        rw [Category.assoc, Limits.image.fac, Category.id_comp]
        apply (cancel_epi (Limits.factorThruImage e)).mp
        rw [Limits.image.fac_assoc, he_idem, Limits.image.fac] }
  have hX_mem : InAdd N X := ⟨n, ⟨rX⟩⟩
  have hX_ir : rX.r ≫ rX.i = e := Limits.image.fac e
  let eIso : (yonRFunctor k N).obj X ≅ P :=
    { hom := (yonRFunctor k N).map rX.i ≫ pHom
      inv := sHom ≫ (yonRFunctor k N).map rX.r
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc pHom sHom, show pHom ≫ sHom = idemP from rfl,
          ← he_eq, ← (yonRFunctor k N).map_comp, ← (yonRFunctor k N).map_comp]
        have h1 : rX.i ≫ e ≫ rX.r = 𝟙 X := by
          rw [← hX_ir, ← Category.assoc, ← Category.assoc, rX.retract, Category.id_comp, rX.retract]
        rw [h1, (yonRFunctor k N).map_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc ((yonRFunctor k N).map rX.r), ← (yonRFunctor k N).map_comp,
          hX_ir, he_eq, show idemP = pHom ≫ sHom from rfl, ← Category.assoc sHom,
          ← Category.assoc sHom, hsp, Category.id_comp, hsp] }
  exact ⟨X, hX_mem, ⟨eIso⟩⟩

/-- `yonLFunctor N` is essentially surjective from `InAdd N` onto `isLeftProj (End N)`. -/
theorem yonLFunctor_essSurj_isLeftProj (N : RightMod Λ)
    (Q : LeftMod (End N)) (hQ : isLeftProj (End N) Q) :
    ∃ (X : RightMod Λ), InAdd N X ∧ Nonempty ((yonLFunctor k N).obj (Opposite.op X) ≅ Q) := by
  have : Module.Finite k (End N) := module_finite_end N
  let _ := IsNoetherianRing.of_finite k (End N)
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have hQmod : Module.Projective (End N) Q.obj := module_projective_of_fgModuleCat_projective Q hQ
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := End N) (M := Q.obj)
  let n := s.card
  let eIdx : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let surj : (Fin n → End N) →ₗ[End N] Q.obj :=
    { toFun := fun v => ∑ i : Fin n, v i • (eIdx i).1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_smul] }
  have hsurj : Function.Surjective surj := by
    intro x
    have hx : x ∈ Submodule.span (End N) (s : Set Q.obj) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => c (eIdx i), ?_⟩
    change ∑ i : Fin n, c (eIdx i) • (eIdx i).1 = Finsupp.linearCombination _ (fun x : s => x.1) c
    rw [Finsupp.linearCombination_apply]
    change _ = c.sum (fun x a => a • x.1)
    rw [Finsupp.sum_fintype c (fun x a => a • x.1) (fun _ => zero_smul _ _)]
    exact Fintype.sum_equiv eIdx (fun i => c (eIdx i) • (eIdx i).1) (fun x => c x • x.1) (fun _ => rfl)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property surj LinearMap.id hsurj
  let eFP := yonLModFinPowerEquiv N n
  have : Module.Finite (End N) (YonLMod N (finPower N n)) := YonLMod.finite k
  let pHom : (yonLFunctor k N).obj (Opposite.op (finPower N n)) ⟶ Q :=
    FGModuleCat.ofHom (surj.comp eFP.toLinearMap)
  let sHom : Q ⟶ (yonLFunctor k N).obj (Opposite.op (finPower N n)) :=
    FGModuleCat.ofHom (eFP.symm.toLinearMap.comp sec)
  have hsp : sHom ≫ pHom = 𝟙 Q := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    change surj (eFP (eFP.symm (sec x))) = x
    rw [eFP.apply_symm_apply]; exact LinearMap.congr_fun hsec x
  let idemQ : (yonLFunctor k N).obj (Opposite.op (finPower N n)) ⟶
      (yonLFunctor k N).obj (Opposite.op (finPower N n)) := pHom ≫ sHom
  have hidemQ : idemQ ≫ idemQ = idemQ := by
    dsimp only [idemQ]; rw [Category.assoc, reassoc_of% hsp]
  have hFP_mem : InAdd N (finPower N n) := ⟨n, ⟨Retract.refl _⟩⟩
  obtain ⟨e, he⟩ := (yonLFunctor_map_bijective (k := k) N hFP_mem (finPower N n)).2 idemQ
  have he_eq : (yonLFunctor k N).map e.op = idemQ := he
  have he_idem : e ≫ e = e := (yonLFunctor_map_bijective (k := k) N hFP_mem (finPower N n)).1 (by
    change (yonLFunctor k N).map (e ≫ e).op = (yonLFunctor k N).map e.op
    rw [op_comp, (yonLFunctor k N).map_comp, he_eq, hidemQ])
  let X : RightMod Λ := Limits.image e
  let rX : Retract X (finPower N n) :=
    { i := Limits.image.ι e
      r := Limits.factorThruImage e
      retract := by
        apply (cancel_mono (Limits.image.ι e)).mp
        rw [Category.assoc, Limits.image.fac, Category.id_comp]
        apply (cancel_epi (Limits.factorThruImage e)).mp
        rw [Limits.image.fac_assoc, he_idem, Limits.image.fac] }
  have hX_mem : InAdd N X := ⟨n, ⟨rX⟩⟩
  have hX_ir : rX.r ≫ rX.i = e := Limits.image.fac e
  let eIso : (yonLFunctor k N).obj (Opposite.op X) ≅ Q :=
    { hom := (yonLFunctor k N).map rX.r.op ≫ pHom
      inv := sHom ≫ (yonLFunctor k N).map rX.i.op
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc pHom sHom, show pHom ≫ sHom = idemQ from rfl,
          ← he_eq, ← (yonLFunctor k N).map_comp, ← (yonLFunctor k N).map_comp, ← op_comp, ← op_comp]
        have h1 : (rX.i ≫ e) ≫ rX.r = 𝟙 X := by
          rw [← hX_ir, ← Category.assoc rX.i, rX.retract, Category.id_comp, rX.retract]
        rw [h1, op_id, (yonLFunctor k N).map_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc ((yonLFunctor k N).map rX.i.op),
          ← (yonLFunctor k N).map_comp, ← op_comp, hX_ir, he_eq,
          show idemQ = pHom ≫ sHom from rfl, ← Category.assoc sHom,
          ← Category.assoc sHom, hsp, Category.id_comp, hsp] }
  exact ⟨X, hX_mem, ⟨eIso⟩⟩

/-- Forward homomorphism of `yonRK0Equiv`: sends `[X] ↦ [(yonRFunctor k N).obj X]`. -/
noncomputable def yonRK0ToFun (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) :
    have : Module.Finite k (End N) := module_finite_end N
    have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
    let _ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
    PropSplitK0 (InAdd N) →+ PropSplitK0 (isRightProj (End N)) :=
  let _ : Module.Finite k (End N) := module_finite_end N
  let _ : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  let _ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  PropSplitK0.lift
    (fun X hX => PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX))
    (fun hX hY ⟨e⟩ => PropSplitK0.of_congr
      (yonRFunctor_isRightProj (k := k) N hX) (yonRFunctor_isRightProj (k := k) N hY) ((yonRFunctor k N).mapIso e))
    (fun A B hA hB hAB => by
      have hYonR_add : (yonRFunctor k N).Additive :=
        { map_add := fun {X Y f g} => by
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
            exact YonRMod.ext (Preadditive.comp_add _ _ _ _ _ _) }
      have hPA := yonRFunctor_isRightProj (k := k) N hA
      have hPB := yonRFunctor_isRightProj (k := k) N hB
      have hPAB := yonRFunctor_isRightProj (k := k) N hAB
      have : Projective ((yonRFunctor k N).obj A) := hPA
      have : Projective ((yonRFunctor k N).obj B) := hPB
      have hBip : isRightProj (End N) ((yonRFunctor k N).obj A ⊞ (yonRFunctor k N).obj B) :=
        inferInstanceAs (Projective _)
      rw [PropSplitK0.of_congr hPAB hBip (additiveMapBiprodIso (yonRFunctor k N) A B),
        PropSplitK0.of_biprod hPA hPB hBip])

theorem yonRK0ToFun_of (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    yonRK0ToFun k N (PropSplitK0.of X hX) =
      PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX) := by
  dsimp only [yonRK0ToFun]
  rw [PropSplitK0.lift_of]
  intro A B hA hB ⟨e⟩
  exact PropSplitK0.of_congr _ _ ((yonRFunctor k N).mapIso e)

/-- Right Yoneda K0 isomorphism `PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isRightProj (End N))`. -/
noncomputable def yonRK0Equiv (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) :
    PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isRightProj (End N)) := by
  have : Module.Finite k (End N) := module_finite_end N
  have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  let _ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  have hYonR_add : (yonRFunctor k N).Additive :=
    { map_add := fun {X Y f g} => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
        exact YonRMod.ext (Preadditive.comp_add _ _ _ _ _ _) }
  let toFun : PropSplitK0 (InAdd N) →+ PropSplitK0 (isRightProj (End N)) := yonRK0ToFun k N
  -- Construct the inverse on `PropSplitK0 (isRightProj (End N))` using essential surjectivity & full faithfulness.
  have hLift : ∀ P : RightMod (End N), isRightProj (End N) P →
      ∃ X : RightMod Λ, InAdd N X ∧ Nonempty ((yonRFunctor k N).obj X ≅ P) :=
    yonRFunctor_essSurj_isRightProj (k := k) N
  have hReflIso : ∀ {X Y : RightMod Λ}, InAdd N X → InAdd N Y →
      Nonempty ((yonRFunctor k N).obj X ≅ (yonRFunctor k N).obj Y) → Nonempty (X ≅ Y) := by
    intro X Y hX hY ⟨e⟩
    obtain ⟨f, hf⟩ := (yonRFunctor_map_bijective (k := k) N hX Y).2 e.hom
    obtain ⟨g, hg⟩ := (yonRFunctor_map_bijective (k := k) N hY X).2 e.inv
    refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · exact (yonRFunctor_map_bijective (k := k) N hX X).1 (by
        change (yonRFunctor k N).map (f ≫ g) = (yonRFunctor k N).map (𝟙 X)
        rw [(yonRFunctor k N).map_comp, show (yonRFunctor k N).map f = _ from hf,
          show (yonRFunctor k N).map g = _ from hg, e.hom_inv_id, (yonRFunctor k N).map_id])
    · exact (yonRFunctor_map_bijective (k := k) N hY Y).1 (by
        change (yonRFunctor k N).map (g ≫ f) = (yonRFunctor k N).map (𝟙 Y)
        rw [(yonRFunctor k N).map_comp, show (yonRFunctor k N).map g = _ from hg,
          show (yonRFunctor k N).map f = _ from hf, e.inv_hom_id, (yonRFunctor k N).map_id])
  let invFun : PropSplitK0 (isRightProj (End N)) →+ PropSplitK0 (InAdd N) :=
    PropSplitK0.lift
      (fun P hP => PropSplitK0.of (hLift P hP).choose (hLift P hP).choose_spec.1)
      (fun {P Q} hP hQ ⟨ePQ⟩ => by
        obtain ⟨eP⟩ := (hLift P hP).choose_spec.2
        obtain ⟨eQ⟩ := (hLift Q hQ).choose_spec.2
        obtain ⟨eXY⟩ := hReflIso (hLift P hP).choose_spec.1 (hLift Q hQ).choose_spec.1
          ⟨eP ≪≫ ePQ ≪≫ eQ.symm⟩
        exact PropSplitK0.of_congr _ _ eXY)
      (fun P Q hP hQ hPQ => by
        obtain ⟨eP⟩ := (hLift P hP).choose_spec.2
        obtain ⟨eQ⟩ := (hLift Q hQ).choose_spec.2
        obtain ⟨ePQ⟩ := (hLift (P ⊞ Q) hPQ).choose_spec.2
        let X := (hLift P hP).choose
        let Y := (hLift Q hQ).choose
        let Z := (hLift (P ⊞ Q) hPQ).choose
        have hX := (hLift P hP).choose_spec.1
        have hY := (hLift Q hQ).choose_spec.1
        have hZ := (hLift (P ⊞ Q) hPQ).choose_spec.1
        have hXY : InAdd N (X ⊞ Y) := inAdd_biprod N hX hY
        obtain ⟨eZXY⟩ := hReflIso hZ hXY
          ⟨ePQ ≪≫ biprod.mapIso eP.symm eQ.symm ≪≫ (additiveMapBiprodIso (yonRFunctor k N) X Y).symm⟩
        rw [PropSplitK0.of_congr hZ hXY eZXY, PropSplitK0.of_biprod hX hY hXY])
  have hLeft : ∀ x, invFun (toFun x) = x := by
    have hEq : invFun.comp toFun = AddMonoidHom.id _ := by
      apply PropSplitK0.hom_ext
      intro X hX
      change invFun (toFun (PropSplitK0.of X hX)) = PropSplitK0.of X hX
      have hto : toFun (PropSplitK0.of X hX) =
          PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX) :=
        yonRK0ToFun_of (k := k) N hX
      rw [hto]
      have hinv : invFun (PropSplitK0.of ((yonRFunctor k N).obj X)
            (yonRFunctor_isRightProj (k := k) N hX)) =
          PropSplitK0.of (hLift _ (yonRFunctor_isRightProj (k := k) N hX)).choose
            (hLift _ (yonRFunctor_isRightProj (k := k) N hX)).choose_spec.1 := by
        unfold invFun
        exact PropSplitK0.lift_of _ _ _ ((yonRFunctor k N).obj X)
          (yonRFunctor_isRightProj (k := k) N hX)
      rw [hinv]
      obtain ⟨eIso⟩ := hReflIso (hLift _ (yonRFunctor_isRightProj (k := k) N hX)).choose_spec.1 hX
        (hLift _ (yonRFunctor_isRightProj (k := k) N hX)).choose_spec.2
      exact PropSplitK0.of_congr _ hX eIso
    exact fun x => DFunLike.congr_fun hEq x
  have hRight : ∀ y, toFun (invFun y) = y := by
    have hEq : toFun.comp invFun = AddMonoidHom.id _ := by
      apply PropSplitK0.hom_ext
      intro P hP
      change toFun (invFun (PropSplitK0.of P hP)) = PropSplitK0.of P hP
      have hinv : invFun (PropSplitK0.of P hP) =
          PropSplitK0.of (hLift P hP).choose (hLift P hP).choose_spec.1 := by
        unfold invFun
        exact PropSplitK0.lift_of _ _ _ P hP
      rw [hinv]
      have hto : toFun (PropSplitK0.of (hLift P hP).choose (hLift P hP).choose_spec.1) =
          PropSplitK0.of ((yonRFunctor k N).obj (hLift P hP).choose)
            (yonRFunctor_isRightProj (k := k) N (hLift P hP).choose_spec.1) :=
        yonRK0ToFun_of (k := k) N (hLift P hP).choose_spec.1
      rw [hto]
      obtain ⟨eP⟩ := (hLift P hP).choose_spec.2
      exact PropSplitK0.of_congr _ hP eP
    exact fun y => DFunLike.congr_fun hEq y
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      map_add' := toFun.map_add }

theorem yonRK0Equiv_of (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    yonRK0Equiv k N (PropSplitK0.of X hX) =
      PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX) :=
  yonRK0ToFun_of (k := k) N hX

/-- Forward homomorphism of `yonLK0Equiv`: sends `[X] ↦ [(yonLFunctor k N).obj (op X)]`. -/
noncomputable def yonLK0ToFun (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) :
    have : Module.Finite k (End N) := module_finite_end N
    let _ := IsNoetherianRing.of_finite k (End N)
    PropSplitK0 (InAdd N) →+ PropSplitK0 (isLeftProj (End N)) :=
  let _ : Module.Finite k (End N) := module_finite_end N
  let _ := IsNoetherianRing.of_finite k (End N)
  PropSplitK0.lift
    (fun X hX => PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX))
    (fun hX hY ⟨e⟩ => PropSplitK0.of_congr
      (yonLFunctor_isLeftProj (k := k) N hX) (yonLFunctor_isLeftProj (k := k) N hY) ((yonLFunctor k N).mapIso e.symm.op))
    (fun A B hA hB hAB => by
      have hPA := yonLFunctor_isLeftProj (k := k) N hA
      have hPB := yonLFunctor_isLeftProj (k := k) N hB
      have hPAB := yonLFunctor_isLeftProj (k := k) N hAB
      have : Projective ((yonLFunctor k N).obj (Opposite.op A)) := hPA
      have : Projective ((yonLFunctor k N).obj (Opposite.op B)) := hPB
      have hBip : isLeftProj (End N)
          ((yonLFunctor k N).obj (Opposite.op A) ⊞ (yonLFunctor k N).obj (Opposite.op B)) :=
        inferInstanceAs (Projective _)
      let eAB : (yonLFunctor k N).obj (Opposite.op (A ⊞ B)) ≅
          (yonLFunctor k N).obj (Opposite.op A) ⊞ (yonLFunctor k N).obj (Opposite.op B) :=
        { hom := biprod.lift ((yonLFunctor k N).map biprod.inl.op) ((yonLFunctor k N).map biprod.inr.op)
          inv := biprod.desc ((yonLFunctor k N).map biprod.fst.op) ((yonLFunctor k N).map biprod.snd.op)
          hom_inv_id := by
            rw [biprod.lift_desc]
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
            apply YonLMod.ext
            change biprod.fst ≫ (biprod.inl ≫ u.val) + biprod.snd ≫ (biprod.inr ≫ u.val) = u.val
            rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
          inv_hom_id := by
            apply biprod.hom_ext'
            · apply biprod.hom_ext
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← (yonLFunctor k N).map_comp,
                  ← op_comp, biprod.inl_fst, op_id, (yonLFunctor k N).map_id, Category.comp_id, biprod.inl_fst]
              · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← (yonLFunctor k N).map_comp,
                  ← op_comp, biprod.inr_fst, Category.comp_id, biprod.inl_snd]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
                exact YonLMod.ext (by change (0 : B ⟶ A) ≫ u.val = 0; exact Limits.zero_comp)
            · apply biprod.hom_ext
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← (yonLFunctor k N).map_comp,
                  ← op_comp, biprod.inl_snd, Category.comp_id, biprod.inr_fst]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
                exact YonLMod.ext (by change (0 : A ⟶ B) ≫ u.val = 0; exact Limits.zero_comp)
              · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← (yonLFunctor k N).map_comp,
                  ← op_comp, biprod.inr_snd, op_id, (yonLFunctor k N).map_id, Category.comp_id, biprod.inr_snd] }
      rw [PropSplitK0.of_congr hPAB hBip eAB, PropSplitK0.of_biprod hPA hPB hBip])

theorem yonLK0ToFun_of (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    yonLK0ToFun k N (PropSplitK0.of X hX) =
      PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX) := by
  dsimp only [yonLK0ToFun]
  rw [PropSplitK0.lift_of]
  intro A B hA hB ⟨e⟩
  exact PropSplitK0.of_congr _ _ ((yonLFunctor k N).mapIso e.symm.op)

/-- Left Yoneda K0 isomorphism `PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isLeftProj (End N))`. -/
noncomputable def yonLK0Equiv (k : Type u) [Field k] [Algebra k Λ] [Module.Finite k Λ]
    (N : RightMod Λ) :
    PropSplitK0 (InAdd N) ≃+ PropSplitK0 (isLeftProj (End N)) := by
  have : Module.Finite k (End N) := module_finite_end N
  let _ := IsNoetherianRing.of_finite k (End N)
  have hYonL_biprod : ∀ A B : RightMod Λ,
      Nonempty ((yonLFunctor k N).obj (Opposite.op (A ⊞ B)) ≅
        (yonLFunctor k N).obj (Opposite.op A) ⊞ (yonLFunctor k N).obj (Opposite.op B)) := fun A B =>
    ⟨{ hom := biprod.lift ((yonLFunctor k N).map biprod.inl.op) ((yonLFunctor k N).map biprod.inr.op)
       inv := biprod.desc ((yonLFunctor k N).map biprod.fst.op) ((yonLFunctor k N).map biprod.snd.op)
       hom_inv_id := by
         rw [biprod.lift_desc]
         apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
         apply YonLMod.ext
         change biprod.fst ≫ (biprod.inl ≫ u.val) + biprod.snd ≫ (biprod.inr ≫ u.val) = u.val
         rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
       inv_hom_id := by
         apply biprod.hom_ext'
         · apply biprod.hom_ext
           · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← (yonLFunctor k N).map_comp,
               ← op_comp, biprod.inl_fst, op_id, (yonLFunctor k N).map_id, Category.comp_id, biprod.inl_fst]
           · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← (yonLFunctor k N).map_comp,
               ← op_comp, biprod.inr_fst, Category.comp_id, biprod.inl_snd]
             apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
             exact YonLMod.ext (by change (0 : B ⟶ A) ≫ u.val = 0; exact Limits.zero_comp)
         · apply biprod.hom_ext
           · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← (yonLFunctor k N).map_comp,
               ← op_comp, biprod.inl_snd, Category.comp_id, biprod.inr_fst]
             apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
             exact YonLMod.ext (by change (0 : A ⟶ B) ≫ u.val = 0; exact Limits.zero_comp)
           · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← (yonLFunctor k N).map_comp,
               ← op_comp, biprod.inr_snd, op_id, (yonLFunctor k N).map_id, Category.comp_id, biprod.inr_snd] }⟩
  let toFun : PropSplitK0 (InAdd N) →+ PropSplitK0 (isLeftProj (End N)) := yonLK0ToFun k N
  have hLift : ∀ Q : LeftMod (End N), isLeftProj (End N) Q →
      ∃ X : RightMod Λ, InAdd N X ∧ Nonempty ((yonLFunctor k N).obj (Opposite.op X) ≅ Q) :=
    yonLFunctor_essSurj_isLeftProj (k := k) N
  have hReflIso : ∀ {X Y : RightMod Λ}, InAdd N X → InAdd N Y →
      Nonempty ((yonLFunctor k N).obj (Opposite.op X) ≅ (yonLFunctor k N).obj (Opposite.op Y)) →
      Nonempty (X ≅ Y) := by
    intro X Y hX hY ⟨e⟩
    obtain ⟨f, hf⟩ := (yonLFunctor_map_bijective (k := k) N hX Y).2 e.hom
    obtain ⟨g, hg⟩ := (yonLFunctor_map_bijective (k := k) N hY X).2 e.inv
    refine ⟨{ hom := g, inv := f, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · exact (yonLFunctor_map_bijective (k := k) N hX X).1 (by
        change (yonLFunctor k N).map (g ≫ f).op = (yonLFunctor k N).map (𝟙 X).op
        rw [op_comp, (yonLFunctor k N).map_comp, show (yonLFunctor k N).map f.op = _ from hf,
          show (yonLFunctor k N).map g.op = _ from hg, e.hom_inv_id, op_id, (yonLFunctor k N).map_id])
    · exact (yonLFunctor_map_bijective (k := k) N hY Y).1 (by
        change (yonLFunctor k N).map (f ≫ g).op = (yonLFunctor k N).map (𝟙 Y).op
        rw [op_comp, (yonLFunctor k N).map_comp, show (yonLFunctor k N).map g.op = _ from hg,
          show (yonLFunctor k N).map f.op = _ from hf, e.inv_hom_id, op_id, (yonLFunctor k N).map_id])
  let invFun : PropSplitK0 (isLeftProj (End N)) →+ PropSplitK0 (InAdd N) :=
    PropSplitK0.lift
      (fun Q hQ => PropSplitK0.of (hLift Q hQ).choose (hLift Q hQ).choose_spec.1)
      (fun {P Q} hP hQ ⟨ePQ⟩ => by
        obtain ⟨eP⟩ := (hLift P hP).choose_spec.2
        obtain ⟨eQ⟩ := (hLift Q hQ).choose_spec.2
        obtain ⟨eXY⟩ := hReflIso (hLift P hP).choose_spec.1 (hLift Q hQ).choose_spec.1
          ⟨eP ≪≫ ePQ ≪≫ eQ.symm⟩
        exact PropSplitK0.of_congr _ _ eXY)
      (fun P Q hP hQ hPQ => by
        obtain ⟨eP⟩ := (hLift P hP).choose_spec.2
        obtain ⟨eQ⟩ := (hLift Q hQ).choose_spec.2
        obtain ⟨ePQ⟩ := (hLift (P ⊞ Q) hPQ).choose_spec.2
        let X := (hLift P hP).choose
        let Y := (hLift Q hQ).choose
        let Z := (hLift (P ⊞ Q) hPQ).choose
        have hX := (hLift P hP).choose_spec.1
        have hY := (hLift Q hQ).choose_spec.1
        have hZ := (hLift (P ⊞ Q) hPQ).choose_spec.1
        have hXY : InAdd N (X ⊞ Y) := inAdd_biprod N hX hY
        obtain ⟨eAB⟩ := hYonL_biprod X Y
        obtain ⟨eZXY⟩ := hReflIso hZ hXY ⟨ePQ ≪≫ biprod.mapIso eP.symm eQ.symm ≪≫ eAB.symm⟩
        rw [PropSplitK0.of_congr hZ hXY eZXY, PropSplitK0.of_biprod hX hY hXY])
  have hLeft : ∀ x, invFun (toFun x) = x := by
    have hEq : invFun.comp toFun = AddMonoidHom.id _ := by
      apply PropSplitK0.hom_ext
      intro X hX
      change invFun (toFun (PropSplitK0.of X hX)) = PropSplitK0.of X hX
      have hto : toFun (PropSplitK0.of X hX) =
          PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X))
            (yonLFunctor_isLeftProj (k := k) N hX) :=
        yonLK0ToFun_of (k := k) N hX
      rw [hto]
      have hinv : invFun (PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X))
            (yonLFunctor_isLeftProj (k := k) N hX)) =
          PropSplitK0.of (hLift _ (yonLFunctor_isLeftProj (k := k) N hX)).choose
            (hLift _ (yonLFunctor_isLeftProj (k := k) N hX)).choose_spec.1 := by
        unfold invFun
        exact PropSplitK0.lift_of _ _ _ ((yonLFunctor k N).obj (Opposite.op X))
          (yonLFunctor_isLeftProj (k := k) N hX)
      rw [hinv]
      obtain ⟨eIso⟩ := hReflIso (hLift _ (yonLFunctor_isLeftProj (k := k) N hX)).choose_spec.1 hX
        (hLift _ (yonLFunctor_isLeftProj (k := k) N hX)).choose_spec.2
      exact PropSplitK0.of_congr _ hX eIso
    exact fun x => DFunLike.congr_fun hEq x
  have hRight : ∀ y, toFun (invFun y) = y := by
    have hEq : toFun.comp invFun = AddMonoidHom.id _ := by
      apply PropSplitK0.hom_ext
      intro Q hQ
      change toFun (invFun (PropSplitK0.of Q hQ)) = PropSplitK0.of Q hQ
      have hinv : invFun (PropSplitK0.of Q hQ) =
          PropSplitK0.of (hLift Q hQ).choose (hLift Q hQ).choose_spec.1 := by
        unfold invFun
        exact PropSplitK0.lift_of _ _ _ Q hQ
      rw [hinv]
      have hto : toFun (PropSplitK0.of (hLift Q hQ).choose (hLift Q hQ).choose_spec.1) =
          PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op (hLift Q hQ).choose))
            (yonLFunctor_isLeftProj (k := k) N (hLift Q hQ).choose_spec.1) :=
        yonLK0ToFun_of (k := k) N (hLift Q hQ).choose_spec.1
      rw [hto]
      obtain ⟨eQ⟩ := (hLift Q hQ).choose_spec.2
      exact PropSplitK0.of_congr _ hQ eQ
    exact fun y => DFunLike.congr_fun hEq y
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      map_add' := toFun.map_add }

theorem yonLK0Equiv_of (N : RightMod Λ) {X : RightMod Λ} (hX : InAdd N X) :
    yonLK0Equiv k N (PropSplitK0.of X hX) =
      PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX) :=
  yonLK0ToFun_of (k := k) N hX

/-- For any `k`-linear functor `F : RightMod Λ ⥤ RightMod Λ` and `X ∈ InAdd N`,
`YonRMod N X ⊗_{End N} BimodOfFunctor N F ≃ₗ[(End N)ᵐᵒᵖ] YonRMod N (F.obj X)`,
sending `u ⊗ₜ b ↦ b ≫ F.map u`. -/
noncomputable def yonRBalancedTensorEquiv (N : RightMod Λ)
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    {X : RightMod Λ} (hX : InAdd N X) :
    letI := BalancedTensor.rightModule k (End N) (YonRMod N X) (BimodOfFunctor N F)
    BalancedTensor k (End N) (YonRMod N X) (BimodOfFunctor N F) ≃ₗ[(End N)ᵐᵒᵖ]
      YonRMod N (F.obj X) := by
  letI := BalancedTensor.rightModule k (End N) (YonRMod N X) (BimodOfFunctor N F)
  let mkMap (Y : RightMod Λ) :
      BalancedTensor k (End N) (YonRMod N Y) (BimodOfFunctor N F) →ₗ[k] YonRMod N (F.obj Y) :=
    balancedLift
      { toFun := fun u =>
          { toFun := fun b => ⟨b.val ≫ F.map u.val⟩
            map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
            map_smul' := fun c b => YonRMod.ext (Linear.smul_comp _ _ _ c b.val _) }
        map_add' := fun u₁ u₂ => LinearMap.ext fun b =>
          YonRMod.ext (by
            change b.val ≫ F.map (u₁.val + u₂.val) = b.val ≫ F.map u₁.val + b.val ≫ F.map u₂.val
            rw [F.map_add, Preadditive.comp_add])
        map_smul' := fun c u => LinearMap.ext fun b =>
          YonRMod.ext (by
            change b.val ≫ F.map (c • u.val) = c • (b.val ≫ F.map u.val)
            rw [F.map_smul, Linear.comp_smul]) }
      (fun u a b => YonRMod.ext (by
        change b.val ≫ F.map (a.asHom ≫ u.val) = (b.val ≫ F.map a.asHom) ≫ F.map u.val
        rw [F.map_comp, Category.assoc]))
  have hRightLin : ∀ (Y : RightMod Λ) (c : (End N)ᵐᵒᵖ) (w),
      mkMap Y (c • w) = c • mkMap Y w := by
    intro Y c w
    induction w using balancedTensor_inductionOn with
    | tmul u b =>
      exact YonRMod.ext (Category.assoc c.unop.asHom b.val (F.map u.val)).symm
    | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hNat : ∀ {Y Z : RightMod Λ} (g : Y ⟶ Z) (w),
      mkMap Z (balancedMap
        { toFun := fun u => ⟨u.val ≫ g⟩, map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _),
          map_smul' := fun c u => YonRMod.ext (Linear.smul_comp _ _ _ c u.val g) }
        LinearMap.id
        (fun a u => YonRMod.ext (Category.assoc a.unop.asHom u.val g).symm)
        (fun _ _ => rfl) w) = ⟨(mkMap Y w).val ≫ F.map g⟩ := by
    intro Y Z g w
    induction w using balancedTensor_inductionOn with
    | tmul u b =>
      exact YonRMod.ext (by
        change b.val ≫ F.map (u.val ≫ g) = (b.val ≫ F.map u.val) ≫ F.map g
        rw [F.map_comp, Category.assoc])
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]
      exact YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _).symm
  -- Bijectivity for `Y = N` (inverse sends `⟨b⟩ ↦ BalancedTensor.tmul ⟨𝟙 N⟩ ⟨b⟩`).
  have hBijN : Function.Bijective (mkMap N) := by
    let invN : YonRMod N (F.obj N) → BalancedTensor k (End N) (YonRMod N N) (BimodOfFunctor N F) :=
      fun b => BalancedTensor.tmul ⟨𝟙 N⟩ ⟨b.val⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨invN, ?_, ?_⟩
    · intro w
      induction w using balancedTensor_inductionOn with
      | tmul u b =>
        change BalancedTensor.tmul ⟨𝟙 N⟩ ⟨b.val ≫ F.map u.val⟩ = BalancedTensor.tmul u b
        have h1 : (⟨b.val ≫ F.map u.val⟩ : BimodOfFunctor N F) = End.of u.val • b := rfl
        have h2 : MulOpposite.op (End.of u.val) • (⟨𝟙 N⟩ : YonRMod N N) = u :=
          YonRMod.ext (Category.comp_id u.val)
        rw [h1, ← tmul_balanced, h2]
      | add w₁ w₂ h₁ h₂ =>
        change BalancedTensor.tmul ⟨𝟙 N⟩ ⟨(mkMap N (w₁ + w₂)).val⟩ = w₁ + w₂
        rw [map_add]
        have hadd : (⟨(mkMap N w₁ + mkMap N w₂).val⟩ : BimodOfFunctor N F) =
            ⟨(mkMap N w₁).val⟩ + ⟨(mkMap N w₂).val⟩ := rfl
        rw [hadd, tmul_add_right]
        exact congrArg₂ (· + ·) h₁ h₂
    · intro b
      exact YonRMod.ext (by change b.val ≫ F.map (𝟙 N) = b.val; rw [F.map_id, Category.comp_id])
  let liftMap (Y Z : RightMod Λ) (g : Y ⟶ Z) :
      BalancedTensor k (End N) (YonRMod N Y) (BimodOfFunctor N F) →ₗ[k]
      BalancedTensor k (End N) (YonRMod N Z) (BimodOfFunctor N F) :=
    balancedMap
      { toFun := fun u => ⟨u.val ≫ g⟩, map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _),
        map_smul' := fun c u => YonRMod.ext (Linear.smul_comp _ _ _ c u.val g) }
      LinearMap.id
      (fun a u => YonRMod.ext (Category.assoc a.unop.asHom u.val g).symm)
      (fun _ _ => rfl)
  -- Bijectivity for binary biproducts.
  have hBijBiprod : ∀ {Y Z : RightMod Λ},
      Function.Bijective (mkMap Y) → Function.Bijective (mkMap Z) →
      Function.Bijective (mkMap (Y ⊞ Z)) := by
    intro Y Z hY hZ
    let e1 := LinearEquiv.ofBijective (mkMap Y) hY
    let e2 := LinearEquiv.ofBijective (mkMap Z) hZ
    let invS : YonRMod N (F.obj (Y ⊞ Z)) →
        BalancedTensor k (End N) (YonRMod N (Y ⊞ Z)) (BimodOfFunctor N F) := fun y =>
      liftMap Y (Y ⊞ Z) biprod.inl (e1.symm ⟨y.val ≫ F.map biprod.fst⟩) +
      liftMap Z (Y ⊞ Z) biprod.inr (e2.symm ⟨y.val ≫ F.map biprod.snd⟩)
    refine Function.bijective_iff_has_inverse.mpr ⟨invS, ?_, ?_⟩
    · intro w
      induction w using balancedTensor_inductionOn with
      | tmul u b =>
        dsimp only [invS]
        have h1 : (⟨(mkMap (Y ⊞ Z) (BalancedTensor.tmul u b)).val ≫ F.map biprod.fst⟩ :
            YonRMod N (F.obj Y)) = e1 (BalancedTensor.tmul ⟨u.val ≫ biprod.fst⟩ b) :=
          YonRMod.ext (by
            change (b.val ≫ F.map u.val) ≫ F.map biprod.fst = b.val ≫ F.map (u.val ≫ biprod.fst)
            rw [F.map_comp, Category.assoc])
        have h2 : (⟨(mkMap (Y ⊞ Z) (BalancedTensor.tmul u b)).val ≫ F.map biprod.snd⟩ :
            YonRMod N (F.obj Z)) = e2 (BalancedTensor.tmul ⟨u.val ≫ biprod.snd⟩ b) :=
          YonRMod.ext (by
            change (b.val ≫ F.map u.val) ≫ F.map biprod.snd = b.val ≫ F.map (u.val ≫ biprod.snd)
            rw [F.map_comp, Category.assoc])
        rw [h1, h2, e1.symm_apply_apply, e2.symm_apply_apply]
        change BalancedTensor.tmul (⟨(u.val ≫ biprod.fst) ≫ biprod.inl⟩ : YonRMod N (Y ⊞ Z)) b +
            BalancedTensor.tmul (⟨(u.val ≫ biprod.snd) ≫ biprod.inr⟩ : YonRMod N (Y ⊞ Z)) b =
          BalancedTensor.tmul u b
        rw [← tmul_add_left]
        congr 1; apply YonRMod.ext
        change (u.val ≫ biprod.fst) ≫ biprod.inl + (u.val ≫ biprod.snd) ≫ biprod.inr = u.val
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
      | add w₁ w₂ h₁ h₂ =>
        dsimp only [invS] at h₁ h₂ ⊢
        rw [map_add]
        have ha1 : (⟨(mkMap (Y ⊞ Z) w₁ + mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.fst⟩ :
            YonRMod N (F.obj Y)) =
            ⟨(mkMap (Y ⊞ Z) w₁).val ≫ F.map biprod.fst⟩ + ⟨(mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.fst⟩ :=
          YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
        have ha2 : (⟨(mkMap (Y ⊞ Z) w₁ + mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.snd⟩ :
            YonRMod N (F.obj Z)) =
            ⟨(mkMap (Y ⊞ Z) w₁).val ≫ F.map biprod.snd⟩ + ⟨(mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.snd⟩ :=
          YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
        rw [ha1, ha2, map_add, map_add, map_add, map_add]
        calc _ = (liftMap Y (Y ⊞ Z) biprod.inl (e1.symm ⟨(mkMap (Y ⊞ Z) w₁).val ≫ F.map biprod.fst⟩) +
                  liftMap Z (Y ⊞ Z) biprod.inr (e2.symm ⟨(mkMap (Y ⊞ Z) w₁).val ≫ F.map biprod.snd⟩)) +
                 (liftMap Y (Y ⊞ Z) biprod.inl (e1.symm ⟨(mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.fst⟩) +
                  liftMap Z (Y ⊞ Z) biprod.inr (e2.symm ⟨(mkMap (Y ⊞ Z) w₂).val ≫ F.map biprod.snd⟩)) := by abel
          _ = w₁ + w₂ := by rw [h₁, h₂]
    · intro y
      dsimp only [invS]
      rw [map_add, hNat biprod.inl, hNat biprod.inr]
      have h1 : mkMap Y (e1.symm ⟨y.val ≫ F.map biprod.fst⟩) =
          ⟨y.val ≫ F.map biprod.fst⟩ := e1.apply_symm_apply _
      have h2 : mkMap Z (e2.symm ⟨y.val ≫ F.map biprod.snd⟩) =
          ⟨y.val ≫ F.map biprod.snd⟩ := e2.apply_symm_apply _
      rw [h1, h2]
      apply YonRMod.ext
      change (y.val ≫ F.map biprod.fst) ≫ F.map biprod.inl +
          (y.val ≫ F.map biprod.snd) ≫ F.map biprod.inr = y.val
      rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, ← Preadditive.comp_add,
        ← F.map_add, biprod.total, F.map_id, Category.comp_id]
  -- Bijectivity for `finPower N n` by induction on `n`.
  have hBijPow : ∀ n : ℕ, Function.Bijective (mkMap (finPower N n)) := by
    intro n
    induction n with
    | zero =>
      dsimp only [finPower]
      have hsub1 : Subsingleton (BalancedTensor k (End N) (YonRMod N 0) (BimodOfFunctor N F)) :=
        ⟨fun w₁ w₂ => by
          suffices ∀ w : BalancedTensor k (End N) (YonRMod N 0) (BimodOfFunctor N F), w = 0 by
            rw [this w₁, this w₂]
          intro w
          induction w using balancedTensor_inductionOn with
          | tmul u b =>
            have hu : u = 0 := YonRMod.ext ((isZero_zero _).eq_of_tgt _ _)
            rw [hu, tmul_zero_left]
          | add a b ha hb => rw [ha, hb, add_zero]⟩
      have hsub2 : Subsingleton (YonRMod N (F.obj 0)) :=
        ⟨fun a b => YonRMod.ext ((F.map_isZero (isZero_zero _)).eq_of_tgt _ _)⟩
      exact ⟨fun _ _ _ => hsub1.elim _ _, fun y => ⟨0, hsub2.elim _ _⟩⟩
    | succ n ih => exact hBijBiprod ih hBijN
  -- Transfer bijectivity to any retract `X` of `finPower N n`.
  have hBijX : Function.Bijective (mkMap X) := by
    obtain ⟨n, ⟨r⟩⟩ := hX
    let eP := LinearEquiv.ofBijective (mkMap (finPower N n)) (hBijPow n)
    let invX : YonRMod N (F.obj X) → BalancedTensor k (End N) (YonRMod N X) (BimodOfFunctor N F) :=
      fun y => liftMap _ _ r.r (eP.symm ⟨y.val ≫ F.map r.i⟩)
    refine Function.bijective_iff_has_inverse.mpr ⟨invX, ?_, ?_⟩
    · intro w
      dsimp only [invX]
      rw [show (⟨(mkMap X w).val ≫ F.map r.i⟩ : YonRMod N (F.obj (finPower N n))) =
          eP (liftMap _ _ r.i w) from (hNat r.i w).symm, eP.symm_apply_apply]
      induction w using balancedTensor_inductionOn with
      | tmul u b =>
        change BalancedTensor.tmul ⟨(u.val ≫ r.i) ≫ r.r⟩ b = BalancedTensor.tmul u b
        congr 1; exact YonRMod.ext (by rw [Category.assoc, r.retract, Category.comp_id])
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    · intro y
      dsimp only [invX]
      rw [hNat r.r]
      have h1 : mkMap (finPower N n) (eP.symm ⟨y.val ≫ F.map r.i⟩) =
          ⟨y.val ≫ F.map r.i⟩ := eP.apply_symm_apply _
      rw [h1]
      apply YonRMod.ext
      change (y.val ≫ F.map r.i) ≫ F.map r.r = y.val
      rw [Category.assoc, ← F.map_comp, r.retract, F.map_id, Category.comp_id]
  exact LinearEquiv.ofBijective
    { toFun := mkMap X
      map_add' := (mkMap X).map_add
      map_smul' := hRightLin X } hBijX

/-- Underlying `k`-linear equivalence of `yonRBalancedTensorEquiv`, sending
`u ⊗ₜ b ↦ ⟨b.val ≫ F.map u.val⟩`. -/
noncomputable def yonRBalancedTensorEquivK (N : RightMod Λ)
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    {X : RightMod Λ} (hX : InAdd N X) :
    BalancedTensor k (End N) (YonRMod N X) (BimodOfFunctor N F) ≃ₗ[k]
      YonRMod N (F.obj X) :=
  let e := yonRBalancedTensorEquiv N F hX
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun c w => by
      induction w using balancedTensor_inductionOn with
      | tmul u b =>
        apply YonRMod.ext
        change b.val ≫ F.map (c • u.val) = c • (b.val ≫ F.map u.val)
        rw [F.map_smul, Linear.comp_smul]
      | add w₁ w₂ h₁ h₂ => rw [smul_add, e.map_add, e.map_add, smul_add, h₁, h₂] }

/-- Left `(End N)`-module `(X ⟶ F.obj N)` with `a • u = u ≫ F.map a.asHom`. -/
structure HomToFMod (N : RightMod Λ) (F : RightMod Λ ⥤ RightMod Λ) (X : RightMod Λ) where
  val : X ⟶ F.obj N

namespace HomToFMod

variable {N : RightMod Λ} {F : RightMod Λ ⥤ RightMod Λ} {X : RightMod Λ}

@[ext]
theorem ext {u v : HomToFMod N F X} (h : u.val = v.val) : u = v := by
  cases u; cases v; exact congrArg mk h

instance : AddCommGroup (HomToFMod N F X) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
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

noncomputable instance : Module k (HomToFMod N F X) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul k _)
  mul_smul c₁ c₂ _ := ext (mul_smul c₁ c₂ _)
  smul_zero c := ext (smul_zero c)
  smul_add c _ _ := ext (smul_add c _ _)
  add_smul c₁ c₂ _ := ext (add_smul c₁ c₂ _)
  zero_smul _ := ext (zero_smul k _)

noncomputable instance [F.Additive] : Module (End N) (HomToFMod N F X) where
  smul a u := ⟨u.val ≫ F.map a.asHom⟩
  one_smul u := ext (by change u.val ≫ F.map (𝟙 N) = u.val; rw [F.map_id, Category.comp_id])
  mul_smul a b u := ext (by
    change u.val ≫ F.map (b.asHom ≫ a.asHom) = (u.val ≫ F.map b.asHom) ≫ F.map a.asHom
    rw [F.map_comp, Category.assoc])
  smul_zero _ := ext Limits.zero_comp
  smul_add _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  add_smul a b u := ext (by
    change u.val ≫ F.map (a.asHom + b.asHom) = u.val ≫ F.map a.asHom + u.val ≫ F.map b.asHom
    rw [F.map_add, Preadditive.comp_add])
  zero_smul u := ext (by change u.val ≫ F.map 0 = 0; rw [F.map_zero, Limits.comp_zero])

instance [F.Additive] [F.Linear k] : IsScalarTower k (End N) (HomToFMod N F X) where
  smul_assoc c a u := ext (by
    change u.val ≫ F.map (c • a.asHom) = c • (u.val ≫ F.map a.asHom)
    rw [F.map_smul, Linear.comp_smul])

end HomToFMod

/-- For any `k`-linear functor `F : RightMod Λ ⥤ RightMod Λ` and `X ∈ InAdd N`,
`BimodOfFunctor N F ⊗_{End N} YonLMod N X ≃ₗ[End N] HomToFMod N F X`,
sending `b ⊗ₜ v ↦ v ≫ b`. -/
noncomputable def yonLBalancedTensorEquiv (N : RightMod Λ)
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    {X : RightMod Λ} (hX : InAdd N X) :
    letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N F) (YonLMod N X)
    BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N X) ≃ₗ[End N]
      HomToFMod N F X := by
  letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N F) (YonLMod N X)
  let mkMap (Y : RightMod Λ) :
      BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N Y) →ₗ[k] HomToFMod N F Y :=
    balancedLift
      { toFun := fun b =>
          { toFun := fun v => ⟨v.val ≫ b.val⟩
            map_add' := fun _ _ => HomToFMod.ext (Preadditive.add_comp _ _ _ _ _ _)
            map_smul' := fun c v => HomToFMod.ext (Linear.smul_comp _ _ _ c v.val b.val) }
        map_add' := fun _ _ => LinearMap.ext fun v => HomToFMod.ext (Preadditive.comp_add _ _ _ _ _ _)
        map_smul' := fun c b => LinearMap.ext fun v => HomToFMod.ext (Linear.comp_smul _ _ _ v.val c b.val) }
      (fun b a v => HomToFMod.ext (Category.assoc v.val a.asHom b.val).symm)
  have hLeftLin : ∀ (Y : RightMod Λ) (a : End N) (w),
      mkMap Y (a • w) = a • mkMap Y w := by
    intro Y a w
    induction w using balancedTensor_inductionOn with
    | tmul b v => exact HomToFMod.ext (Category.assoc v.val b.val (F.map a.asHom)).symm
    | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hNat : ∀ {Y Z : RightMod Λ} (g : Z ⟶ Y) (w),
      mkMap Z (balancedMap LinearMap.id
        { toFun := fun v => ⟨g ≫ v.val⟩, map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _),
          map_smul' := fun c v => YonLMod.ext (Linear.comp_smul _ _ _ g c v.val) }
        (fun _ _ => rfl)
        (fun a v => YonLMod.ext (Category.assoc g v.val a.asHom).symm) w) =
        ⟨g ≫ (mkMap Y w).val⟩ := by
    intro Y Z g w
    induction w using balancedTensor_inductionOn with
    | tmul b v => exact HomToFMod.ext (Category.assoc g v.val b.val)
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]
      exact HomToFMod.ext (Preadditive.comp_add _ _ _ _ _ _).symm
  have hBijN : Function.Bijective (mkMap N) := by
    let invN : HomToFMod N F N → BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N N) :=
      fun u => BalancedTensor.tmul ⟨u.val⟩ ⟨𝟙 N⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨invN, ?_, ?_⟩
    · intro w
      induction w using balancedTensor_inductionOn with
      | tmul b v =>
        change BalancedTensor.tmul ⟨v.val ≫ b.val⟩ ⟨𝟙 N⟩ = BalancedTensor.tmul b v
        have h1 : (⟨v.val ≫ b.val⟩ : BimodOfFunctor N F) = MulOpposite.op (End.of v.val) • b := rfl
        have h2 : End.of v.val • (⟨𝟙 N⟩ : YonLMod N N) = v := YonLMod.ext (Category.id_comp v.val)
        rw [h1, tmul_balanced, h2]
      | add w₁ w₂ h₁ h₂ =>
        change BalancedTensor.tmul ⟨(mkMap N (w₁ + w₂)).val⟩ ⟨𝟙 N⟩ = w₁ + w₂
        rw [map_add]
        have hadd : (⟨(mkMap N w₁ + mkMap N w₂).val⟩ : BimodOfFunctor N F) =
            ⟨(mkMap N w₁).val⟩ + ⟨(mkMap N w₂).val⟩ := rfl
        rw [hadd, tmul_add_left]
        exact congrArg₂ (· + ·) h₁ h₂
    · intro u; exact HomToFMod.ext (Category.id_comp u.val)
  let liftMap (Y Z : RightMod Λ) (g : Z ⟶ Y) :
      BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N Y) →ₗ[k]
      BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N Z) :=
    balancedMap LinearMap.id
      { toFun := fun v => ⟨g ≫ v.val⟩, map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _),
        map_smul' := fun c v => YonLMod.ext (Linear.comp_smul _ _ _ g c v.val) }
      (fun _ _ => rfl)
      (fun a v => YonLMod.ext (Category.assoc g v.val a.asHom).symm)
  have hBijBiprod : ∀ {Y Z : RightMod Λ},
      Function.Bijective (mkMap Y) → Function.Bijective (mkMap Z) →
      Function.Bijective (mkMap (Y ⊞ Z)) := by
    intro Y Z hY hZ
    let e1 := LinearEquiv.ofBijective (mkMap Y) hY
    let e2 := LinearEquiv.ofBijective (mkMap Z) hZ
    let invS : HomToFMod N F (Y ⊞ Z) →
        BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N (Y ⊞ Z)) := fun y =>
      liftMap Y (Y ⊞ Z) biprod.fst (e1.symm ⟨biprod.inl ≫ y.val⟩) +
      liftMap Z (Y ⊞ Z) biprod.snd (e2.symm ⟨biprod.inr ≫ y.val⟩)
    refine Function.bijective_iff_has_inverse.mpr ⟨invS, ?_, ?_⟩
    · intro w
      induction w using balancedTensor_inductionOn with
      | tmul b v =>
        dsimp only [invS]
        have h1 : (⟨biprod.inl ≫ (mkMap (Y ⊞ Z) (BalancedTensor.tmul b v)).val⟩ :
            HomToFMod N F Y) = e1 (BalancedTensor.tmul b ⟨biprod.inl ≫ v.val⟩) :=
          HomToFMod.ext (Category.assoc biprod.inl v.val b.val).symm
        have h2 : (⟨biprod.inr ≫ (mkMap (Y ⊞ Z) (BalancedTensor.tmul b v)).val⟩ :
            HomToFMod N F Z) = e2 (BalancedTensor.tmul b ⟨biprod.inr ≫ v.val⟩) :=
          HomToFMod.ext (Category.assoc biprod.inr v.val b.val).symm
        rw [h1, h2, e1.symm_apply_apply, e2.symm_apply_apply]
        change BalancedTensor.tmul b (⟨biprod.fst ≫ biprod.inl ≫ v.val⟩ : YonLMod N (Y ⊞ Z)) +
            BalancedTensor.tmul b (⟨biprod.snd ≫ biprod.inr ≫ v.val⟩ : YonLMod N (Y ⊞ Z)) =
          BalancedTensor.tmul b v
        rw [← tmul_add_right]
        congr 1; apply YonLMod.ext
        change biprod.fst ≫ biprod.inl ≫ v.val + biprod.snd ≫ biprod.inr ≫ v.val = v.val
        rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
      | add w₁ w₂ h₁ h₂ =>
        dsimp only [invS] at h₁ h₂ ⊢
        rw [map_add]
        have ha1 : (⟨biprod.inl ≫ (mkMap (Y ⊞ Z) w₁ + mkMap (Y ⊞ Z) w₂).val⟩ : HomToFMod N F Y) =
            ⟨biprod.inl ≫ (mkMap (Y ⊞ Z) w₁).val⟩ + ⟨biprod.inl ≫ (mkMap (Y ⊞ Z) w₂).val⟩ :=
          HomToFMod.ext (Preadditive.comp_add _ _ _ _ _ _)
        have ha2 : (⟨biprod.inr ≫ (mkMap (Y ⊞ Z) w₁ + mkMap (Y ⊞ Z) w₂).val⟩ : HomToFMod N F Z) =
            ⟨biprod.inr ≫ (mkMap (Y ⊞ Z) w₁).val⟩ + ⟨biprod.inr ≫ (mkMap (Y ⊞ Z) w₂).val⟩ :=
          HomToFMod.ext (Preadditive.comp_add _ _ _ _ _ _)
        rw [ha1, ha2, map_add, map_add, map_add, map_add]
        calc _ = (liftMap Y (Y ⊞ Z) biprod.fst (e1.symm ⟨biprod.inl ≫ (mkMap (Y ⊞ Z) w₁).val⟩) +
                  liftMap Z (Y ⊞ Z) biprod.snd (e2.symm ⟨biprod.inr ≫ (mkMap (Y ⊞ Z) w₁).val⟩)) +
                 (liftMap Y (Y ⊞ Z) biprod.fst (e1.symm ⟨biprod.inl ≫ (mkMap (Y ⊞ Z) w₂).val⟩) +
                  liftMap Z (Y ⊞ Z) biprod.snd (e2.symm ⟨biprod.inr ≫ (mkMap (Y ⊞ Z) w₂).val⟩)) := by abel
          _ = w₁ + w₂ := by rw [h₁, h₂]
    · intro y
      dsimp only [invS]
      rw [map_add, hNat biprod.fst, hNat biprod.snd]
      have h1 : mkMap Y (e1.symm ⟨biprod.inl ≫ y.val⟩) =
          ⟨biprod.inl ≫ y.val⟩ := e1.apply_symm_apply _
      have h2 : mkMap Z (e2.symm ⟨biprod.inr ≫ y.val⟩) =
          ⟨biprod.inr ≫ y.val⟩ := e2.apply_symm_apply _
      rw [h1, h2]
      apply HomToFMod.ext
      change biprod.fst ≫ (biprod.inl ≫ y.val) + biprod.snd ≫ (biprod.inr ≫ y.val) = y.val
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total, Category.id_comp]
  have hBijPow : ∀ n : ℕ, Function.Bijective (mkMap (finPower N n)) := by
    intro n
    induction n with
    | zero =>
      dsimp only [finPower]
      have hsub1 : Subsingleton (BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N 0)) :=
        ⟨fun w₁ w₂ => by
          suffices ∀ w : BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N 0), w = 0 by
            rw [this w₁, this w₂]
          intro w
          induction w using balancedTensor_inductionOn with
          | tmul b v =>
            have hv : v = 0 := YonLMod.ext ((isZero_zero _).eq_of_src _ _)
            rw [hv, tmul_zero_right]
          | add a b ha hb => rw [ha, hb, add_zero]⟩
      have hsub2 : Subsingleton (HomToFMod N F 0) :=
        ⟨fun a b => HomToFMod.ext ((isZero_zero _).eq_of_src _ _)⟩
      exact ⟨fun _ _ _ => hsub1.elim _ _, fun y => ⟨0, hsub2.elim _ _⟩⟩
    | succ n ih => exact hBijBiprod ih hBijN
  have hBijX : Function.Bijective (mkMap X) := by
    obtain ⟨n, ⟨r⟩⟩ := hX
    let eP := LinearEquiv.ofBijective (mkMap (finPower N n)) (hBijPow n)
    let invX : HomToFMod N F X → BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N X) :=
      fun y => liftMap _ _ r.i (eP.symm ⟨r.r ≫ y.val⟩)
    refine Function.bijective_iff_has_inverse.mpr ⟨invX, ?_, ?_⟩
    · intro w
      dsimp only [invX]
      rw [show (⟨r.r ≫ (mkMap X w).val⟩ : HomToFMod N F (finPower N n)) =
          eP (liftMap _ _ r.r w) from (hNat r.r w).symm, eP.symm_apply_apply]
      induction w using balancedTensor_inductionOn with
      | tmul b v =>
        change BalancedTensor.tmul b ⟨r.i ≫ r.r ≫ v.val⟩ = BalancedTensor.tmul b v
        congr 1; exact YonLMod.ext (by rw [← Category.assoc, r.retract, Category.id_comp])
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    · intro y
      dsimp only [invX]
      rw [hNat r.i]
      have h1 : mkMap (finPower N n) (eP.symm ⟨r.r ≫ y.val⟩) = ⟨r.r ≫ y.val⟩ :=
        eP.apply_symm_apply _
      rw [h1]
      exact HomToFMod.ext (by rw [← Category.assoc, r.retract, Category.id_comp])
  exact LinearEquiv.ofBijective
    { toFun := mkMap X
      map_add' := (mkMap X).map_add
      map_smul' := hLeftLin X } hBijX

end YonedaAndBimod

/-! ### 2. Setup `N = Λ ⊞ I`, `Γ = End N`, splitness, and Propositions 4.2 & 4.4 -/

section MainReduction

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- For `N := Λ ⊞ I`, `End N` is a split `k`-algebra when `Λ` is split and every indecomposable
relative injective has split endomorphism ring. -/
theorem isSplitAlgebra_end_Λ_biprod_I [IsArtinianRing Λᵐᵒᵖ]
    (hsplit : IsSplitAlgebra k Λ) (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (hSplitInj : ∀ J : RightMod Λ, IsSubcatInjective 𝒳 J → Statement.IsIndecomposable J → IsSplitEnd k J)
    (E : ExactApproxData k Λ 𝒳) :
    IsSplitAlgebra k (End (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen)) := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  let N := ΛMod ⊞ E.injCogen
  obtain ⟨n₁, F₁, hF₁_ind, ⟨eΛ⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct ΛMod
  obtain ⟨n₂, F₂, hF₂_ind, ⟨eI⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct E.injCogen
  let F : Fin (n₁ + n₂) → RightMod Λ := Fin.append F₁ F₂
  have hF_split : ∀ c : Fin (n₁ + n₂), IsSplitEnd k (F c) := by
    intro c
    refine Fin.addCases (fun a => ?_) (fun b => ?_) c
    · have hF_eq : F (Fin.castAdd n₂ a) = F₁ a := Fin.append_left F₁ F₂ a
      rw [hF_eq]
      have hProjΛ : Projective ΛMod := fgModuleCat_projective_of_module_projective ΛMod
      have hRet : Retract (F₁ a) ΛMod :=
        { i := biproduct.ι F₁ a ≫ eΛ.inv
          r := eΛ.hom ≫ biproduct.π F₁ a
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
      have : Projective (F₁ a) :=
        ⟨fun f e _ => ⟨hRet.i ≫ Projective.factorThru (hRet.r ≫ f) e, by
          rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hRet.retract,
            Category.id_comp]⟩⟩
      have hInd : Statement.IsIndecomposable (F₁ a) :=
        (isIndecomposable_iff_indecomposable (F₁ a)).mpr
          ((FGModuleCat.indecomposable_obj_iff (F₁ a)).mp (hF₁_ind a))
      exact isSplitEnd_of_projective_indecomposable hsplit (F₁ a) hInd
    · have hF_eq : F (Fin.natAdd n₁ b) = F₂ b := Fin.append_right F₁ F₂ b
      rw [hF_eq]
      have hRet : Retract (F₂ b) E.injCogen :=
        { i := biproduct.ι F₂ b ≫ eI.inv
          r := eI.hom ≫ biproduct.π F₂ b
          retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
      have hInj : IsSubcatInjective 𝒳 (F₂ b) :=
        isSubcatInjective_retract hRes hRet (E.injCogen_isSubcatInjective hRes)
      have hInd : Statement.IsIndecomposable (F₂ b) :=
        (isIndecomposable_iff_indecomposable (F₂ b)).mpr
          ((FGModuleCat.indecomposable_obj_iff (F₂ b)).mp (hF₂_ind b))
      exact hSplitInj (F₂ b) hInj hInd
  let eSum : (⨁ F₁) ⊞ (⨁ F₂) ≅ ⨁ F :=
    { hom := biprod.desc
        (biproduct.desc fun a =>
          eqToHom (Fin.append_left F₁ F₂ a).symm ≫ biproduct.ι F (Fin.castAdd n₂ a))
        (biproduct.desc fun b =>
          eqToHom (Fin.append_right F₁ F₂ b).symm ≫ biproduct.ι F (Fin.natAdd n₁ b))
      inv := biproduct.desc (Fin.addCases
        (motive := fun c => F c ⟶ (⨁ F₁) ⊞ (⨁ F₂))
        (fun a => eqToHom (Fin.append_left F₁ F₂ a) ≫ biproduct.ι F₁ a ≫ biprod.inl)
        (fun b => eqToHom (Fin.append_right F₁ F₂ b) ≫ biproduct.ι F₂ b ≫ biprod.inr))
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc]
          apply biproduct.hom_ext'; intro a
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, Fin.addCases_left,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
        · rw [biprod.inr_desc_assoc]
          apply biproduct.hom_ext'; intro b
          rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, Fin.addCases_right,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro c
        rw [biproduct.ι_desc_assoc]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) c
        · rw [Fin.addCases_left, Category.assoc, Category.assoc, biprod.inl_desc,
            biproduct.ι_desc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
        · rw [Fin.addCases_right, Category.assoc, Category.assoc, biprod.inr_desc,
            biproduct.ι_desc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] }
  have _ := D
  exact isSplitAlgebra_end_of_isSplitEnd F N (biprod.mapIso eΛ eI ≪≫ eSum) hF_split

/-- Every projective right `Λ`-module `indecProjRight D j` lies in `InAdd (Λ ⊞ I)`. -/
theorem indecProjRight_inAdd_N (D : SplitData k Λ) (I : RightMod Λ) (j : Fin D.m) :
    InAdd (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ I) (indecProjRight D j) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hp_idem : MulOpposite.op (D.p j) * MulOpposite.op (D.p j) = MulOpposite.op (D.p j) := by
    rw [← MulOpposite.op_mul, D.p_idem j]
  let rΛ : Retract (indecProjRight D j) ΛMod :=
    { i := FGModuleCat.ofHom (Ideal.span {D.op.p j}).subtype
      r := FGModuleCat.ofHom
        { toFun := fun x => ⟨x * MulOpposite.op (D.p j), by
            rw [Submodule.mem_span_singleton]; exact ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (add_mul x y _)
          map_smul' := fun r x => Subtype.ext (mul_assoc r x _) }
      retract := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, hx⟩
        apply Subtype.ext
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨a, rfl⟩ := hx
        change (a * MulOpposite.op (D.p j)) * MulOpposite.op (D.p j) = a * MulOpposite.op (D.p j)
        rw [mul_assoc, hp_idem] }
  let rN : Retract ΛMod (finPower (ΛMod ⊞ I) 1) :=
    { i := biprod.inl ≫ biprod.inr
      r := biprod.snd ≫ biprod.fst
      retract := by dsimp only [finPower]; simp }
  exact ⟨1, ⟨rΛ.trans rN⟩⟩

/-- Every object in `InAdd I` lies in `InAdd (Λ ⊞ I)`. -/
theorem inAdd_I_le_inAdd_N (I : RightMod Λ) {X : RightMod Λ} (hX : InAdd I X) :
    InAdd (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ I) X := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hPow : ∀ n : ℕ, Nonempty (Retract (finPower I n) (finPower (ΛMod ⊞ I) n)) := by
    intro n
    induction n with
    | zero => exact ⟨Retract.refl _⟩
    | succ n ih =>
      dsimp only [finPower]
      obtain ⟨r⟩ := ih
      exact ⟨{
        i := biprod.map r.i biprod.inr
        r := biprod.map r.r biprod.snd
        retract := by
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, r.retract,
              Category.id_comp, Category.comp_id]
          · rw [biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc, biprod.inr_snd,
              Category.id_comp, Category.comp_id] }⟩
  obtain ⟨n, ⟨rX⟩⟩ := hX
  obtain ⟨rN⟩ := hPow n
  exact ⟨n, ⟨rX.trans rN⟩⟩

/-- For `N := Λ ⊞ I`, `N ∈ 𝒳`, hence every `X ∈ InAdd N` belongs to `𝒳`. -/
theorem inAdd_N_subset_𝒳 [IsArtinianRing Λᵐᵒᵖ] {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (E : ExactApproxData k Λ 𝒳) {X : RightMod Λ}
    (hX : InAdd (FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen) X) : 𝒳 X := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  have hΛ : 𝒳 ΛMod := hRes.2.1 ΛMod (fgModuleCat_projective_of_module_projective ΛMod)
  have hI : 𝒳 E.injCogen := (E.injCogen_isSubcatInjective hRes).1
  have hN : 𝒳 (ΛMod ⊞ E.injCogen) := by
    let Sbp : ShortComplex (RightMod Λ) :=
      ShortComplex.mk (biprod.inl (X := ΛMod) (Y := E.injCogen))
        (biprod.snd (X := ΛMod) (Y := E.injCogen)) biprod.inl_snd
    have hSbp : Sbp.ShortExact :=
      ShortComplex.Splitting.shortExact
        { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
          id := biprod.total }
    exact hRes.1.2.2.1.prop_X₂_of_shortExact hSbp hΛ hI
  obtain ⟨n, ⟨r⟩⟩ := hX
  have hPow : ∀ m : ℕ, 𝒳 (finPower (ΛMod ⊞ E.injCogen) m) := by
    intro m
    induction m with
    | zero =>
      have : 𝒳.IsClosedUnderIsomorphisms := hRes.1.1
      have : 𝒳.ContainsZero := hRes.1.2.1
      exact 𝒳.prop_of_isZero (isZero_zero _)
    | succ m ih =>
      let Sbp : ShortComplex (RightMod Λ) :=
        ShortComplex.mk (biprod.inl (X := finPower (ΛMod ⊞ E.injCogen) m) (Y := ΛMod ⊞ E.injCogen))
          (biprod.snd (X := finPower (ΛMod ⊞ E.injCogen) m) (Y := ΛMod ⊞ E.injCogen)) biprod.inl_snd
      have hSbp : Sbp.ShortExact :=
        ShortComplex.Splitting.shortExact
          { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
            id := biprod.total }
      exact hRes.1.2.2.1.prop_X₂_of_shortExact hSbp ih hN
  exact hRes.1.2.2.2.of_retract r (hPow n)

/-- **Key left-module structure of `HomToFMod N E.YY X`**: for `X ∈ 𝒳`, there is a left `End N`-module
isomorphism
`HomToFMod N E.YY X ≃ₗ[End N] ∀ j : Fin D.m, Fin (finrank k (X ⟶ E.YY.obj (simpleRight D j))) → YonLMod N (indecProjRight D j)`. -/
theorem homToFMod_YY_leftIso [IsArtinianRing Λᵐᵒᵖ] (D : SplitData k Λ) {𝒳 : ObjectProperty (RightMod Λ)}
    (E : ExactApproxData k Λ 𝒳) (hRes : IsResolving 𝒳)
    (N : RightMod Λ) {X : RightMod Λ} (hX : 𝒳 X) :
    Nonempty (HomToFMod N E.YY X ≃ₗ[End N]
      ∀ j : Fin D.m, Fin (Module.finrank k (X ⟶ E.YY.obj (simpleRight D j))) →
        YonLMod N (indecProjRight D j)) := by
  obtain ⟨ψ, hψ_nat⟩ := exists_natEquiv_hom_YY D E hRes hX
  -- For each `j`, pick a `k`-basis of `V j := (X ⟶ E.YY.obj (simpleRight D j))`.
  let V (j : Fin D.m) := (X ⟶ E.YY.obj (simpleRight D j))
  let d (j : Fin D.m) := Module.finrank k (V j)
  let b (j : Fin D.m) : Module.Basis (Fin (d j)) k (V j) :=
    (Module.Free.chooseBasis k (V j)).reindex
      (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (Module.Free.chooseBasis k (V j))).symm)
  -- For each `j` and `c : Fin (d j)`, map `F : (N ⟶ injEnv D j) →ₗ[k] V j` to
  -- `dualHomInjEnvEquiv D j N (b j).coord c ∘ₗ F` in `(indecProjRight D j ⟶ N)`.
  let toFun_j (j : Fin D.m) : ((N ⟶ injEnv D j) →ₗ[k] V j) ≃ₗ[k]
      (Fin (d j) → YonLMod N (indecProjRight D j)) :=
    { toFun := fun φ c =>
        ⟨dualHomInjEnvEquiv D j N (((b j).coord c).comp φ)⟩
      invFun := fun v =>
        { toFun := fun f => ∑ c : Fin (d j),
            ((dualHomInjEnvEquiv D j N).symm (v c).val f) • b j c
          map_add' := fun f₁ f₂ => by
            simp [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r f => by
            simp [map_smul, smul_smul, Finset.smul_sum] }
      left_inv := fun φ => by
        apply LinearMap.ext; intro f
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        conv_rhs => rw [← (b j).sum_repr (φ f)]
        apply Finset.sum_congr rfl; intro c _
        rw [(dualHomInjEnvEquiv D j N).symm_apply_apply]
        rfl
      right_inv := fun v => by
        funext c
        apply YonLMod.ext
        apply (dualHomInjEnvEquiv D j N).symm.injective
        rw [(dualHomInjEnvEquiv D j N).symm_apply_apply]
        apply LinearMap.ext; intro f
        change (b j).coord c (∑ c' : Fin (d j),
            ((dualHomInjEnvEquiv D j N).symm (v c').val f) • b j c') =
          (dualHomInjEnvEquiv D j N).symm (v c).val f
        rw [map_sum, Finset.sum_eq_single c]
        · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro c' _ hc'
          rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hc'), smul_zero]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      map_add' := fun φ₁ φ₂ => by
        funext c; apply YonLMod.ext
        change dualHomInjEnvEquiv D j N (((b j).coord c).comp (φ₁ + φ₂)) = _
        rw [LinearMap.comp_add, map_add]; rfl
      map_smul' := fun r φ => by
        funext c; apply YonLMod.ext
        change dualHomInjEnvEquiv D j N (((b j).coord c).comp (r • φ)) = _
        rw [LinearMap.comp_smul, map_smul]; rfl }
  let eHom : HomToFMod N E.YY X ≃ₗ[k] (X ⟶ E.YY.obj N) :=
    { toFun := HomToFMod.val, invFun := HomToFMod.mk, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eAll : HomToFMod N E.YY X ≃ₗ[k]
      (∀ j : Fin D.m, Fin (d j) → YonLMod N (indecProjRight D j)) :=
    (eHom.trans (ψ N)).trans (LinearEquiv.piCongrRight toFun_j)
  refine ⟨LinearEquiv.ofBijective
    { toFun := eAll
      map_add' := eAll.map_add
      map_smul' := fun a u => by
        funext j c
        apply YonLMod.ext
        change dualHomInjEnvEquiv D j N (((b j).coord c).comp (ψ N (u.val ≫ E.YY.map a.asHom) j)) =
          dualHomInjEnvEquiv D j N (((b j).coord c).comp (ψ N u.val j)) ≫ a.asHom
        rw [← dualHomInjEnvEquiv_natural D j a.asHom (((b j).coord c).comp (ψ N u.val j))]
        congr 1; apply LinearMap.ext; intro f
        change (b j).coord c (ψ N (u.val ≫ E.YY.map a.asHom) j f) =
          (b j).coord c (ψ N u.val j (a.asHom ≫ f))
        rw [hψ_nat a.asHom u.val j f] } eAll.bijective⟩

/-- Helper `k`-linear currying isomorphism
`BimodOfFunctor N (DualHomFunctor D j U) ≃ₗ[k] ((N ⟶ injEnv D j) →ₗ[k] YonRMod N U)`. -/
private noncomputable def bimodDualHomCurry (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ) :
    BimodOfFunctor N (DualHomFunctor D j U) ≃ₗ[k] ((N ⟶ injEnv D j) →ₗ[k] YonRMod N U) :=
  letI : Module k U.obj := Module.compHom U.obj (algebraMap k Λᵐᵒᵖ)
  haveI : IsScalarTower k Λᵐᵒᵖ U.obj := isScalarTower_compHom k Λᵐᵒᵖ U.obj
  { toFun := fun φ =>
      { toFun := fun f =>
          ⟨FGModuleCat.ofHom
            { toFun := fun x => (φ.val.hom.hom x).toLin f
              map_add' := fun x₁ x₂ => by rw [map_add]; rfl
              map_smul' := fun r x => by rw [φ.val.hom.hom.map_smul]; rfl }⟩
        map_add' := fun f₁ f₂ => by
          apply YonRMod.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact map_add (φ.val.hom.hom x).toLin f₁ f₂
        map_smul' := fun c f => by
          apply YonRMod.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact (φ.val.hom.hom x).toLin.map_smul c f }
    invFun := fun ψ =>
      ⟨FGModuleCat.ofHom
        { toFun := fun x =>
            ⟨{ toFun := fun f => (ψ f).val.hom.hom x
               map_add' := fun f₁ f₂ => by rw [map_add]; rfl
               map_smul' := fun c f => by rw [ψ.map_smul]; rfl }⟩
          map_add' := fun x₁ x₂ => by
            apply DualHomMod.ext; apply LinearMap.ext; intro f
            exact map_add (ψ f).val.hom.hom x₁ x₂
          map_smul' := fun r x => by
            apply DualHomMod.ext; apply LinearMap.ext; intro f
            exact (ψ f).val.hom.hom.map_smul r x }⟩
    left_inv := fun φ => by
      apply BimodOfFunctor.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply DualHomMod.ext; apply LinearMap.ext; intro f; rfl
    right_inv := fun ψ => by
      apply LinearMap.ext; intro f; apply YonRMod.ext
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    map_add' := fun _ _ => by
      apply LinearMap.ext; intro f; apply YonRMod.ext
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    map_smul' := fun _ _ => by
      apply LinearMap.ext; intro f; apply YonRMod.ext
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl }

/-- Helper `k`-linear tensor isomorphism
`YonLMod N (indecProjRight D j) ⊗[k] YonRMod N U ≃ₗ[k] ((N ⟶ injEnv D j) →ₗ[k] YonRMod N U)`. -/
private noncomputable def bimodDualHomTens (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ) :
    (YonLMod N (indecProjRight D j) ⊗[k] YonRMod N U) ≃ₗ[k]
      ((N ⟶ injEnv D j) →ₗ[k] YonRMod N U) :=
  let eDual : YonLMod N (indecProjRight D j) ≃ₗ[k] Module.Dual k (N ⟶ injEnv D j) :=
    { toFun := fun u => (dualHomInjEnvEquiv D j N).symm u.val
      invFun := fun Φ => ⟨dualHomInjEnvEquiv D j N Φ⟩
      left_inv := fun u => YonLMod.ext ((dualHomInjEnvEquiv D j N).apply_symm_apply u.val)
      right_inv := fun Φ => (dualHomInjEnvEquiv D j N).symm_apply_apply Φ
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c u => map_smul _ c u.val }
  (TensorProduct.congr eDual (LinearEquiv.refl k (YonRMod N U))).trans
    (dualTensorHomEquiv k (N ⟶ injEnv D j) (YonRMod N U))

/-- Combined `k`-linear equivalence
`BimodOfFunctor N (DualHomFunctor D j U) ≃ₗ[k] YonLMod N (indecProjRight D j) ⊗[k] YonRMod N U`. -/
private noncomputable def bimodDualHomEquiv (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ) :
    BimodOfFunctor N (DualHomFunctor D j U) ≃ₗ[k]
      (YonLMod N (indecProjRight D j) ⊗[k] YonRMod N U) :=
  (bimodDualHomCurry D N j U).trans (bimodDualHomTens D N j U).symm

private theorem bimodDualHomEquiv_symm_smul_left (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ)
    (a : End N) (u : YonLMod N (indecProjRight D j)) (v : YonRMod N U) :
    (bimodDualHomEquiv D N j U).symm ((a • u) ⊗ₜ[k] v) =
      a • (bimodDualHomEquiv D N j U).symm (u ⊗ₜ[k] v) := by
  let eCurry := bimodDualHomCurry D N j U
  let eTens := bimodDualHomTens D N j U
  change eCurry.symm (eTens ((a • u) ⊗ₜ[k] v)) = a • eCurry.symm (eTens (u ⊗ₜ[k] v))
  apply eCurry.injective
  rw [eCurry.apply_symm_apply]
  apply LinearMap.ext; intro f
  apply YonRMod.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (((dualHomInjEnvEquiv D j N).symm (u.val ≫ a.asHom) f) • v).val.hom.hom x =
    (((dualHomInjEnvEquiv D j N).symm u.val (a.asHom ≫ f)) • v).val.hom.hom x
  rw [dualHomInjEnvEquiv_symm_comp]

private theorem bimodDualHomEquiv_symm_smul_right (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ)
    (c : (End N)ᵐᵒᵖ) (u : YonLMod N (indecProjRight D j)) (v : YonRMod N U) :
    (bimodDualHomEquiv D N j U).symm (u ⊗ₜ[k] (c • v)) =
      c • (bimodDualHomEquiv D N j U).symm (u ⊗ₜ[k] v) := by
  let eCurry := bimodDualHomCurry D N j U
  let eTens := bimodDualHomTens D N j U
  change eCurry.symm (eTens (u ⊗ₜ[k] (c • v))) = c • eCurry.symm (eTens (u ⊗ₜ[k] v))
  apply eCurry.injective
  rw [eCurry.apply_symm_apply]
  apply LinearMap.ext; intro f
  apply YonRMod.ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
  change ((((dualHomInjEnvEquiv D j N).symm u.val f) • (c • v)).val.hom.hom x) =
    ((((dualHomInjEnvEquiv D j N).symm u.val f) • v).val.hom.hom (c.unop.asHom.hom.hom x))
  rw [smul_comm]
  rfl

/-- Abstract helper: if a `Γ`-bimodule `X` is `k`-linearly isomorphic to `L ⊗[k] R`
intertwining left/right `Γ`-actions, and `L` (resp. `R`) is a retract of `Fin n₁ → Γ`
(resp. `Fin n₂ → Γᵐᵒᵖ`), then `X` is a `Γ`-bimodule retract of `Fin (n₁ * n₂) → FreeBimod k Γ`. -/
private theorem bimod_retract_freeBimod_of_tensor
    {Γ : Type u} [Ring Γ] [Algebra k Γ]
    {X L R : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [AddCommGroup L] [Module k L] [Module Γ L] [IsScalarTower k Γ L]
    [AddCommGroup R] [Module k R] [Module Γᵐᵒᵖ R] [IsScalarTower k Γᵐᵒᵖ R]
    (eAll : X ≃ₗ[k] (L ⊗[k] R))
    (hTens_left : ∀ (a : Γ) (u : L) (v : R), eAll.symm ((a • u) ⊗ₜ[k] v) = a • eAll.symm (u ⊗ₜ[k] v))
    (hTens_right : ∀ (c : Γᵐᵒᵖ) (u : L) (v : R), eAll.symm (u ⊗ₜ[k] (c • v)) = c • eAll.symm (u ⊗ₜ[k] v))
    {n₁ n₂ : ℕ}
    (sL : L →ₗ[Γ] (Fin n₁ → Γ)) (pL : (Fin n₁ → Γ) →ₗ[Γ] L) (hpsL : ∀ u, pL (sL u) = u)
    (sR : R →ₗ[Γᵐᵒᵖ] (Fin n₂ → Γᵐᵒᵖ)) (pR : (Fin n₂ → Γᵐᵒᵖ) →ₗ[Γᵐᵒᵖ] R) (hpsR : ∀ v, pR (sR v) = v) :
    ∃ (d : ℕ)
      (s : BimodHom Γ X (Fin d → FreeBimod k Γ))
      (r : BimodHom Γ (Fin d → FreeBimod k Γ) X),
      ∀ x, r.toFun (s.toFun x) = x := by
  let sLk : L →ₗ[k] (Fin n₁ → Γ) := sL.restrictScalars k
  let sRk : R →ₗ[k] (Fin n₂ → Γᵐᵒᵖ) := sR.restrictScalars k
  let pLk : (Fin n₁ → Γ) →ₗ[k] L := pL.restrictScalars k
  let pRk : (Fin n₂ → Γᵐᵒᵖ) →ₗ[k] R := pR.restrictScalars k
  let toFreeIdx (ab : Fin n₁ × Fin n₂) : (L ⊗[k] R) →ₗ[k] FreeBimod k Γ :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v => ⟨(sLk u ab.1) ⊗ₜ[k] (sRk v ab.2).unop⟩
            map_add' := fun v₁ v₂ => by
              change FreeBimod.mk (_ ⊗ₜ[k] (sRk (v₁ + v₂) ab.2).unop) =
                FreeBimod.mk (_ ⊗ₜ[k] (sRk v₁ ab.2).unop + _ ⊗ₜ[k] (sRk v₂ ab.2).unop)
              rw [map_add, Pi.add_apply, MulOpposite.unop_add, TensorProduct.tmul_add]
            map_smul' := fun c v => by
              change FreeBimod.mk (_ ⊗ₜ[k] (sRk (c • v) ab.2).unop) =
                FreeBimod.mk (c • (_ ⊗ₜ[k] (sRk v ab.2).unop))
              rw [map_smul, Pi.smul_apply, MulOpposite.unop_smul, TensorProduct.tmul_smul] }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          change FreeBimod.mk ((sLk (u₁ + u₂) ab.1) ⊗ₜ[k] _) =
            FreeBimod.mk ((sLk u₁ ab.1) ⊗ₜ[k] _ + (sLk u₂ ab.1) ⊗ₜ[k] _)
          rw [map_add, Pi.add_apply, TensorProduct.add_tmul]
        map_smul' := fun c u => LinearMap.ext fun v => by
          change FreeBimod.mk ((sLk (c • u) ab.1) ⊗ₜ[k] _) =
            FreeBimod.mk (c • ((sLk u ab.1) ⊗ₜ[k] _))
          rw [map_smul, Pi.smul_apply, TensorProduct.smul_tmul'] }
  let pL1 (a : Fin n₁) : Γ →ₗ[k] L := pLk.comp (LinearMap.single k (fun _ : Fin n₁ => Γ) a)
  let pR1 (b : Fin n₂) : Γ →ₗ[k] R :=
    pRk.comp ((LinearMap.single k (fun _ : Fin n₂ => Γᵐᵒᵖ) b).comp
      (MulOpposite.opLinearEquiv k (M := Γ)).toLinearMap)
  let fromFreeIdx (ab : Fin n₁ × Fin n₂) : (Γ ⊗[k] Γ) →ₗ[k] (L ⊗[k] R) :=
    TensorProduct.map (pL1 ab.1) (pR1 ab.2)
  let eIdx : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
  let sFun : X → (Fin (n₁ * n₂) → FreeBimod k Γ) := fun x i => toFreeIdx (eIdx i) (eAll x)
  let rFun : (Fin (n₁ * n₂) → FreeBimod k Γ) → X :=
    fun w => eAll.symm (∑ i : Fin (n₁ * n₂), fromFreeIdx (eIdx i) (w i).val)
  have hs_left : ∀ (a : Γ) (x), sFun (a • x) = a • sFun x := by
    intro a x
    obtain ⟨z, rfl⟩ := eAll.symm.surjective x
    funext i
    dsimp only [sFun]
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have h1 : a • eAll.symm (u ⊗ₜ[k] v) = eAll.symm ((a • u) ⊗ₜ[k] v) := (hTens_left a u v).symm
      rw [h1, eAll.apply_symm_apply, eAll.apply_symm_apply]
      change FreeBimod.mk ((sL (a • u) (eIdx i).1) ⊗ₜ[k] (sR v (eIdx i).2).unop) =
        a • FreeBimod.mk ((sL u (eIdx i).1) ⊗ₜ[k] (sR v (eIdx i).2).unop)
      rw [sL.map_smul, Pi.smul_apply]; rfl
    | add z₁ z₂ h₁ h₂ =>
      simp only [Pi.smul_apply] at h₁ h₂ ⊢
      rw [map_add, smul_add, map_add, map_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) h₁ h₂
  have hs_right : ∀ (c : Γᵐᵒᵖ) (x), sFun (c • x) = c • sFun x := by
    intro c x
    obtain ⟨z, rfl⟩ := eAll.symm.surjective x
    funext i
    dsimp only [sFun]
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have h1 : c • eAll.symm (u ⊗ₜ[k] v) = eAll.symm (u ⊗ₜ[k] (c • v)) := (hTens_right c u v).symm
      rw [h1, eAll.apply_symm_apply, eAll.apply_symm_apply]
      change FreeBimod.mk ((sL u (eIdx i).1) ⊗ₜ[k] (sR (c • v) (eIdx i).2).unop) =
        c • FreeBimod.mk ((sL u (eIdx i).1) ⊗ₜ[k] (sR v (eIdx i).2).unop)
      rw [sR.map_smul, Pi.smul_apply]; rfl
    | add z₁ z₂ h₁ h₂ =>
      simp only [Pi.smul_apply] at h₁ h₂ ⊢
      rw [map_add, smul_add, map_add, map_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) h₁ h₂
  have hr_left : ∀ (a : Γ) (w), rFun (a • w) = a • rFun w := by
    intro a w
    dsimp only [rFun]
    rw [map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Pi.smul_apply]
    rcases w i with ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | tmul g₁ g₂ =>
      change eAll.symm (pL (Pi.single (eIdx i).1 (a * g₁)) ⊗ₜ[k] _) =
        a • eAll.symm (pL (Pi.single (eIdx i).1 g₁) ⊗ₜ[k] _)
      have h1 : pL (Pi.single (eIdx i).1 (a * g₁)) = a • pL (Pi.single (eIdx i).1 g₁) := by
        rw [← pL.map_smul]; congr 1; funext x; by_cases h : x = (eIdx i).1
        · subst h; simp [smul_eq_mul]
        · simp [Pi.single_eq_of_ne h]
      rw [h1]
      exact hTens_left a _ _
    | add z₁ z₂ h₁ h₂ =>
      have hv1 : (a • FreeBimod.mk (z₁ + z₂)).val =
          (a • FreeBimod.mk z₁).val + (a • FreeBimod.mk z₂).val := by
        have : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [this, smul_add]; rfl
      rw [hv1, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
  have hr_right : ∀ (c : Γᵐᵒᵖ) (w), rFun (c • w) = c • rFun w := by
    intro c w
    dsimp only [rFun]
    rw [map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Pi.smul_apply]
    rcases w i with ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | tmul g₁ g₂ =>
      change eAll.symm (_ ⊗ₜ[k] pR (Pi.single (eIdx i).2 (MulOpposite.op (g₂ * c.unop)))) =
        c • eAll.symm (_ ⊗ₜ[k] pR (Pi.single (eIdx i).2 (MulOpposite.op g₂)))
      have h1 : pR (Pi.single (eIdx i).2 (MulOpposite.op (g₂ * c.unop))) =
          c • pR (Pi.single (eIdx i).2 (MulOpposite.op g₂)) := by
        rw [← pR.map_smul]; congr 1; funext x; by_cases h : x = (eIdx i).2
        · subst h; simp [MulOpposite.op_mul, smul_eq_mul]
        · simp [Pi.single_eq_of_ne h]
      rw [h1]
      exact hTens_right c _ _
    | add z₁ z₂ h₁ h₂ =>
      have hv1 : (c • FreeBimod.mk (z₁ + z₂)).val =
          (c • FreeBimod.mk z₁).val + (c • FreeBimod.mk z₂).val := by
        have : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [this, smul_add]; rfl
      rw [hv1, map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
  have hret : ∀ x, rFun (sFun x) = x := by
    intro x
    obtain ⟨z, rfl⟩ := eAll.symm.surjective x
    dsimp only [rFun, sFun]
    rw [eAll.apply_symm_apply]
    congr 1
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Fintype.sum_equiv eIdx _ (fun ab => fromFreeIdx ab (toFreeIdx ab (u ⊗ₜ[k] v)).val) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      change ∑ a : Fin n₁, ∑ b : Fin n₂,
          (pL (Pi.single a (sL u a))) ⊗ₜ[k] (pR (Pi.single b (sR v b))) = u ⊗ₜ[k] v
      simp_rw [← TensorProduct.tmul_sum, ← map_sum]
      have hsumR : ∑ b : Fin n₂, Pi.single b (sR v b) = sR v := by
        funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
        · simp
        · intro b' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hsumL : ∑ a : Fin n₁, Pi.single a (sL u a) = sL u := by
        funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hsumR, hpsR v, ← TensorProduct.sum_tmul, ← map_sum, hsumL, hpsL u]
    | add z₁ z₂ h₁ h₂ =>
      have hval : ∀ i, (toFreeIdx (eIdx i) (z₁ + z₂)).val =
          (toFreeIdx (eIdx i) z₁).val + (toFreeIdx (eIdx i) z₂).val := fun i => by
        rw [map_add]; rfl
      simp_rw [hval, map_add]
      rw [Finset.sum_add_distrib, h₁, h₂]
  exact ⟨n₁ * n₂,
    { toFun := sFun,
      map_add' := fun x₁ x₂ => by funext i; dsimp only [sFun]; rw [map_add, map_add]; rfl,
      map_smul_left' := hs_left, map_smul_right' := hs_right },
    { toFun := rFun, map_add' := fun w₁ w₂ => by
        dsimp only [rFun]
        have hval : ∀ i, ((w₁ + w₂) i).val = (w₁ i).val + (w₂ i).val := fun _ => rfl
        simp_rw [hval, map_add]
        rw [Finset.sum_add_distrib, map_add],
      map_smul_left' := hr_left, map_smul_right' := hr_right },
    hret⟩

/-- Every bimodule `BimodOfFunctor N (DualHomFunctor D j U)` with `U ∈ InAdd N` and
`indecProjRight D j ∈ InAdd N` is a `End N`-bimodule retract of a finite free `End N`-bimodule
`Fin d → FreeBimod k (End N)`. -/
theorem bimodOfDualHom_retract_freeBimod (D : SplitData k Λ)
    (N : RightMod Λ) (j : Fin D.m) (U : RightMod Λ)
    (hP : InAdd N (indecProjRight D j)) (hU : InAdd N U) :
    ∃ (d : ℕ)
      (s : BimodHom (End N) (BimodOfFunctor N (DualHomFunctor D j U)) (Fin d → FreeBimod k (End N)))
      (r : BimodHom (End N) (Fin d → FreeBimod k (End N)) (BimodOfFunctor N (DualHomFunctor D j U))),
      ∀ x, r.toFun (s.toFun x) = x := by
  obtain ⟨n₁, ⟨rP⟩⟩ := hP
  obtain ⟨n₂, ⟨rU⟩⟩ := hU
  let eL := yonLModFinPowerEquiv N n₁
  let frP : YonLMod N (indecProjRight D j) →ₗ[End N] YonLMod N (finPower N n₁) :=
    { toFun := fun u => ⟨rP.r ≫ u.val⟩
      map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun a u => YonLMod.ext (Category.assoc rP.r u.val a.asHom).symm }
  let fiP : YonLMod N (finPower N n₁) →ₗ[End N] YonLMod N (indecProjRight D j) :=
    { toFun := fun u => ⟨rP.i ≫ u.val⟩
      map_add' := fun _ _ => YonLMod.ext (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun a u => YonLMod.ext (Category.assoc rP.i u.val a.asHom).symm }
  let sL : YonLMod N (indecProjRight D j) →ₗ[End N] (Fin n₁ → End N) := eL.toLinearMap.comp frP
  let pL : (Fin n₁ → End N) →ₗ[End N] YonLMod N (indecProjRight D j) := fiP.comp eL.symm.toLinearMap
  have hpsL : ∀ u, pL (sL u) = u := fun u => by
    change (⟨rP.i ≫ (eL.symm (eL ⟨rP.r ≫ u.val⟩)).val⟩ : YonLMod N (indecProjRight D j)) = u
    rw [eL.symm_apply_apply]
    exact YonLMod.ext (by rw [← Category.assoc, rP.retract, Category.id_comp])
  let eR := yonRModFinPowerEquiv N n₂
  let fiU : YonRMod N U →ₗ[(End N)ᵐᵒᵖ] YonRMod N (finPower N n₂) :=
    { toFun := fun u => ⟨u.val ≫ rU.i⟩
      map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun c u => YonRMod.ext (Category.assoc c.unop.asHom u.val rU.i).symm }
  let frU : YonRMod N (finPower N n₂) →ₗ[(End N)ᵐᵒᵖ] YonRMod N U :=
    { toFun := fun u => ⟨u.val ≫ rU.r⟩
      map_add' := fun _ _ => YonRMod.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun c u => YonRMod.ext (Category.assoc c.unop.asHom u.val rU.r).symm }
  let sR : YonRMod N U →ₗ[(End N)ᵐᵒᵖ] (Fin n₂ → (End N)ᵐᵒᵖ) := eR.toLinearMap.comp fiU
  let pR : (Fin n₂ → (End N)ᵐᵒᵖ) →ₗ[(End N)ᵐᵒᵖ] YonRMod N U := frU.comp eR.symm.toLinearMap
  have hpsR : ∀ v, pR (sR v) = v := fun v => by
    change (⟨(eR.symm (eR ⟨v.val ≫ rU.i⟩)).val ≫ rU.r⟩ : YonRMod N U) = v
    rw [eR.symm_apply_apply]
    exact YonRMod.ext (by rw [Category.assoc, rU.retract, Category.comp_id])
  exact bimod_retract_freeBimod_of_tensor (k := k)
    (bimodDualHomEquiv D N j U)
    (bimodDualHomEquiv_symm_smul_left D N j U)
    (bimodDualHomEquiv_symm_smul_right D N j U)
    sL pL hpsL sR pR hpsR

/-- For any exact `k`-linear functor `Θ : RightMod Λ ⥤ RightMod Λ` taking values in
`IsSubcatInjective 𝒳`, `BimodOfFunctor N Θ` (where `N = Λ ⊞ I`) is a `End N`-bimodule retract
of a finite free `End N`-bimodule `Fin d → FreeBimod k (End N)`. -/
theorem bimodOfInjFunctor_retract_freeBimod [IsArtinianRing Λᵐᵒᵖ] (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (E : ExactApproxData k Λ 𝒳)
    (Θ : RightMod Λ ⥤ RightMod Λ) [Θ.Additive] [Θ.Linear k]
    (hΘ_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map Θ).ShortExact)
    (hΘ_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (Θ.obj M)) :
    let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
    ∃ (d : ℕ)
      (s : BimodHom (End N) (BimodOfFunctor N Θ) (Fin d → FreeBimod k (End N)))
      (r : BimodHom (End N) (Fin d → FreeBimod k (End N)) (BimodOfFunctor N Θ)),
      ∀ x, r.toFun (s.toFun x) = x := by
  let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
  let Γ := End N
  obtain ⟨ξ⟩ := injFunctor_iso_biproduct_dualHom D Θ hΘ_exact hΘ_inj
  -- For each `j : Fin D.m`, `Θ(S_j) ∈ IsSubcatInjective 𝒳 = InAdd I ⊆ InAdd N`.
  have hSummand : ∀ j : Fin D.m, ∃ (d : ℕ)
      (s : BimodHom Γ (BimodOfFunctor N (DualHomFunctor D j (Θ.obj (simpleRight D j))))
        (Fin d → FreeBimod k Γ))
      (r : BimodHom Γ (Fin d → FreeBimod k Γ)
        (BimodOfFunctor N (DualHomFunctor D j (Θ.obj (simpleRight D j))))),
      ∀ x, r.toFun (s.toFun x) = x := fun j => by
    have hU : InAdd N (Θ.obj (simpleRight D j)) := by
      apply inAdd_I_le_inAdd_N E.injCogen
      rw [← E.isSubcatInjective_eq_inAdd_injCogen hRes]
      exact hΘ_inj (simpleRight D j)
    exact bimodOfDualHom_retract_freeBimod D N j (Θ.obj (simpleRight D j))
      (indecProjRight_inAdd_N D E.injCogen j) hU
  choose ds ss rs hrs using hSummand
  -- Combine the finite family of retracts across `j : Fin D.m` via `Sigma ds ≃ Fin (∑ j, ds j)`.
  let Dtot := ∑ j : Fin D.m, ds j
  let eSig : Fin Dtot ≃ Σ j : Fin D.m, Fin (ds j) :=
    (Fintype.equivFinOfCardEq (Fintype.card_sigma (α := fun j => Fin (ds j)) |>.trans
      (by simp [Dtot]))).symm
  let U (j : Fin D.m) := Θ.obj (simpleRight D j)
  let G (X : RightMod Λ) : Fin D.m → RightMod Λ := fun j => (DualHomFunctor D j (U j)).obj X
  let proj_j (j : Fin D.m) (x : BimodOfFunctor N Θ) :
      BimodOfFunctor N (DualHomFunctor D j (U j)) :=
    ⟨x.val ≫ ξ.hom.app N ≫ biproduct.π (G N) j⟩
  let incl_j (j : Fin D.m) (y : BimodOfFunctor N (DualHomFunctor D j (U j))) :
      BimodOfFunctor N Θ :=
    ⟨y.val ≫ biproduct.ι (G N) j ≫ ξ.inv.app N⟩
  have hproj_left : ∀ j (a : Γ) x, proj_j j (a • x) = a • proj_j j x := fun j a x =>
    BimodOfFunctor.ext (by
      change (x.val ≫ Θ.map a.asHom) ≫ ξ.hom.app N ≫ biproduct.π (G N) j =
        (x.val ≫ ξ.hom.app N ≫ biproduct.π (G N) j) ≫ (DualHomFunctor D j (U j)).map a.asHom
      rw [Category.assoc, Category.assoc, ← Category.assoc (Θ.map a.asHom),
        ξ.hom.naturality a.asHom, Category.assoc]
      dsimp only [biproductDualHomFunctor, G, U]
      rw [biproduct.map_π, Category.assoc])
  have hincl_left : ∀ j (a : Γ) y, incl_j j (a • y) = a • incl_j j y := fun j a y =>
    BimodOfFunctor.ext (by
      change (y.val ≫ (DualHomFunctor D j (U j)).map a.asHom) ≫ biproduct.ι (G N) j ≫ ξ.inv.app N =
        (y.val ≫ biproduct.ι (G N) j ≫ ξ.inv.app N) ≫ Θ.map a.asHom
      have hmap : (DualHomFunctor D j (U j)).map a.asHom ≫ biproduct.ι (G N) j =
          biproduct.ι (G N) j ≫ (biproductDualHomFunctor D (fun j => U j)).map a.asHom := by
        dsimp only [biproductDualHomFunctor, G, U]
        exact (biproduct.ι_map (fun j => (DualHomFunctor D j (Θ.obj (simpleRight D j))).map a.asHom) j).symm
      rw [Category.assoc, ← Category.assoc _ (biproduct.ι (G N) j), hmap, Category.assoc,
        ξ.inv.naturality a.asHom, Category.assoc, Category.assoc])
  let sTot : BimodHom Γ (BimodOfFunctor N Θ) (Fin Dtot → FreeBimod k Γ) :=
    { toFun := fun x i => (ss (eSig i).1).toFun (proj_j (eSig i).1 x) (eSig i).2
      map_add' := fun x₁ x₂ => by
        funext i
        have hadd : proj_j (eSig i).1 (x₁ + x₂) = proj_j (eSig i).1 x₁ + proj_j (eSig i).1 x₂ :=
          BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
        rw [hadd, (ss (eSig i).1).map_add']; rfl
      map_smul_left' := fun a x => by
        funext i
        rw [hproj_left, (ss (eSig i).1).map_smul_left']; rfl
      map_smul_right' := fun c x => by
        funext i
        have hr : proj_j (eSig i).1 (c • x) = c • proj_j (eSig i).1 x :=
          BimodOfFunctor.ext (Category.assoc c.unop.asHom x.val _)
        rw [hr, (ss (eSig i).1).map_smul_right']; rfl }
  let rTot : BimodHom Γ (Fin Dtot → FreeBimod k Γ) (BimodOfFunctor N Θ) :=
    { toFun := fun w => ∑ j : Fin D.m,
        incl_j j ((rs j).toFun fun t => w (eSig.symm ⟨j, t⟩))
      map_add' := fun w₁ w₂ => by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hadd : (fun t => (w₁ + w₂) (eSig.symm ⟨j, t⟩)) =
            (fun t => w₁ (eSig.symm ⟨j, t⟩)) + (fun t => w₂ (eSig.symm ⟨j, t⟩)) := rfl
        rw [hadd, (rs j).map_add']
        exact BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a w => by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsm : (fun t => (a • w) (eSig.symm ⟨j, t⟩)) =
            a • (fun t => w (eSig.symm ⟨j, t⟩)) := rfl
        rw [hsm, (rs j).map_smul_left', hincl_left]
      map_smul_right' := fun c w => by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsm : (fun t => (c • w) (eSig.symm ⟨j, t⟩)) =
            c • (fun t => w (eSig.symm ⟨j, t⟩)) := rfl
        rw [hsm, (rs j).map_smul_right']
        exact BimodOfFunctor.ext (Category.assoc c.unop.asHom _ _) }
  refine ⟨Dtot, sTot, rTot, fun x => ?_⟩
  change ∑ j : Fin D.m, incl_j j ((rs j).toFun fun t =>
      (ss (eSig (eSig.symm ⟨j, t⟩)).1).toFun (proj_j (eSig (eSig.symm ⟨j, t⟩)).1 x)
        (eSig (eSig.symm ⟨j, t⟩)).2) = x
  have hterm : ∀ j : Fin D.m,
      (fun t => (ss (eSig (eSig.symm ⟨j, t⟩)).1).toFun
        (proj_j (eSig (eSig.symm ⟨j, t⟩)).1 x) (eSig (eSig.symm ⟨j, t⟩)).2) =
      (ss j).toFun (proj_j j x) := fun j => by
    funext t; rw [eSig.apply_symm_apply]
  simp_rw [hterm, hrs]
  apply BimodOfFunctor.ext
  have hsum_val : ∀ (s : Finset (Fin D.m)) (f : Fin D.m → BimodOfFunctor N Θ),
      (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).val + ·) ih
  rw [hsum_val]
  calc ∑ j : Fin D.m, (x.val ≫ ξ.hom.app N ≫ biproduct.π (G N) j) ≫
          biproduct.ι (G N) j ≫ ξ.inv.app N
      = x.val ≫ ξ.hom.app N ≫ (∑ j : Fin D.m, biproduct.π (G N) j ≫ biproduct.ι (G N) j) ≫
          ξ.inv.app N := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = x.val ≫ ξ.hom.app N ≫ 𝟙 (⨁ G N) ≫ ξ.inv.app N := by rw [biproduct.total]
    _ = x.val := by rw [Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

/-- Any split epimorphism `π : X → Y` of `Γ`-bimodules whose kernel admits a `Γ`-bimodule
retraction into a finite free `Γ`-bimodule is stably invertible (`IsStablyIso k Γ π`). -/
theorem isStablyIso_of_splitEpi_retract_freeBimod {Γ : Type u} [Ring Γ] [Algebra k Γ]
    {X Y K : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup K]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ K] [Module Γᵐᵒᵖ K]
    (π : BimodHom Γ X Y) (sec : BimodHom Γ Y X) (hπs : ∀ y, π.toFun (sec.toFun y) = y)
    (ιK : BimodHom Γ K X) (rK : BimodHom Γ X K)
    (hsum : ∀ x, ιK.toFun (rK.toFun x) + sec.toFun (π.toFun x) = x)
    (d : ℕ) (sF : BimodHom Γ K (Fin d → FreeBimod k Γ))
    (rF : BimodHom Γ (Fin d → FreeBimod k Γ) K) (hret : ∀ z, rF.toFun (sF.toFun z) = z) :
    IsStablyIso k Γ π := by
  refine ⟨sec, ?_, ?_⟩
  · -- `sec ∘ π` is stably equal to `id_X`: `sec (π x) - x = - ιK (rK x) = (-ιK ∘ rF) (sF (rK x))`.
    refine ⟨d,
      { toFun := fun x => sF.toFun (rK.toFun x)
        map_add' := fun x₁ x₂ => by rw [rK.map_add', sF.map_add']
        map_smul_left' := fun a x => by rw [rK.map_smul_left', sF.map_smul_left']
        map_smul_right' := fun c x => by rw [rK.map_smul_right', sF.map_smul_right'] },
      { toFun := fun w => -ιK.toFun (rF.toFun w)
        map_add' := fun w₁ w₂ => by rw [rF.map_add', ιK.map_add', neg_add]
        map_smul_left' := fun a w => by rw [rF.map_smul_left', ιK.map_smul_left', smul_neg]
        map_smul_right' := fun c w => by rw [rF.map_smul_right', ιK.map_smul_right', smul_neg] },
      fun x => ?_⟩
    change sec.toFun (π.toFun x) - x = -ιK.toFun (rF.toFun (sF.toFun (rK.toFun x)))
    rw [hret]
    calc sec.toFun (π.toFun x) - x
        = sec.toFun (π.toFun x) - (ιK.toFun (rK.toFun x) + sec.toFun (π.toFun x)) := by rw [hsum x]
      _ = -ιK.toFun (rK.toFun x) := by abel
  · -- `π ∘ sec = id_Y`, so the difference is `0`, which factors through `Fin 0 → FreeBimod k Γ`.
    refine ⟨0,
      { toFun := fun _ i => i.elim0, map_add' := fun _ _ => funext fun i => i.elim0,
        map_smul_left' := fun _ _ => funext fun i => i.elim0,
        map_smul_right' := fun _ _ => funext fun i => i.elim0 },
      { toFun := fun _ => 0, map_add' := fun _ _ => (add_zero 0).symm,
        map_smul_left' := fun _ _ => (smul_zero _).symm,
        map_smul_right' := fun _ _ => (smul_zero _).symm },
      fun y => ?_⟩
    change π.toFun (sec.toFun y) - y = 0
    rw [hπs y, sub_self]

/-- Helper: evaluating `D_Γ.rightProjEnd (BimodOfFunctor N F)` on `(yonRFunctor k N).obj X`
produces an object isomorphic to `(yonRFunctor k N).obj (F.obj X)`. -/
private theorem rightProjEnd_bimodOfFunctor_yonR
    (N : RightMod Λ)
    [Module.Finite k (End N)] [Module.Finite k (End N)ᵐᵒᵖ]
    [IsNoetherianRing (End N)ᵐᵒᵖ]
    (D_Γ : SplitData k (End N))
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    [Module.Projective (End N) (BimodOfFunctor N F)]
    [Module.Projective (End N)ᵐᵒᵖ (BimodOfFunctor N F)]
    {X : RightMod Λ} (hX : InAdd N X) :
    ∃ (PF : RightMod (End N)) (hPF : isRightProj (End N) PF),
      Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) ∧
      D_Γ.rightProjEnd (BimodOfFunctor N F)
        (PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX)) =
      PropSplitK0.of PF hPF := by
  obtain ⟨PF, hPF, ⟨ePF⟩, hEq⟩ := D_Γ.rightProjEnd_of (BimodOfFunctor N F)
    ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX)
  let instStd : Module k (YonRMod N X) := inferInstance
  have hmodK : Module.compHom (YonRMod N X) (algebraMap k (End N)ᵐᵒᵖ) = instStd := by
    apply Module.ext; funext c u; apply YonRMod.ext
    change (algebraMap k (End N) c).asHom ≫ u.val = c • u.val
    rw [Algebra.algebraMap_eq_smul_one]
    change (c • 𝟙 N) ≫ u.val = c • u.val
    rw [Linear.smul_comp, Category.id_comp]
  have hIso : Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) := by
    have hTrans : ∀ (inst : Module k (YonRMod N X)),
        inst = instStd →
        (letI : Module k (YonRMod N X) := inst
         letI := BalancedTensor.rightModule k (End N) (YonRMod N X) (BimodOfFunctor N F)
         Nonempty (PF.obj ≅ ModuleCat.of (End N)ᵐᵒᵖ
           (BalancedTensor k (End N) (YonRMod N X) (BimodOfFunctor N F)))) →
        Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) := by
      rintro _ rfl ⟨e0⟩
      exact ⟨fgIsoMk (e0 ≪≫ LinearEquiv.toModuleIso (yonRBalancedTensorEquiv N F hX))⟩
    exact hTrans _ hmodK ⟨ePF⟩
  exact ⟨PF, hPF, hIso, hEq⟩

/-- Helper: evaluating `D_Γ.leftProjEnd (BimodOfFunctor N F)` on `(yonLFunctor k N).obj (op X)`
produces a left `End N`-module whose underlying `ModuleCat (End N)` object is isomorphic to
`HomToFMod N F X`. -/
private theorem leftProjEnd_bimodOfFunctor_yonL
    (N : RightMod Λ)
    [Module.Finite k (End N)] [IsNoetherianRing (End N)]
    (D_Γ : SplitData k (End N))
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    [Module.Projective (End N) (BimodOfFunctor N F)]
    [Module.Projective (End N)ᵐᵒᵖ (BimodOfFunctor N F)]
    {X : RightMod Λ} (hX : InAdd N X) :
    ∃ (QF : LeftMod (End N)) (hQF : isLeftProj (End N) QF),
      Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) ∧
      D_Γ.leftProjEnd (BimodOfFunctor N F)
        (PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X))
          (yonLFunctor_isLeftProj (k := k) N hX)) =
      PropSplitK0.of QF hQF := by
  obtain ⟨QF, hQF, ⟨eQF⟩, hEq⟩ := D_Γ.leftProjEnd_of (BimodOfFunctor N F)
    ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX)
  let instStd : Module k (YonLMod N X) := inferInstance
  have hmodK : Module.compHom (YonLMod N X) (algebraMap k (End N)) = instStd := by
    apply Module.ext; funext c u; apply YonLMod.ext
    change u.val ≫ (algebraMap k (End N) c).asHom = c • u.val
    rw [Algebra.algebraMap_eq_smul_one]
    change u.val ≫ (c • 𝟙 N) = c • u.val
    rw [Linear.comp_smul, Category.comp_id]
  have hIso : Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) := by
    have hTrans : ∀ (inst : Module k (YonLMod N X)),
        inst = instStd →
        (letI : Module k (YonLMod N X) := inst
         letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N F) (YonLMod N X)
         Nonempty (QF.obj ≅ ModuleCat.of (End N)
           (BalancedTensor k (End N) (BimodOfFunctor N F) (YonLMod N X)))) →
        Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) := by
      rintro _ rfl ⟨e0⟩
      exact ⟨e0 ≪≫ LinearEquiv.toModuleIso (yonLBalancedTensorEquiv N F hX)⟩
    exact hTrans _ hmodK ⟨eQF⟩
  exact ⟨QF, hQF, hIso, hEq⟩

/-- Precomposing a stably invertible bimodule homomorphism with a bimodule isomorphism yields a
stably invertible bimodule homomorphism. -/
private theorem isStablyIso_comp_bimodEquiv
    {Γ : Type u} [Ring Γ] [Algebra k Γ]
    {X Y Z : Type u}
    [AddCommGroup X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    {f : BimodHom Γ Y Z} (hf : IsStablyIso k Γ f)
    (e : BimodHom Γ X Y) (eInv : BimodHom Γ Y X)
    (hleft : ∀ x, eInv.toFun (e.toFun x) = x) (hright : ∀ y, e.toFun (eInv.toFun y) = y) :
    IsStablyIso k Γ
      { toFun := fun x => f.toFun (e.toFun x)
        map_add' := fun x₁ x₂ => by rw [e.map_add', f.map_add']
        map_smul_left' := fun a x => by rw [e.map_smul_left', f.map_smul_left']
        map_smul_right' := fun c x => by rw [e.map_smul_right', f.map_smul_right'] } := by
  obtain ⟨g, ⟨n₁, a₁, b₁, h₁⟩, ⟨n₂, a₂, b₂, h₂⟩⟩ := hf
  refine ⟨{
      toFun := fun z => eInv.toFun (g.toFun z)
      map_add' := fun z₁ z₂ => by rw [g.map_add', eInv.map_add']
      map_smul_left' := fun a z => by rw [g.map_smul_left', eInv.map_smul_left']
      map_smul_right' := fun c z => by rw [g.map_smul_right', eInv.map_smul_right'] },
    ⟨n₁,
      { toFun := fun x => a₁.toFun (e.toFun x)
        map_add' := fun x₁ x₂ => by rw [e.map_add', a₁.map_add']
        map_smul_left' := fun a x => by rw [e.map_smul_left', a₁.map_smul_left']
        map_smul_right' := fun c x => by rw [e.map_smul_right', a₁.map_smul_right'] },
      { toFun := fun w => eInv.toFun (b₁.toFun w)
        map_add' := fun w₁ w₂ => by rw [b₁.map_add', eInv.map_add']
        map_smul_left' := fun a w => by rw [b₁.map_smul_left', eInv.map_smul_left']
        map_smul_right' := fun c w => by rw [b₁.map_smul_right', eInv.map_smul_right'] },
      fun x => by
        change eInv.toFun (g.toFun (f.toFun (e.toFun x))) - x =
          eInv.toFun (b₁.toFun (a₁.toFun (e.toFun x)))
        have hstep : g.toFun (f.toFun (e.toFun x)) - e.toFun x = b₁.toFun (a₁.toFun (e.toFun x)) :=
          h₁ (e.toFun x)
        rw [← hstep]
        have hsub : ∀ y₁ y₂ : Y, eInv.toFun (y₁ - y₂) = eInv.toFun y₁ - eInv.toFun y₂ := fun y₁ y₂ => by
          have := eInv.map_add' (y₁ - y₂) y₂
          rw [sub_add_cancel] at this
          exact eq_sub_of_add_eq this.symm
        rw [hsub, hleft x]⟩,
    ⟨n₂, a₂, b₂, fun z => by
        change f.toFun (e.toFun (eInv.toFun (g.toFun z))) - z = b₂.toFun (a₂.toFun z)
        rw [hright (g.toFun z)]
        exact h₂ z⟩⟩

/-! ### 8. Split-free tensor endomorphisms, Proposition 4.2, and Proposition 4.4 -/

section SplitFreeTensorEnd

variable {Γ : Type u} [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]

/-- Helper: `FGModuleCat` binary biproduct `(A ⊞ B).obj` is `R`-linearly equivalent to
`A.obj × B.obj`. -/
noncomputable def fgBiprodProdEquiv {R : Type u} [Ring R] [IsNoetherianRing R]
    (A B : FGModuleCat.{u} R) : (A ⊞ B).obj ≃ₗ[R] A.obj × B.obj where
  toFun z := ((biprod.fst : A ⊞ B ⟶ A).hom.hom z, (biprod.snd : A ⊞ B ⟶ B).hom.hom z)
  invFun p := (biprod.inl : A ⟶ A ⊞ B).hom.hom p.1 + (biprod.inr : B ⟶ A ⊞ B).hom.hom p.2
  left_inv z := congrArg (fun h : A ⊞ B ⟶ A ⊞ B => h.hom.hom z) (biprod.total (X := A) (Y := B))
  right_inv := fun ⟨a, b⟩ => by
    refine Prod.ext ?_ ?_
    · change (biprod.fst : A ⊞ B ⟶ A).hom.hom
        ((biprod.inl : A ⟶ A ⊞ B).hom.hom a + (biprod.inr : B ⟶ A ⊞ B).hom.hom b) = a
      rw [map_add]
      have h1 := congrArg (fun h : A ⟶ A => h.hom.hom a) (biprod.inl_fst (X := A) (Y := B))
      have h2 := congrArg (fun h : B ⟶ A => h.hom.hom b) (biprod.inr_fst (X := A) (Y := B))
      change ((biprod.inl : A ⟶ A ⊞ B) ≫ (biprod.fst : A ⊞ B ⟶ A)).hom.hom a +
        ((biprod.inr : B ⟶ A ⊞ B) ≫ (biprod.fst : A ⊞ B ⟶ A)).hom.hom b = a
      rw [h1, h2]; exact add_zero a
    · change (biprod.snd : A ⊞ B ⟶ B).hom.hom
        ((biprod.inl : A ⟶ A ⊞ B).hom.hom a + (biprod.inr : B ⟶ A ⊞ B).hom.hom b) = b
      rw [map_add]
      have h1 := congrArg (fun h : A ⟶ B => h.hom.hom a) (biprod.inl_snd (X := A) (Y := B))
      have h2 := congrArg (fun h : B ⟶ B => h.hom.hom b) (biprod.inr_snd (X := A) (Y := B))
      change ((biprod.inl : A ⟶ A ⊞ B) ≫ (biprod.snd : A ⊞ B ⟶ B)).hom.hom a +
        ((biprod.inr : B ⟶ A ⊞ B) ≫ (biprod.snd : A ⊞ B ⟶ B)).hom.hom b = b
      rw [h1, h2]; exact zero_add b
  map_add' z₁ z₂ := Prod.ext (map_add _ z₁ z₂) (map_add _ z₁ z₂)
  map_smul' r z := Prod.ext (LinearMap.map_smul _ r z) (LinearMap.map_smul _ r z)

/-- The split-free left tensor endomorphism `U ⊗_Γ -` on `K₀^sp(proj Γ)` for any finite-dimensional
`k`-algebra `Γ` and any finite-dimensional left-projective `Γ`-bimodule `U`. -/
noncomputable def leftTensorEnd (k Γ : Type u) [Field k] [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γ U] :
    letI := IsNoetherianRing.of_finite k Γ
    PropSplitK0 (isLeftProj Γ) →ₗ[ℤ] PropSplitK0 (isLeftProj Γ) := by
  let _ := IsNoetherianRing.of_finite k Γ
  let mkObj (Q : LeftMod Γ) : LeftMod Γ :=
    letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
    haveI : IsScalarTower k Γ Q.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x)
      rw [Algebra.smul_def, mul_smul]⟩
    haveI : Module.Finite k Q.obj := Module.Finite.trans Γ Q.obj
    letI := BalancedTensor.leftModule k Γ U Q.obj
    haveI : Module.Finite k (BalancedTensor k Γ U Q.obj) := inferInstance
    haveI : Module.Finite Γ (BalancedTensor k Γ U Q.obj) :=
      Module.Finite.of_restrictScalars_finite k Γ _
    FGModuleCat.of Γ (BalancedTensor k Γ U Q.obj)
  have hmkProj : ∀ (Q : LeftMod Γ), isLeftProj Γ Q → isLeftProj Γ (mkObj Q) := fun Q hQ => by
    let _ : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
    have : IsScalarTower k Γ Q.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x)
      rw [Algebra.smul_def, mul_smul]⟩
    have : Module.Finite k Q.obj := Module.Finite.trans Γ Q.obj
    have : Module.Projective Γ Q.obj := module_projective_of_fgModuleCat_projective Q hQ
    let _ := BalancedTensor.leftModule k Γ U Q.obj
    have : Module.Finite k (BalancedTensor k Γ U Q.obj) := inferInstance
    have : Module.Finite Γ (BalancedTensor k Γ U Q.obj) :=
      Module.Finite.of_restrictScalars_finite k Γ _
    have : Module.Projective Γ (BalancedTensor k Γ U Q.obj) := balancedTensor_leftProjective
    exact fgModuleCat_projective_of_module_projective (mkObj Q)
  refine (PropSplitK0.lift (fun Q hQ => PropSplitK0.of (mkObj Q) (hmkProj Q hQ)) ?_ ?_).toIntLinearMap
  · intro A B hA hB ⟨e⟩
    let _ : Module k A.obj := Module.compHom A.obj (algebraMap k Γ)
    let _ : Module k B.obj := Module.compHom B.obj (algebraMap k Γ)
    have : IsScalarTower k Γ A.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
    have : IsScalarTower k Γ B.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
    let _ := BalancedTensor.leftModule k Γ U A.obj
    let _ := BalancedTensor.leftModule k Γ U B.obj
    let fK : A.obj →ₗ[k] B.obj :=
      { toFun := e.hom.hom.hom
        map_add' := e.hom.hom.hom.map_add'
        map_smul' := fun c x => e.hom.hom.hom.map_smul' (algebraMap k Γ c) x }
    let gK : B.obj →ₗ[k] A.obj :=
      { toFun := e.inv.hom.hom
        map_add' := e.inv.hom.hom.map_add'
        map_smul' := fun c y => e.inv.hom.hom.map_smul' (algebraMap k Γ c) y }
    let φ := balancedMap (k := k) (Γ := Γ) (M := U) (M' := U) LinearMap.id fK
      (fun _ _ => rfl) (fun r x => e.hom.hom.hom.map_smul' r x)
    let ψ := balancedMap (k := k) (Γ := Γ) (M := U) (M' := U) LinearMap.id gK
      (fun _ _ => rfl) (fun r y => e.inv.hom.hom.map_smul' r y)
    let eEquiv : BalancedTensor k Γ U A.obj ≃ₗ[Γ] BalancedTensor k Γ U B.obj :=
      { toFun := φ
        invFun := ψ
        left_inv := fun z => by
          induction z using balancedTensor_inductionOn with
          | tmul u a =>
            change BalancedTensor.tmul u ((e.hom ≫ e.inv).hom.hom a) = BalancedTensor.tmul u a
            rw [Iso.hom_inv_id]; rfl
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        right_inv := fun z => by
          induction z using balancedTensor_inductionOn with
          | tmul u b =>
            change BalancedTensor.tmul u ((e.inv ≫ e.hom).hom.hom b) = BalancedTensor.tmul u b
            rw [Iso.inv_hom_id]; rfl
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        map_add' := φ.map_add'
        map_smul' := fun r z => by
          induction z using balancedTensor_inductionOn with
          | tmul u a => rfl
          | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
    exact PropSplitK0.of_congr (hmkProj A hA) (hmkProj B hB)
      (fgIsoMk (LinearEquiv.toModuleIso eEquiv))
  · intro A B hA hB hAB
    let _ : Module k A.obj := Module.compHom A.obj (algebraMap k Γ)
    let _ : Module k B.obj := Module.compHom B.obj (algebraMap k Γ)
    let _ : Module k (A ⊞ B).obj := Module.compHom (A ⊞ B).obj (algebraMap k Γ)
    have : IsScalarTower k Γ A.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
    have : IsScalarTower k Γ B.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
    have : IsScalarTower k Γ (A ⊞ B).obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
    let _ := BalancedTensor.leftModule k Γ U A.obj
    let _ := BalancedTensor.leftModule k Γ U B.obj
    let _ := BalancedTensor.leftModule k Γ U (A ⊞ B).obj
    let _ := BalancedTensor.leftModule k Γ U (A.obj × B.obj)
    let eBip := fgBiprodProdEquiv A B
    let fK : (A ⊞ B).obj →ₗ[k] A.obj × B.obj :=
      { toFun := eBip, map_add' := eBip.map_add',
        map_smul' := fun c x => eBip.map_smul' (algebraMap k Γ c) x }
    let gK : A.obj × B.obj →ₗ[k] (A ⊞ B).obj :=
      { toFun := eBip.symm, map_add' := eBip.symm.map_add',
        map_smul' := fun c y => eBip.symm.map_smul' (algebraMap k Γ c) y }
    let φ1 := balancedMap (k := k) (Γ := Γ) (M := U) (M' := U) LinearMap.id fK
      (fun _ _ => rfl) (fun r x => eBip.map_smul' r x)
    let ψ1 := balancedMap (k := k) (Γ := Γ) (M := U) (M' := U) LinearMap.id gK
      (fun _ _ => rfl) (fun r y => eBip.symm.map_smul' r y)
    let e1 : BalancedTensor k Γ U (A ⊞ B).obj ≃ₗ[Γ] BalancedTensor k Γ U (A.obj × B.obj) :=
      { toFun := φ1, invFun := ψ1
        left_inv := fun z => by
          induction z using balancedTensor_inductionOn with
          | tmul u x => change BalancedTensor.tmul u (eBip.symm (eBip x)) = _; rw [eBip.symm_apply_apply]
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        right_inv := fun z => by
          induction z using balancedTensor_inductionOn with
          | tmul u p => change BalancedTensor.tmul u (eBip (eBip.symm p)) = _; rw [eBip.apply_symm_apply]
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        map_add' := φ1.map_add'
        map_smul' := fun r z => by
          induction z using balancedTensor_inductionOn with
          | tmul u x => rfl
          | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
    let e2k := balancedTensorProdRight (k := k) (Γ := Γ) (M := U) (N₁ := A.obj) (N₂ := B.obj)
    let e2 : BalancedTensor k Γ U (A.obj × B.obj) ≃ₗ[Γ]
        BalancedTensor k Γ U A.obj × BalancedTensor k Γ U B.obj :=
      { toFun := e2k, invFun := e2k.symm,
        left_inv := e2k.left_inv, right_inv := e2k.right_inv,
        map_add' := e2k.map_add'
        map_smul' := fun r z => by
          induction z using balancedTensor_inductionOn with
          | tmul u p => rfl
          | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
    let e3 : (mkObj A ⊞ mkObj B).obj ≃ₗ[Γ]
        BalancedTensor k Γ U A.obj × BalancedTensor k Γ U B.obj :=
      fgBiprodProdEquiv (mkObj A) (mkObj B)
    have hBipP : isLeftProj Γ (mkObj A ⊞ mkObj B) :=
      have : Projective (mkObj A) := hmkProj A hA
      have : Projective (mkObj B) := hmkProj B hB
      inferInstanceAs (Projective _)
    rw [PropSplitK0.of_congr (hmkProj (A ⊞ B) hAB) hBipP
        (fgIsoMk (LinearEquiv.toModuleIso ((e1.trans e2).trans e3.symm))),
      PropSplitK0.of_biprod (hmkProj A hA) (hmkProj B hB) hBipP]

/-- `leftTensorEnd k Γ U` sends `[Q]` to `[U ⊗_Γ Q]` for every finitely generated projective left
`Γ`-module `Q`. -/
theorem leftTensorEnd_of (k Γ : Type u) [Field k] [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γ U]
    (Q : LeftMod Γ) (hQ : letI := IsNoetherianRing.of_finite k Γ; isLeftProj Γ Q) :
    letI := IsNoetherianRing.of_finite k Γ
    ∃ (UQ : LeftMod Γ) (hUQ : isLeftProj Γ UQ),
      (letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
       letI := BalancedTensor.leftModule k Γ U Q.obj
       Nonempty (UQ.obj ≅ ModuleCat.of Γ (BalancedTensor k Γ U Q.obj))) ∧
      leftTensorEnd k Γ U (PropSplitK0.of Q hQ) = PropSplitK0.of UQ hUQ := by
  let _ := IsNoetherianRing.of_finite k Γ
  let _ : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
  have : IsScalarTower k Γ Q.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k Γ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k Q.obj := Module.Finite.trans Γ Q.obj
  have : Module.Projective Γ Q.obj := module_projective_of_fgModuleCat_projective Q hQ
  let _ := BalancedTensor.leftModule k Γ U Q.obj
  have : Module.Finite k (BalancedTensor k Γ U Q.obj) := inferInstance
  have : Module.Finite Γ (BalancedTensor k Γ U Q.obj) :=
    Module.Finite.of_restrictScalars_finite k Γ _
  have : Module.Projective Γ (BalancedTensor k Γ U Q.obj) := balancedTensor_leftProjective
  let UQ : LeftMod Γ := FGModuleCat.of Γ (BalancedTensor k Γ U Q.obj)
  have hUQ : isLeftProj Γ UQ := fgModuleCat_projective_of_module_projective UQ
  refine ⟨UQ, hUQ, ⟨Iso.refl _⟩, ?_⟩
  have hToInt : ∀ (f : PropSplitK0 (isLeftProj Γ) →+ PropSplitK0 (isLeftProj Γ)) (x),
      f.toIntLinearMap x = f x := fun _ _ => rfl
  have hlift : ∀ (f : ∀ X : LeftMod Γ, isLeftProj Γ X → PropSplitK0 (isLeftProj Γ))
      (hiso) (hbip), PropSplitK0.lift f hiso hbip (PropSplitK0.of Q hQ) = f Q hQ :=
    fun f hiso hbip => PropSplitK0.lift_of f hiso hbip Q hQ
  unfold leftTensorEnd
  dsimp only
  rw [hToInt, hlift]

/-- When `Γ` is split (`D : SplitData k Γ`), `leftTensorEnd k Γ U` agrees with `D.leftProjEnd U`. -/
theorem leftTensorEnd_eq_splitData (D : SplitData k Γ)
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γ U] [Module.Projective Γᵐᵒᵖ U] :
    leftTensorEnd k Γ U = D.leftProjEnd U := by
  let _ := IsNoetherianRing.of_finite k Γ
  suffices hAdd : (leftTensorEnd k Γ U).toAddMonoidHom = (D.leftProjEnd U).toAddMonoidHom by
    apply LinearMap.ext; intro x; exact DFunLike.congr_fun hAdd x
  apply PropSplitK0.hom_ext; intro Q hQ
  change leftTensorEnd k Γ U (PropSplitK0.of Q hQ) = D.leftProjEnd U (PropSplitK0.of Q hQ)
  obtain ⟨UQ₁, hUQ₁, ⟨e₁⟩, h₁⟩ := leftTensorEnd_of k Γ U Q hQ
  obtain ⟨UQ₂, hUQ₂, ⟨e₂⟩, h₂⟩ := D.leftProjEnd_of U Q hQ
  rw [h₁, h₂]
  exact PropSplitK0.of_congr hUQ₁ hUQ₂ (fgIsoMk (e₁ ≪≫ e₂.symm))

/-- The split-free right tensor endomorphism `- ⊗_Γ U` on `K₀^sp(proj Γᵒᵖ)` for any
finite-dimensional `k`-algebra `Γ` and any finite-dimensional right-projective `Γ`-bimodule `U`,
defined by duality as `leftTensorEnd k Γᵐᵒᵖ (BimodOp U)`. -/
noncomputable def rightTensorEnd (k Γ : Type u) [Field k] [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γᵐᵒᵖ U] :
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    PropSplitK0 (isRightProj Γ) →ₗ[ℤ] PropSplitK0 (isRightProj Γ) :=
  haveI : Module.Finite k Γᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Γ))
  leftTensorEnd k Γᵐᵒᵖ (BimodOp U)

/-- `rightTensorEnd k Γ U` sends `[P]` to `[P ⊗_Γ U]` for every finitely generated projective
right `Γ`-module `P`. -/
theorem rightTensorEnd_of (k Γ : Type u) [Field k] [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γᵐᵒᵖ U]
    (P : RightMod Γ) (hP : letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ; isRightProj Γ P) :
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    ∃ (PU : RightMod Γ) (hPU : isRightProj Γ PU),
      (letI : Module k P.obj := Module.compHom P.obj (algebraMap k Γᵐᵒᵖ)
       letI := BalancedTensor.rightModule k Γ P.obj U
       Nonempty (PU.obj ≅ ModuleCat.of Γᵐᵒᵖ (BalancedTensor k Γ P.obj U))) ∧
      rightTensorEnd k Γ U (PropSplitK0.of P hP) = PropSplitK0.of PU hPU := by
  let _ := IsNoetherianRing.of_finite k Γᵐᵒᵖ
  have : Module.Finite k Γᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Γ))
  obtain ⟨PU, hPU, ⟨eIso⟩, hEq⟩ := leftTensorEnd_of k Γᵐᵒᵖ (BimodOp U) P hP
  let _ : Module k P.obj := Module.compHom P.obj (algebraMap k Γᵐᵒᵖ)
  have : IsScalarTower k Γᵐᵒᵖ P.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k Γᵐᵒᵖ c) • (r • x); rw [Algebra.smul_def, mul_smul]⟩
  let eSwap := BimodOp.balancedTensorRightModuleEquiv (k := k) (Γ := Γ) (P := P.obj) (B := U)
  exact ⟨PU, hPU, ⟨eIso ≪≫ LinearEquiv.toModuleIso eSwap⟩, hEq⟩

/-- When `Γ` is split (`D : SplitData k Γ`), `rightTensorEnd k Γ U` agrees with `D.rightProjEnd U`. -/
theorem rightTensorEnd_eq_splitData (D : SplitData k Γ)
    (U : Type u) [AddCommGroup U] [Module k U] [Module Γ U] [Module Γᵐᵒᵖ U]
    [SMulCommClass Γ Γᵐᵒᵖ U] [IsScalarTower k Γ U] [IsScalarTower k Γᵐᵒᵖ U]
    [Module.Finite k U] [Module.Projective Γ U] [Module.Projective Γᵐᵒᵖ U] :
    rightTensorEnd k Γ U = D.rightProjEnd U := by
  have : Module.Finite k Γᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Γ))
  exact leftTensorEnd_eq_splitData (k := k) D.op (BimodOp U)

end SplitFreeTensorEnd

/-- Split-free helper: evaluating `rightTensorEnd k (End N) (BimodOfFunctor N F)` on
`(yonRFunctor k N).obj X` produces an object isomorphic to `(yonRFunctor k N).obj (F.obj X)`. -/
private theorem rightTensorEnd_bimodOfFunctor_yonR
    (N : RightMod Λ)
    [Module.Finite k (End N)] [Module.Finite k (End N)ᵐᵒᵖ]
    [IsNoetherianRing (End N)ᵐᵒᵖ]
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    [Module.Projective (End N)ᵐᵒᵖ (BimodOfFunctor N F)]
    {X : RightMod Λ} (hX : InAdd N X) :
    ∃ (PF : RightMod (End N)) (hPF : isRightProj (End N) PF),
      Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) ∧
      rightTensorEnd k (End N) (BimodOfFunctor N F)
        (PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX)) =
      PropSplitK0.of PF hPF := by
  obtain ⟨PF, hPF, ⟨ePF⟩, hEq⟩ := rightTensorEnd_of k (End N) (BimodOfFunctor N F)
    ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX)
  let instStd : Module k (YonRMod N X) := inferInstance
  have hmodK : Module.compHom (YonRMod N X) (algebraMap k (End N)ᵐᵒᵖ) = instStd := by
    apply Module.ext; funext c u; apply YonRMod.ext
    change (algebraMap k (End N) c).asHom ≫ u.val = c • u.val
    rw [Algebra.algebraMap_eq_smul_one]
    change (c • 𝟙 N) ≫ u.val = c • u.val
    rw [Linear.smul_comp, Category.id_comp]
  have hIso : Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) := by
    have hTrans : ∀ (inst : Module k (YonRMod N X)),
        inst = instStd →
        Nonempty (PF.obj ≅ ModuleCat.of (End N)ᵐᵒᵖ
          (@BalancedTensor k _ (End N) _ _ (YonRMod N X) (BimodOfFunctor N F) _ _ inst _ _ _)) →
        Nonempty (PF ≅ (yonRFunctor k N).obj (F.obj X)) := by
      rintro _ rfl ⟨e0⟩
      exact ⟨fgIsoMk (e0 ≪≫ LinearEquiv.toModuleIso (yonRBalancedTensorEquiv N F hX))⟩
    exact hTrans _ hmodK ⟨ePF⟩
  exact ⟨PF, hPF, hIso, hEq⟩

/-- Split-free helper: evaluating `leftTensorEnd k (End N) (BimodOfFunctor N F)` on
`(yonLFunctor k N).obj (op X)` produces an object isomorphic to `HomToFMod N F X`. -/
private theorem leftTensorEnd_bimodOfFunctor_yonL
    (N : RightMod Λ)
    [Module.Finite k (End N)] [IsNoetherianRing (End N)]
    (F : RightMod Λ ⥤ RightMod Λ) [F.Additive] [F.Linear k]
    [Module.Projective (End N) (BimodOfFunctor N F)]
    {X : RightMod Λ} (hX : InAdd N X) :
    ∃ (QF : LeftMod (End N)) (hQF : isLeftProj (End N) QF),
      Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) ∧
      leftTensorEnd k (End N) (BimodOfFunctor N F)
        (PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X))
          (yonLFunctor_isLeftProj (k := k) N hX)) =
      PropSplitK0.of QF hQF := by
  obtain ⟨QF, hQF, ⟨eQF⟩, hEq⟩ := leftTensorEnd_of k (End N) (BimodOfFunctor N F)
    ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX)
  let instStd : Module k (YonLMod N X) := inferInstance
  have hmodK : Module.compHom (YonLMod N X) (algebraMap k (End N)) = instStd := by
    apply Module.ext; funext c u; apply YonLMod.ext
    change u.val ≫ (algebraMap k (End N) c).asHom = c • u.val
    rw [Algebra.algebraMap_eq_smul_one]
    change u.val ≫ (c • 𝟙 N) = c • u.val
    rw [Linear.comp_smul, Category.comp_id]
  have hIso : Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) := by
    have hTrans : ∀ (inst : Module k (YonLMod N X)),
        inst = instStd →
        Nonempty (QF.obj ≅ ModuleCat.of (End N)
          (@BalancedTensor k _ (End N) _ _ (BimodOfFunctor N F) (YonLMod N X) _ _ _ inst _ _)) →
        Nonempty (QF.obj ≅ ModuleCat.of (End N) (HomToFMod N F X)) := by
      rintro _ rfl ⟨e0⟩
      exact ⟨e0 ≪≫ LinearEquiv.toModuleIso (yonLBalancedTensorEquiv N F hX)⟩
    exact hTrans _ hmodK ⟨eQF⟩
  exact ⟨QF, hQF, hIso, hEq⟩

/-- **Proposition 4.2**: Over any field `k`, for a split finite-dimensional `k`-algebra `Λ`
(`D : SplitData k Λ`), a resolving subcategory `𝒳 ⊆ mod Λ`, and an exact approximation package
`E : ExactApproxData k Λ 𝒳` (without any splitness hypothesis on `End N`, where `N = Λ ⊞ I`),
the bimodules `B_YY := BimodOfFunctor N E.YY` and `B := BimodOfFunctor N E.XX` are biprojective
over `Γ := End N`, the right and left traces of `B_YY` satisfy
`t_r(B_YY) = tr(YY_* | K₀^sp(ℐ(𝒳)))` and `t_l(B_YY) = tr(YY_* | K₀(mod Λ))`, and
`rank K₀(𝒳) - |Λ| = t_l(B_YY) - t_r(B_YY) = t_l(B) - t_r(B)`. -/
theorem prop_kernel_biprojective_and_traces [IsArtinianRing Λᵐᵒᵖ]
    (D : SplitData k Λ) {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳)
    (E : ExactApproxData k Λ 𝒳) (Idata : InAddSplitK0Data E.injCogen) :
    let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
    let N := ΛMod ⊞ E.injCogen
    letI : Module.Finite k (End N) := module_finite_end N
    letI : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
    letI : IsNoetherianRing (End N) := IsNoetherianRing.of_finite k (End N)
    letI : IsNoetherianRing (End N)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
    let B := BimodOfFunctor N E.XX
    let B_YY := BimodOfFunctor N E.YY
    ∃ (_ : Module.Projective (End N) B_YY) (_ : Module.Projective (End N)ᵐᵒᵖ B_YY)
      (_ : Module.Projective (End N) B) (_ : Module.Projective (End N)ᵐᵒᵖ B),
      LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) =
        LinearMap.trace ℤ (Fin Idata.rank → ℤ) (E.YY_injEnd hRes Idata) ∧
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) =
        LinearMap.trace ℤ (Fin D.m → ℤ) (E.YY_modEnd D) ∧
      (Module.finrank ℤ (SubcatExactK0 𝒳) : ℤ) - (D.m : ℤ) =
        LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) -
        LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) ∧
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) -
        LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) =
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B) -
        LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  let I := E.injCogen
  let N := ΛMod ⊞ I
  have : Module.Finite k (End N) := module_finite_end N
  have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  have : IsNoetherianRing (End N) := IsNoetherianRing.of_finite k (End N)
  have : IsNoetherianRing (End N)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  let Ndata : InAddSplitK0Data N := buildInAddSplitK0Data (k := k) N
  let B := BimodOfFunctor N E.XX
  let B_YY := BimodOfFunctor N E.YY
  have hN_in_𝒳 : 𝒳 N := inAdd_N_subset_𝒳 hRes E (inAdd_self N)
  have hYYN_in_I : InAdd I (E.YY.obj N) := by
    rw [← E.isSubcatInjective_eq_inAdd_injCogen hRes]
    exact E.YY_mem_isSubcatInjective_of_mem hRes hN_in_𝒳
  have hYYN_in_N : InAdd N (E.YY.obj N) := inAdd_I_le_inAdd_N I hYYN_in_I
  -- `B_YY` is right projective.
  have hBYY_projR : Module.Projective (End N)ᵐᵒᵖ B_YY := by
    let eR : B_YY ≃ₗ[(End N)ᵐᵒᵖ] YonRMod N (E.YY.obj N) :=
      { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : Module.Projective (End N)ᵐᵒᵖ (YonRMod N (E.YY.obj N)) := yonRMod_projective N hYYN_in_N
    exact Module.Projective.of_equiv eR.symm
  -- `B_YY` is left projective.
  have hBYY_projL : Module.Projective (End N) B_YY := by
    obtain ⟨eL⟩ := homToFMod_YY_leftIso D E hRes N hN_in_𝒳
    let e0 : B_YY ≃ₗ[End N] HomToFMod N E.YY N :=
      { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hProjComp : ∀ j : Fin D.m, Module.Projective (End N)
        (Fin (Module.finrank k (N ⟶ E.YY.obj (simpleRight D j))) → YonLMod N (indecProjRight D j)) :=
      fun j => by
        have : Module.Projective (End N) (YonLMod N (indecProjRight D j)) :=
          yonLMod_projective N (indecProjRight_inAdd_N D I j)
        exact Module.Projective.of_equiv
          (DirectSum.linearEquivFunOnFintype (End N) _ (fun _ => YonLMod N (indecProjRight D j)))
    have : Module.Projective (End N) (∀ j : Fin D.m,
        Fin (Module.finrank k (N ⟶ E.YY.obj (simpleRight D j))) → YonLMod N (indecProjRight D j)) :=
      Module.Projective.of_equiv
        (DirectSum.linearEquivFunOnFintype (End N) (Fin D.m)
          (fun j => Fin (Module.finrank k (N ⟶ E.YY.obj (simpleRight D j))) →
            YonLMod N (indecProjRight D j)))
    exact Module.Projective.of_equiv (e0.trans eL).symm
  -- `B` is biprojective.
  obtain ⟨sN, rN, hsN, hιrN, hsumN, hsrN⟩ := E.alpha_splits_of_mem hRes hN_in_𝒳
  have hXXN_in_N : InAdd N (E.XX.obj N) := by
    let eXXN : E.XX.obj N ≅ N ⊞ E.YY.obj N :=
      { hom := biprod.lift (E.α.app N) rN
        inv := biprod.desc sN (E.ι.app N)
        hom_inv_id := by rw [biprod.lift_desc, add_comm]; exact hsumN
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hsN,
                Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, hsrN,
                Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, E.ι_α N,
                Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hιrN,
                Category.comp_id, biprod.inr_snd] }
    exact (inAdd_closedUnderIso N).of_iso eXXN.symm (inAdd_biprod N (inAdd_self N) hYYN_in_N)
  have hB_projR : Module.Projective (End N)ᵐᵒᵖ B := by
    let eR : B ≃ₗ[(End N)ᵐᵒᵖ] YonRMod N (E.XX.obj N) :=
      { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : Module.Projective (End N)ᵐᵒᵖ (YonRMod N (E.XX.obj N)) := yonRMod_projective N hXXN_in_N
    exact Module.Projective.of_equiv eR.symm
  have hB_leftSplit : ∀ X : RightMod Λ, InAdd N X →
      Nonempty (HomToFMod N E.XX X ≃ₗ[End N] HomToFMod N E.YY X × YonLMod N X) := by
    intro X hX
    let πX : HomToFMod N E.XX X →ₗ[End N] YonLMod N X :=
      { toFun := fun u => ⟨u.val ≫ E.α.app N⟩
        map_add' := fun _ _ => YonLMod.ext (Preadditive.add_comp _ _ _ _ _ _)
        map_smul' := fun a u => YonLMod.ext (by
          change (u.val ≫ E.XX.map a.asHom) ≫ E.α.app N = (u.val ≫ E.α.app N) ≫ a.asHom
          rw [Category.assoc, E.α.naturality a.asHom, Category.assoc]; rfl) }
    have hπX_surj : Function.Surjective πX := fun v =>
      ⟨⟨v.val ≫ sN⟩, YonLMod.ext (by
        change (v.val ≫ sN) ≫ E.α.app N = v.val
        rw [Category.assoc, hsN, Category.comp_id])⟩
    have : Module.Projective (End N) (YonLMod N X) := yonLMod_projective N hX
    obtain ⟨secX, hsecX⟩ := Module.projective_lifting_property πX LinearMap.id hπX_surj
    have hMonoι : Mono (E.ι.app N) := (E.seq_exact N).mono_f
    let ιX : HomToFMod N E.YY X →ₗ[End N] HomToFMod N E.XX X :=
      { toFun := fun u => ⟨u.val ≫ E.ι.app N⟩
        map_add' := fun _ _ => HomToFMod.ext (Preadditive.add_comp _ _ _ _ _ _)
        map_smul' := fun a u => HomToFMod.ext (by
          change (u.val ≫ E.YY.map a.asHom) ≫ E.ι.app N = (u.val ≫ E.ι.app N) ≫ E.XX.map a.asHom
          rw [Category.assoc, E.ι.naturality a.asHom, Category.assoc]) }
    let retX : HomToFMod N E.XX X →ₗ[End N] HomToFMod N E.YY X :=
      { toFun := fun u =>
          ⟨(E.seq_exact N).exact.lift (u.val - (secX (πX u)).val) (by
            rw [Preadditive.sub_comp]
            have h1 : (secX (πX u)).val ≫ E.α.app N = u.val ≫ E.α.app N :=
              congrArg YonLMod.val (LinearMap.congr_fun hsecX (πX u))
            rw [h1, sub_self])⟩
        map_add' := fun u₁ u₂ => by
          apply HomToFMod.ext; apply (cancel_mono (E.ι.app N)).mp
          change (E.seq_exact N).exact.lift ((u₁ + u₂).val - (secX (πX (u₁ + u₂))).val) _ ≫ E.ι.app N =
            ((E.seq_exact N).exact.lift (u₁.val - (secX (πX u₁)).val) _ +
              (E.seq_exact N).exact.lift (u₂.val - (secX (πX u₂)).val) _) ≫ E.ι.app N
          rw [Preadditive.add_comp, (E.seq_exact N).exact.lift_f, (E.seq_exact N).exact.lift_f,
            (E.seq_exact N).exact.lift_f]
          have hsec_add : (secX (πX (u₁ + u₂))).val = (secX (πX u₁)).val + (secX (πX u₂)).val := by
            rw [map_add, map_add]; rfl
          change (u₁.val + u₂.val) - (secX (πX (u₁ + u₂))).val =
            (u₁.val - (secX (πX u₁)).val) + (u₂.val - (secX (πX u₂)).val)
          rw [hsec_add]; abel
        map_smul' := fun a u => by
          apply HomToFMod.ext; apply (cancel_mono (E.ι.app N)).mp
          change (E.seq_exact N).exact.lift ((a • u).val - (secX (πX (a • u))).val) _ ≫ E.ι.app N =
            ((E.seq_exact N).exact.lift (u.val - (secX (πX u)).val) _ ≫ E.YY.map a.asHom) ≫ E.ι.app N
          rw [Category.assoc, E.ι.naturality a.asHom, ← Category.assoc,
            (E.seq_exact N).exact.lift_f, (E.seq_exact N).exact.lift_f]
          have hsec_smul : (secX (πX (a • u))).val = (secX (πX u)).val ≫ E.XX.map a.asHom := by
            rw [map_smul, map_smul]; rfl
          change (u.val ≫ E.XX.map a.asHom) - (secX (πX (a • u))).val =
            (u.val - (secX (πX u)).val) ≫ E.XX.map a.asHom
          rw [hsec_smul, Preadditive.sub_comp] }
    refine ⟨{
      toFun := fun u => (retX u, πX u)
      invFun := fun p => ιX p.1 + secX p.2
      left_inv := fun u => by
        apply HomToFMod.ext
        change (E.seq_exact N).exact.lift (u.val - (secX (πX u)).val) _ ≫ E.ι.app N +
          (secX (πX u)).val = u.val
        rw [(E.seq_exact N).exact.lift_f, sub_add_cancel]
      right_inv := fun ⟨y, v⟩ => by
        refine Prod.ext ?_ ?_
        · apply HomToFMod.ext; apply (cancel_mono (E.ι.app N)).mp
          change (E.seq_exact N).exact.lift ((ιX y + secX v).val - (secX (πX (ιX y + secX v))).val) _ ≫
            E.ι.app N = y.val ≫ E.ι.app N
          rw [(E.seq_exact N).exact.lift_f]
          have hπy : πX (ιX y) = 0 := YonLMod.ext (by
            change (y.val ≫ E.ι.app N) ≫ E.α.app N = 0
            rw [Category.assoc, E.ι_α N, Limits.comp_zero])
          have hπs : πX (secX v) = v := LinearMap.congr_fun hsecX v
          change (y.val ≫ E.ι.app N + (secX v).val) - (secX (πX (ιX y + secX v))).val =
            y.val ≫ E.ι.app N
          rw [map_add, hπy, zero_add, hπs, add_sub_cancel_right]
        · apply YonLMod.ext
          change (y.val ≫ E.ι.app N + (secX v).val) ≫ E.α.app N = v.val
          rw [Preadditive.add_comp, Category.assoc, E.ι_α N, Limits.comp_zero, zero_add]
          exact congrArg YonLMod.val (LinearMap.congr_fun hsecX v)
      map_add' := fun u₁ u₂ => by ext <;> simp [map_add]
      map_smul' := fun a u => by ext <;> simp [map_smul] }⟩
  have hB_projL : Module.Projective (End N) B := by
    obtain ⟨eSplit⟩ := hB_leftSplit N (inAdd_self N)
    let eB : B ≃ₗ[End N] HomToFMod N E.XX N :=
      { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eBYY : B_YY ≃ₗ[End N] HomToFMod N E.YY N :=
      { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : Module.Projective (End N) (HomToFMod N E.YY N) := Module.Projective.of_equiv eBYY
    have : Module.Projective (End N) (YonLMod N N) := yonLMod_projective N (inAdd_self N)
    have : Module.Projective (End N) (HomToFMod N E.YY N × YonLMod N N) := inferInstance
    exact Module.Projective.of_equiv (eB.trans eSplit).symm
  -- Compare `rightTensorEnd B` / `leftTensorEnd B` with `B_YY` + `id`.
  have hRight_B_eq : rightTensorEnd k (End N) B = rightTensorEnd k (End N) B_YY + LinearMap.id := by
    suffices hAdd : (rightTensorEnd k (End N) B).toAddMonoidHom =
        (rightTensorEnd k (End N) B_YY + LinearMap.id).toAddMonoidHom by
      apply LinearMap.ext; intro x; exact DFunLike.congr_fun hAdd x
    apply PropSplitK0.hom_ext; intro P hP
    obtain ⟨X, hX, ⟨eXP⟩⟩ := yonRFunctor_essSurj_isRightProj (k := k) N P hP
    have hP_eq : PropSplitK0.of P hP =
        PropSplitK0.of ((yonRFunctor k N).obj X) (yonRFunctor_isRightProj (k := k) N hX) :=
      PropSplitK0.of_congr hP (yonRFunctor_isRightProj (k := k) N hX) eXP.symm
    change rightTensorEnd k (End N) B (PropSplitK0.of P hP) =
      rightTensorEnd k (End N) B_YY (PropSplitK0.of P hP) + PropSplitK0.of P hP
    rw [hP_eq]
    obtain ⟨PB, hPB, ⟨iB⟩, hEqB⟩ := rightTensorEnd_bimodOfFunctor_yonR (k := k) N E.XX hX
    obtain ⟨PYY, hPYY, ⟨iYY⟩, hEqYY⟩ := rightTensorEnd_bimodOfFunctor_yonR (k := k) N E.YY hX
    rw [hEqB, hEqYY]
    have hX_in_𝒳 : 𝒳 X := inAdd_N_subset_𝒳 hRes E hX
    obtain ⟨sX, rX, hsX, hιrX, hsumX, hsrX⟩ := E.alpha_splits_of_mem hRes hX_in_𝒳
    let eXX : E.XX.obj X ≅ X ⊞ E.YY.obj X :=
      { hom := biprod.lift (E.α.app X) rX
        inv := biprod.desc sX (E.ι.app X)
        hom_inv_id := by rw [biprod.lift_desc, add_comm]; exact hsumX
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hsX, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, hsrX, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, E.ι_α X, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hιrX, Category.comp_id, biprod.inr_snd] }
    have hYonR_add : (yonRFunctor k N).Additive :=
      { map_add := fun {A B f g} => by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
          exact YonRMod.ext (Preadditive.comp_add _ _ _ _ _ _) }
    have hYYX_in_N : InAdd N (E.YY.obj X) :=
      inAdd_I_le_inAdd_N I ((E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
        E.YY_mem_isSubcatInjective_of_mem hRes hX_in_𝒳)
    have hXX_in_N : InAdd N (E.XX.obj X) :=
      (inAdd_closedUnderIso N).of_iso eXX.symm (inAdd_biprod N hX hYYX_in_N)
    have hBipProj : isRightProj (End N) ((yonRFunctor k N).obj X ⊞ (yonRFunctor k N).obj (E.YY.obj X)) :=
      have : Projective ((yonRFunctor k N).obj X) := yonRFunctor_isRightProj (k := k) N hX
      have : Projective ((yonRFunctor k N).obj (E.YY.obj X)) := yonRFunctor_isRightProj (k := k) N hYYX_in_N
      inferInstanceAs (Projective _)
    rw [PropSplitK0.of_congr hPB (yonRFunctor_isRightProj (k := k) N hXX_in_N) iB,
      PropSplitK0.of_congr hPYY (yonRFunctor_isRightProj (k := k) N hYYX_in_N) iYY,
      PropSplitK0.of_congr (yonRFunctor_isRightProj (k := k) N hXX_in_N) hBipProj
        ((yonRFunctor k N).mapIso eXX ≪≫ additiveMapBiprodIso (yonRFunctor k N) X (E.YY.obj X)),
      PropSplitK0.of_biprod (yonRFunctor_isRightProj (k := k) N hX)
        (yonRFunctor_isRightProj (k := k) N hYYX_in_N) hBipProj,
      add_comm]
  have hLeft_B_eq : leftTensorEnd k (End N) B = leftTensorEnd k (End N) B_YY + LinearMap.id := by
    suffices hAdd : (leftTensorEnd k (End N) B).toAddMonoidHom =
        (leftTensorEnd k (End N) B_YY + LinearMap.id).toAddMonoidHom by
      apply LinearMap.ext; intro x; exact DFunLike.congr_fun hAdd x
    apply PropSplitK0.hom_ext; intro Q hQ
    obtain ⟨X, hX, ⟨eXQ⟩⟩ := yonLFunctor_essSurj_isLeftProj (k := k) N Q hQ
    have hQ_eq : PropSplitK0.of Q hQ =
        PropSplitK0.of ((yonLFunctor k N).obj (Opposite.op X)) (yonLFunctor_isLeftProj (k := k) N hX) :=
      PropSplitK0.of_congr hQ (yonLFunctor_isLeftProj (k := k) N hX) eXQ.symm
    change leftTensorEnd k (End N) B (PropSplitK0.of Q hQ) =
      leftTensorEnd k (End N) B_YY (PropSplitK0.of Q hQ) + PropSplitK0.of Q hQ
    rw [hQ_eq]
    obtain ⟨BQ, hBQ, ⟨iB⟩, hEqB⟩ := leftTensorEnd_bimodOfFunctor_yonL (k := k) N E.XX hX
    obtain ⟨BYYQ, hBYYQ, ⟨iYY⟩, hEqYY⟩ := leftTensorEnd_bimodOfFunctor_yonL (k := k) N E.YY hX
    rw [hEqB, hEqYY]
    obtain ⟨eSplit⟩ := hB_leftSplit X hX
    have : Projective BYYQ := hBYYQ
    have : Projective ((yonLFunctor k N).obj (Opposite.op X)) := yonLFunctor_isLeftProj (k := k) N hX
    have hBipProj : isLeftProj (End N) (BYYQ ⊞ (yonLFunctor k N).obj (Opposite.op X)) :=
      inferInstanceAs (Projective _)
    let Q_X : LeftMod (End N) := (yonLFunctor k N).obj (Opposite.op X)
    let eProd : (BYYQ ⊞ Q_X).obj ≅ ModuleCat.of (End N) (BYYQ.obj × Q_X.obj) :=
      LinearEquiv.toModuleIso (fgBiprodProdEquiv BYYQ Q_X)
    let eMid : ModuleCat.of (End N) (HomToFMod N E.YY X × YonLMod N X) ≅
        ModuleCat.of (End N) (BYYQ.obj × Q_X.obj) :=
      LinearEquiv.toModuleIso (LinearEquiv.prodCongr
        (LinearEquiv.ofBijective iYY.inv.hom
          ⟨fun a b h => by
            have := congrArg iYY.hom.hom h
            have ha := congrArg (fun u : ModuleCat.of (End N) (HomToFMod N E.YY X) ⟶ _ => u.hom a)
              iYY.inv_hom_id
            have hb := congrArg (fun u : ModuleCat.of (End N) (HomToFMod N E.YY X) ⟶ _ => u.hom b)
              iYY.inv_hom_id
            exact ha.symm.trans (this.trans hb),
           fun y => ⟨iYY.hom.hom y, congrArg (fun u : BYYQ.obj ⟶ _ => u.hom y) iYY.hom_inv_id⟩⟩)
        (LinearEquiv.refl (End N) (YonLMod N X)))
    let eFinal : BQ ≅ BYYQ ⊞ (yonLFunctor k N).obj (Opposite.op X) :=
      fgIsoMk (iB ≪≫ LinearEquiv.toModuleIso eSplit ≪≫ eMid ≪≫ eProd.symm)
    rw [PropSplitK0.of_congr hBQ hBipProj eFinal,
      PropSplitK0.of_biprod hBYYQ (yonLFunctor_isLeftProj (k := k) N hX) hBipProj]
  -- Compute `tr_r(B_YY) = tr(YY_* | K₀^sp(ℐ(𝒳)))`.
  let eCoordR : PropSplitK0 (isRightProj (End N)) ≃ₗ[ℤ] (Fin Ndata.rank → ℤ) :=
    ((yonRK0Equiv k N).symm.trans Ndata.equiv).toIntLinearEquiv
  have hTraceR : LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) =
      LinearMap.trace ℤ (Fin Idata.rank → ℤ) (E.YY_injEnd hRes Idata) := by
    let fR : (Fin Ndata.rank → ℤ) →ₗ[ℤ] (Fin Ndata.rank → ℤ) :=
      eCoordR.conj (rightTensorEnd k (End N) B_YY)
    have hconj : LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) =
        LinearMap.trace ℤ (Fin Ndata.rank → ℤ) fR := (LinearMap.trace_conj' _ eCoordR).symm
    rw [hconj, trace_fin_pi_eq_sum fR, trace_fin_pi_eq_sum (E.YY_injEnd hRes Idata)]
    have hfR_single : ∀ a : Fin Ndata.rank,
        fR (Pi.single a 1) = Ndata.equiv (PropSplitK0.of (E.YY.obj (Ndata.rep a))
          (inAdd_I_le_inAdd_N I ((E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
            E.YY_mem_isSubcatInjective_of_mem hRes (inAdd_N_subset_𝒳 hRes E (Ndata.rep_mem a))))) := by
      intro a
      let X := Ndata.rep a
      have hX := Ndata.rep_mem a
      have hX_in_𝒳 : 𝒳 X := inAdd_N_subset_𝒳 hRes E hX
      have hYYX_in_N : InAdd N (E.YY.obj X) :=
        inAdd_I_le_inAdd_N I ((E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
          E.YY_mem_isSubcatInjective_of_mem hRes hX_in_𝒳)
      change Ndata.equiv ((yonRK0Equiv k N).symm (rightTensorEnd k (End N) B_YY
        (yonRK0Equiv k N (Ndata.equiv.symm (Pi.single a 1))))) = _
      rw [Ndata.equiv_symm_single a, yonRK0Equiv_of N hX]
      obtain ⟨PYY, hPYY, ⟨iYY⟩, hEqYY⟩ := rightTensorEnd_bimodOfFunctor_yonR (k := k) N E.YY hX
      rw [hEqYY, PropSplitK0.of_congr hPYY (yonRFunctor_isRightProj (k := k) N hYYX_in_N) iYY,
        ← yonRK0Equiv_of N hYYX_in_N, AddEquiv.symm_apply_apply]
    have hEmbExists : ∀ b : Fin Idata.rank, ∃ a : Fin Ndata.rank,
        Nonempty (Idata.rep b ≅ Ndata.rep a) := fun b =>
      Ndata.exists_rep (Idata.rep b) (inAdd_I_le_inAdd_N I (Idata.rep_mem b)) (Idata.rep_ind b)
    choose emb hemb using hEmbExists
    have hemb_inj : Function.Injective emb := by
      intro b₁ b₂ hEq; by_contra hne
      obtain ⟨e₁⟩ := hemb b₁; obtain ⟨e₂⟩ := hemb b₂
      exact (Idata.rep_not_iso hne).false (e₁ ≪≫ eqToIso (congrArg Ndata.rep hEq) ≪≫ e₂.symm)
    have hCoordMatch : ∀ (M : RightMod Λ) (hM : InAdd I M),
        (∀ a : Fin Ndata.rank, (∀ b, emb b ≠ a) →
          Ndata.equiv (PropSplitK0.of M (inAdd_I_le_inAdd_N I hM)) a = 0) ∧
        (∀ b : Fin Idata.rank,
          Ndata.equiv (PropSplitK0.of M (inAdd_I_le_inAdd_N I hM)) (emb b) =
          Idata.equiv (PropSplitK0.of M hM) b) := by
      intro M hM
      obtain ⟨n, F, hF_ind, ⟨eM⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct M
      have hF_rep : ∀ c : Fin n, ∃ b : Fin Idata.rank, Nonempty (F c ≅ Idata.rep b) := fun c => by
        have hRet : Retract (F c) M :=
          { i := biproduct.ι F c ≫ eM.inv, r := eM.hom ≫ biproduct.π F c,
            retract := by rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self] }
        exact Idata.exists_rep (F c) (inAdd_retract I hRet hM)
          ((isIndecomposable_iff_indecomposable _).mpr ((FGModuleCat.indecomposable_obj_iff _).mp (hF_ind c)))
      choose L hL using hF_rep
      have hIsoI : Nonempty (M ≅ ⨁ fun c => Idata.rep (L c)) :=
        ⟨eM ≪≫ biproduct.mapIso fun c => Classical.choice (hL c)⟩
      have hIsoN : Nonempty (M ≅ ⨁ fun c => Ndata.rep (emb (L c))) :=
        ⟨Classical.choice hIsoI ≪≫ biproduct.mapIso fun c => Classical.choice (hemb (L c))⟩
      constructor
      · intro a ha
        rw [Ndata.equiv_of_biproduct (fun c => emb (L c)) M (inAdd_I_le_inAdd_N I hM) hIsoN a]
        have hempty : Finset.univ.filter (fun c : Fin n => emb (L c) = a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun c _ => ha (L c)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
      · intro b
        rw [Ndata.equiv_of_biproduct (fun c => emb (L c)) M (inAdd_I_le_inAdd_N I hM) hIsoN (emb b),
          Idata.equiv_of_biproduct L M hM hIsoI b]
        congr 1; apply congrArg Finset.card
        exact Finset.filter_congr fun c _ => hemb_inj.eq_iff
    have hSumEq : ∑ a : Fin Ndata.rank, fR (Pi.single a 1) a =
        ∑ b : Fin Idata.rank, fR (Pi.single (emb b) 1) (emb b) := by
      rw [← Finset.sum_image (f := fun a => fR (Pi.single a 1) a) (g := emb)
        (fun x _ y _ h => hemb_inj h)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha_not
      rw [hfR_single a]
      have hYY_in_I : InAdd I (E.YY.obj (Ndata.rep a)) :=
        (E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
          E.YY_mem_isSubcatInjective_of_mem hRes (inAdd_N_subset_𝒳 hRes E (Ndata.rep_mem a))
      exact (hCoordMatch (E.YY.obj (Ndata.rep a)) hYY_in_I).1 a fun b hba =>
        ha_not (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hba⟩)
    rw [hSumEq]
    apply Finset.sum_congr rfl; intro b _
    rw [hfR_single (emb b)]
    have hYY_emb_I : InAdd I (E.YY.obj (Ndata.rep (emb b))) :=
      (E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
        E.YY_mem_isSubcatInjective_of_mem hRes (inAdd_N_subset_𝒳 hRes E (Ndata.rep_mem (emb b)))
    rw [(hCoordMatch (E.YY.obj (Ndata.rep (emb b))) hYY_emb_I).2 b]
    obtain ⟨eb⟩ := hemb b
    have hYY_rep_I : InAdd I (E.YY.obj (Idata.rep b)) :=
      (E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
        E.YY_mem_isSubcatInjective_of_mem hRes (inAdd_N_subset_𝒳 hRes E (inAdd_I_le_inAdd_N I (Idata.rep_mem b)))
    rw [PropSplitK0.of_congr hYY_emb_I hYY_rep_I (E.YY.mapIso eb.symm)]
    dsimp only [ExactApproxData.YY_injEnd]
    change Idata.equiv (PropSplitK0.of (E.YY.obj (Idata.rep b)) hYY_rep_I) b =
      Idata.equiv (propSplitK0Cast (E.isSubcatInjective_eq_inAdd_injCogen hRes)
        (E.YY_injSplitK0 hRes ((propSplitK0Cast (E.isSubcatInjective_eq_inAdd_injCogen hRes)).symm
          (Idata.equiv.symm (Pi.single b 1))))) b
    rw [Idata.equiv_symm_single b]
    have hCast : ∀ {P Q : ObjectProperty (RightMod Λ)} (h : P = Q) (X : RightMod Λ) (hX : Q X),
        (propSplitK0Cast h).symm (PropSplitK0.of X hX) = PropSplitK0.of X (h.symm ▸ hX) := by
      rintro P _ rfl X hX; rfl
    have hCastFwd : ∀ {P Q : ObjectProperty (RightMod Λ)} (h : P = Q) (X : RightMod Λ) (hX : P X),
        propSplitK0Cast h (PropSplitK0.of X hX) = PropSplitK0.of X (h ▸ hX) := by
      rintro P _ rfl X hX; rfl
    rw [hCast, E.YY_injSplitK0_of hRes, hCastFwd]
  -- Compute `tr_l(B_YY) = tr(YY_* | K₀(mod Λ))`.
  let eCoordL : PropSplitK0 (isLeftProj (End N)) ≃ₗ[ℤ] (Fin Ndata.rank → ℤ) :=
    ((yonLK0Equiv k N).symm.trans Ndata.equiv).toIntLinearEquiv
  have hTraceL : LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) =
      LinearMap.trace ℤ (Fin D.m → ℤ) (E.YY_modEnd D) := by
    let fL : (Fin Ndata.rank → ℤ) →ₗ[ℤ] (Fin Ndata.rank → ℤ) :=
      eCoordL.conj (leftTensorEnd k (End N) B_YY)
    have hconj : LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) =
        LinearMap.trace ℤ (Fin Ndata.rank → ℤ) fL := (LinearMap.trace_conj' _ eCoordL).symm
    rw [hconj, trace_fin_pi_eq_sum fL, trace_fin_pi_eq_sum (E.YY_modEnd D)]
    have hProjInd : ∀ j : Fin D.m, Statement.IsIndecomposable (indecProjRight D j) := by
      intro j
      have hZeroOfHomZero : ∀ (A : RightMod Λ),
          (∀ i : Fin D.m, Module.finrank k (A ⟶ simpleRight D i) = 0) → IsZero A := by
        intro A hA; by_contra hnz
        have hNontriv : Nontrivial A.obj := by
          by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
          exact hnz ((Limits.IsZero.iff_id_eq_zero A).mpr (by
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim x 0))
        have hneProp : ({ M : Submodule Λᵐᵒᵖ A.obj | M ≠ ⊤ }).Nonempty := ⟨⊥, bot_ne_top⟩
        obtain ⟨M, hMne, hMmax⟩ := WellFounded.has_min
          (wellFounded_gt (α := Submodule Λᵐᵒᵖ A.obj)) _ hneProp
        have : IsSimpleModule Λᵐᵒᵖ (A.obj ⧸ M) := by
          have : Nontrivial (Submodule Λᵐᵒᵖ (A.obj ⧸ M)) :=
            ⟨⟨⊥, ⊤, fun h => hMne <| Submodule.eq_top_iff'.mpr fun x => by
              have hx : M.mkQ x ∈ (⊥ : Submodule Λᵐᵒᵖ (A.obj ⧸ M)) := by rw [h]; trivial
              exact (Submodule.Quotient.mk_eq_zero M).mp ((Submodule.mem_bot Λᵐᵒᵖ).mp hx)⟩⟩
          have : IsSimpleOrder (Submodule Λᵐᵒᵖ (A.obj ⧸ M)) :=
            ⟨fun K => by
              by_cases hK : K = ⊥
              · exact Or.inl hK
              · right
                let L : Submodule Λᵐᵒᵖ A.obj := K.comap M.mkQ
                have hML : M < L := lt_of_le_of_ne (fun x hx => by
                  change M.mkQ x ∈ K
                  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hx]
                  exact K.zero_mem) (fun hEq => hK <| (Submodule.eq_bot_iff K).mpr fun y hy => by
                    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M y
                    exact (Submodule.Quotient.mk_eq_zero M).mpr (hEq ▸ hy))
                have hLtop : L = ⊤ := by_contra fun hL => hMmax L hL hML
                exact Submodule.eq_top_iff'.mpr fun y => by
                  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M y
                  have : x ∈ L := by rw [hLtop]; trivial
                  exact this⟩
          exact ⟨⟩
        obtain ⟨i, ⟨eS⟩⟩ := exists_iso_splitSimpleRight D (A.obj ⧸ M)
        let φ : A ⟶ simpleRight D i := FGModuleCat.ofHom (eS.toLinearMap.comp M.mkQ)
        have hφ_ne : φ ≠ 0 := by
          intro h0
          have : Nontrivial (simpleRight D i).obj := IsSimpleModule.nontrivial Λᵐᵒᵖ _
          obtain ⟨y, hy⟩ := exists_ne (0 : (simpleRight D i).obj)
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective M (eS.symm y)
          have h1 : φ.hom.hom x = y := by change eS (M.mkQ x) = y; rw [hx, eS.apply_symm_apply]
          exact hy (h1.symm.trans (congrArg (fun f : A ⟶ simpleRight D i => f.hom.hom x) h0))
        have : Subsingleton (A ⟶ simpleRight D i) := (Module.finrank_zero_iff (R := k)).mp (hA i)
        exact hφ_ne (Subsingleton.elim φ 0)
      have hPi_sum : ∑ i : Fin D.m, Module.finrank k (indecProjRight D j ⟶ simpleRight D i) = 1 := by
        rw [Finset.sum_eq_single j]
        · rw [finrank_hom_indecProjRight_simpleRight]; simp
        · intro i _ hij; rw [finrank_hom_indecProjRight_simpleRight]; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      constructor
      · intro h0
        have h0' : ∀ i, Module.finrank k (indecProjRight D j ⟶ simpleRight D i) = 0 := fun i => by
          have : Subsingleton (indecProjRight D j ⟶ simpleRight D i) := ⟨fun f g => h0.eq_of_src f g⟩
          exact Module.finrank_zero_of_subsingleton
        simp [h0'] at hPi_sum
      · intro A B ⟨e⟩
        have hAdd : ∑ i : Fin D.m, Module.finrank k (indecProjRight D j ⟶ simpleRight D i) =
            (∑ i : Fin D.m, Module.finrank k (A ⟶ simpleRight D i)) +
            (∑ i : Fin D.m, Module.finrank k (B ⟶ simpleRight D i)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          let eHom : (indecProjRight D j ⟶ simpleRight D i) ≃ₗ[k]
              (A ⟶ simpleRight D i) × (B ⟶ simpleRight D i) :=
            { toFun := fun f => (biprod.inl ≫ e.inv ≫ f, biprod.inr ≫ e.inv ≫ f)
              invFun := fun p => e.hom ≫ biprod.desc p.1 p.2
              left_inv := fun f => by rw [← Iso.eq_inv_comp]; apply biprod.hom_ext' <;> simp
              right_inv := fun ⟨f₁, f₂⟩ => by ext <;> simp [Iso.inv_hom_id_assoc]
              map_add' := fun _ _ => by ext <;> simp [Preadditive.comp_add]
              map_smul' := fun _ _ => by ext <;> simp [Linear.comp_smul] }
          rw [eHom.finrank_eq, Module.finrank_prod]
        rw [hPi_sum] at hAdd
        have hOr : (∑ i : Fin D.m, Module.finrank k (A ⟶ simpleRight D i)) = 0 ∨
            (∑ i : Fin D.m, Module.finrank k (B ⟶ simpleRight D i)) = 0 := by omega
        rcases hOr with hA | hB
        · left; exact hZeroOfHomZero A fun i => (Finset.sum_eq_zero_iff.mp hA) i (Finset.mem_univ i)
        · right; exact hZeroOfHomZero B fun i => (Finset.sum_eq_zero_iff.mp hB) i (Finset.mem_univ i)
    have hEmbP : ∀ j : Fin D.m, ∃ a : Fin Ndata.rank,
        Nonempty (indecProjRight D j ≅ Ndata.rep a) := fun j =>
      Ndata.exists_rep (indecProjRight D j) (indecProjRight_inAdd_N D I j) (hProjInd j)
    choose embP hembP using hEmbP
    have hembP_inj : Function.Injective embP := by
      intro j₁ j₂ hEq; by_contra hne
      obtain ⟨e₁⟩ := hembP j₁; obtain ⟨e₂⟩ := hembP j₂
      let eIso : indecProjRight D j₁ ≅ indecProjRight D j₂ :=
        e₁ ≪≫ eqToIso (congrArg Ndata.rep hEq) ≪≫ e₂.symm
      let eHom : (indecProjRight D j₁ ⟶ simpleRight D j₁) ≃ₗ[k]
          (indecProjRight D j₂ ⟶ simpleRight D j₁) :=
        { toFun := fun f => eIso.inv ≫ f, invFun := fun g => eIso.hom ≫ g,
          left_inv := fun _ => by simp, right_inv := fun _ => by simp,
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _,
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
      have hfin := eHom.finrank_eq
      rw [finrank_hom_indecProjRight_simpleRight, finrank_hom_indecProjRight_simpleRight] at hfin
      simp [hne] at hfin
    have hfL_single : ∀ a : Fin Ndata.rank,
        fL (Pi.single a 1) = ∑ j : Fin D.m,
          (Module.finrank k (Ndata.rep a ⟶ E.YY.obj (simpleRight D j)) : ℤ) •
            Pi.single (embP j) 1 := by
      intro a
      let X := Ndata.rep a
      have hX := Ndata.rep_mem a
      have hX_in_𝒳 : 𝒳 X := inAdd_N_subset_𝒳 hRes E hX
      change Ndata.equiv ((yonLK0Equiv k N).symm (leftTensorEnd k (End N) B_YY
        (yonLK0Equiv k N (Ndata.equiv.symm (Pi.single a 1))))) = _
      rw [Ndata.equiv_symm_single a, yonLK0Equiv_of N hX]
      obtain ⟨BYYQ, hBYYQ, ⟨iYY⟩, hEqYY⟩ := leftTensorEnd_bimodOfFunctor_yonL (k := k) N E.YY hX
      rw [hEqYY]
      obtain ⟨eLeft⟩ := homToFMod_YY_leftIso D E hRes N hX_in_𝒳
      let d (j : Fin D.m) := Module.finrank k (X ⟶ E.YY.obj (simpleRight D j))
      let Dtot := ∑ j : Fin D.m, d j
      let eSig : Fin Dtot ≃ Σ j : Fin D.m, Fin (d j) :=
        (Fintype.equivFinOfCardEq (Fintype.card_sigma (α := fun j => Fin (d j)) |>.trans
          (by simp [Dtot]))).symm
      let L : Fin Dtot → Fin Ndata.rank := fun c => embP (eSig c).1
      let M_nested : RightMod Λ :=
        ⨁ fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j
      let eNested : (∀ j : Fin D.m, Fin (d j) → YonLMod N (indecProjRight D j)) ≃ₗ[End N]
          YonLMod N M_nested :=
        { toFun := fun v =>
            ⟨biproduct.desc (f := fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j)
              fun j => biproduct.desc (f := fun _ : Fin (d j) => indecProjRight D j)
                fun t => (v j t).val⟩
          invFun := fun u j t =>
            ⟨biproduct.ι (fun _ : Fin (d j) => indecProjRight D j) t ≫
              biproduct.ι (fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j) j ≫ u.val⟩
          left_inv := fun v => by
            funext j t; apply YonLMod.ext; dsimp only []
            rw [biproduct.ι_desc, biproduct.ι_desc]
          right_inv := fun u => by
            apply YonLMod.ext; apply biproduct.hom_ext'; intro j
            rw [biproduct.ι_desc]; apply biproduct.hom_ext'; intro t; rw [biproduct.ι_desc]
          map_add' := fun v₁ v₂ => by
            apply YonLMod.ext; apply biproduct.hom_ext'; intro j
            change biproduct.ι _ j ≫ biproduct.desc (fun j => biproduct.desc fun t => (v₁ j t).val + (v₂ j t).val) =
              biproduct.ι _ j ≫ ((biproduct.desc fun j => biproduct.desc fun t => (v₁ j t).val) +
                (biproduct.desc fun j => biproduct.desc fun t => (v₂ j t).val))
            rw [biproduct.ι_desc, Preadditive.comp_add, biproduct.ι_desc, biproduct.ι_desc]
            apply biproduct.hom_ext'; intro t
            rw [biproduct.ι_desc, Preadditive.comp_add, biproduct.ι_desc, biproduct.ι_desc]
          map_smul' := fun a v => by
            apply YonLMod.ext; apply biproduct.hom_ext'; intro j
            change biproduct.ι _ j ≫ biproduct.desc (fun j => biproduct.desc fun t => (v j t).val ≫ a.asHom) =
              biproduct.ι _ j ≫ ((biproduct.desc fun j => biproduct.desc fun t => (v j t).val) ≫ a.asHom)
            rw [biproduct.ι_desc, ← Category.assoc, biproduct.ι_desc]
            apply biproduct.hom_ext'; intro t
            rw [biproduct.ι_desc, ← Category.assoc, biproduct.ι_desc] }
      let Msum : RightMod Λ := ⨁ fun c : Fin Dtot => Ndata.rep (L c)
      let eNestedIso : M_nested ≅ Msum :=
        { hom := biproduct.desc (f := fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j)
            fun j => biproduct.desc (f := fun _ : Fin (d j) => indecProjRight D j) fun t =>
            (Classical.choice (hembP j)).hom ≫
            eqToHom (congrArg (fun p : Σ j, Fin (d j) => Ndata.rep (embP p.1))
              (eSig.apply_symm_apply ⟨j, t⟩)).symm ≫
            biproduct.ι (fun c : Fin Dtot => Ndata.rep (L c)) (eSig.symm ⟨j, t⟩)
          inv := biproduct.desc fun c =>
            (Classical.choice (hembP (eSig c).1)).inv ≫
            biproduct.ι (fun _ : Fin (d (eSig c).1) => indecProjRight D (eSig c).1) (eSig c).2 ≫
            biproduct.ι (fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j) (eSig c).1
          hom_inv_id := by
            apply biproduct.hom_ext'; intro j
            rw [biproduct.ι_desc_assoc, Category.comp_id]
            apply biproduct.hom_ext'; intro t
            rw [biproduct.ι_desc_assoc]
            have hstep : ∀ (p : Σ j, Fin (d j)) (c : Fin Dtot) (hc : eSig c = p),
                (Classical.choice (hembP p.1)).hom ≫
                eqToHom (congrArg (fun q : Σ j, Fin (d j) => Ndata.rep (embP q.1)) hc).symm ≫
                (biproduct.ι (fun c : Fin Dtot => Ndata.rep (L c)) c ≫
                  biproduct.desc fun c' =>
                    (Classical.choice (hembP (eSig c').1)).inv ≫
                    biproduct.ι (fun _ : Fin (d (eSig c').1) => indecProjRight D (eSig c').1) (eSig c').2 ≫
                    biproduct.ι (fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j) (eSig c').1) =
                biproduct.ι (fun _ : Fin (d p.1) => indecProjRight D p.1) p.2 ≫
                biproduct.ι (fun j : Fin D.m => ⨁ fun _ : Fin (d j) => indecProjRight D j) p.1 := by
              intro p c hc; rw [biproduct.ι_desc]; cases hc; simp
            simpa [Category.assoc] using hstep ⟨j, t⟩ (eSig.symm ⟨j, t⟩) (eSig.apply_symm_apply ⟨j, t⟩)
          inv_hom_id := by
            apply biproduct.hom_ext'; intro c
            rw [biproduct.ι_desc_assoc, Category.comp_id]
            simp only [Category.assoc, biproduct.ι_desc, Iso.inv_hom_id_assoc]
            have hsc : eSig.symm (eSig c) = c := eSig.symm_apply_apply c
            have hEq : ∀ (c₁ c₂ : Fin Dtot) (h : c₁ = c₂),
                eqToHom (congrArg (fun x : Fin Dtot => Ndata.rep (L x)) h.symm) ≫
                  biproduct.ι (fun c : Fin Dtot => Ndata.rep (L c)) c₁ =
                biproduct.ι (fun c : Fin Dtot => Ndata.rep (L c)) c₂ := by
              rintro c₁ _ rfl; simp
            exact hEq (eSig.symm ⟨(eSig c).1, (eSig c).2⟩) c hsc }
      have hMsum_in_N : InAdd N Msum := by
        rw [inAdd_iff_additiveClosure]
        exact (TauCeti.additiveClosure N).prop_of_isLimit (biproduct.isLimit _)
          (fun ⟨c⟩ => (inAdd_iff_additiveClosure N _).mp (Ndata.rep_mem (L c)))
      let eBYYQ_Msum : BYYQ ≅ (yonLFunctor k N).obj (Opposite.op Msum) :=
        fgIsoMk (iYY ≪≫ LinearEquiv.toModuleIso (eLeft.trans eNested)) ≪≫
          (yonLFunctor k N).mapIso eNestedIso.symm.op
      rw [PropSplitK0.of_congr hBYYQ (yonLFunctor_isLeftProj (k := k) N hMsum_in_N) eBYYQ_Msum,
        ← yonLK0Equiv_of N hMsum_in_N, AddEquiv.symm_apply_apply]
      funext a'
      rw [Ndata.equiv_of_biproduct L Msum hMsum_in_N ⟨Iso.refl Msum⟩ a', Finset.sum_apply]
      by_cases hex : ∃ j : Fin D.m, embP j = a'
      · obtain ⟨j₀, rfl⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          congr 1
          have hcard : (Finset.univ.filter (fun c : Fin Dtot => embP (eSig c).1 = embP j₀)).card = d j₀ := by
            let embT : Fin (d j₀) ↪ Fin Dtot :=
              ⟨fun t => eSig.symm ⟨j₀, t⟩, fun t₁ t₂ h => by
                have h' := congrArg eSig h
                rw [eSig.apply_symm_apply, eSig.apply_symm_apply] at h'
                exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
            have h1 : Finset.univ.filter (fun c : Fin Dtot => embP (eSig c).1 = embP j₀) =
                Finset.univ.map embT := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro h
                have hj : (eSig c).1 = j₀ := hembP_inj h
                refine ⟨hj ▸ (eSig c).2, ?_⟩
                apply eSig.injective
                change eSig (eSig.symm ⟨j₀, hj ▸ (eSig c).2⟩) = eSig c
                rw [eSig.apply_symm_apply]
                exact Sigma.ext hj.symm (by cases hj; rfl)
              · rintro ⟨t, rfl⟩
                change embP (eSig (eSig.symm ⟨j₀, t⟩)).1 = embP j₀
                rw [eSig.apply_symm_apply]
            rw [h1, Finset.card_map, Finset.card_fin]
          exact hcard
        · intro j _ hne
          rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hne (hembP_inj h).symm), smul_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · push Not at hex
        have hempty : Finset.univ.filter (fun c : Fin Dtot => embP (eSig c).1 = a') = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun c _ => hex (eSig c).1
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        symm
        exact Finset.sum_eq_zero fun j _ => by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm (hex j)), smul_zero]
    have hSumEq : ∑ a : Fin Ndata.rank, fL (Pi.single a 1) a =
        ∑ j : Fin D.m, fL (Pi.single (embP j) 1) (embP j) := by
      rw [← Finset.sum_image (f := fun a => fL (Pi.single a 1) a) (g := embP)
        (fun x _ y _ h => hembP_inj h)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha_not
      rw [hfL_single a, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by
        have hne : a ≠ embP j := fun h => ha_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
        rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
    rw [hSumEq]
    apply Finset.sum_congr rfl; intro j _
    rw [hfL_single (embP j), Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      obtain ⟨ej⟩ := hembP j
      let eHom : (Ndata.rep (embP j) ⟶ E.YY.obj (simpleRight D j)) ≃ₗ[k]
          (indecProjRight D j ⟶ E.YY.obj (simpleRight D j)) :=
        { toFun := fun f => ej.hom ≫ f, invFun := fun g => ej.inv ≫ g,
          left_inv := fun _ => by simp, right_inv := fun _ => by simp,
          map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _,
          map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
      rw [eHom.finrank_eq]
      change (Module.finrank k (indecProjRight D j ⟶ E.YY.obj (simpleRight D j)) : ℤ) =
        modK0Equiv D (E.YY_modK0 ((modK0Equiv D).symm (Pi.single j 1))) j
      rw [modK0Equiv_symm_single D j, E.YY_modK0_of, modK0Equiv_of D]
    · intro j' _ hne
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hne (hembP_inj h).symm), smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨_, hRankDiff⟩ := E.exactK0_free_and_rank_formula hRes D Idata
  have : Module.Finite ℤ (PropSplitK0 (isLeftProj (End N))) :=
    Module.Finite.equiv eCoordL.symm
  have : Module.Free ℤ (PropSplitK0 (isLeftProj (End N))) :=
    Module.Free.of_equiv eCoordL.symm
  have : Module.Finite ℤ (PropSplitK0 (isRightProj (End N))) :=
    Module.Finite.equiv eCoordR.symm
  have : Module.Free ℤ (PropSplitK0 (isRightProj (End N))) :=
    Module.Free.of_equiv eCoordR.symm
  have hL_shift : LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B) =
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) +
        (Ndata.rank : ℤ) := by
    rw [hLeft_B_eq, map_add, LinearMap.trace_id]
    have hfin : Module.finrank ℤ (PropSplitK0 (isLeftProj (End N))) = Ndata.rank := by
      rw [eCoordL.finrank_eq, Module.finrank_fin_fun]
    rw [hfin]
  have hR_shift : LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B) =
      LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) +
        (Ndata.rank : ℤ) := by
    rw [hRight_B_eq, map_add, LinearMap.trace_id]
    have hfin : Module.finrank ℤ (PropSplitK0 (isRightProj (End N))) = Ndata.rank := by
      rw [eCoordR.finrank_eq, Module.finrank_fin_fun]
    rw [hfin]
  have hDiff1 : (Module.finrank ℤ (SubcatExactK0 𝒳) : ℤ) - (D.m : ℤ) =
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) -
      LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) := by
    rw [hTraceL, hTraceR]; exact hRankDiff
  have hDiff2 : LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B_YY) -
      LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B_YY) =
      LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B) -
      LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B) := by
    rw [hL_shift, hR_shift]; ring
  exact ⟨hBYY_projL, hBYY_projR, hB_projL, hB_projR, hTraceR, hTraceL, hDiff1, hDiff2⟩

/-- Bundled bimodule contraction data for **Proposition 4.4**, showing that `ε_L` and `ε_R` are
split epimorphisms of `End N`-bimodules with projective bimodule kernels `B_{XX ∘ YY}` and
`B_{YY ∘ XX}` (hence stably invertible), without any splitness hypothesis on `End N`. -/
structure ContractionData [IsArtinianRing Λᵐᵒᵖ] (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳) (E : ExactApproxData k Λ 𝒳) where
  ε : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
      BimodHom (End N) (BimodOfFunctor N E.XX) (End N)
  hε : ∀ b, ε.toFun b = End.of (b.val ≫ E.α.app _)
  εL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
         (BimodOfFunctor N E.XX)
  εR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
         (BimodOfFunctor N E.XX)
  hεL : ∀ x y, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y
  hεR : ∀ x y, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x
  secL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
         letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
         letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
         BimodHom (End N) (BimodOfFunctor N E.XX)
           (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
  secR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
         letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
         letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
         BimodHom (End N) (BimodOfFunctor N E.XX)
           (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
  hεL_sec : ∀ b, εL.toFun (secL.toFun b) = b
  hεR_sec : ∀ b, εR.toFun (secR.toFun b) = b
  ιL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BimodOfFunctor N (E.YY ⋙ E.XX))
         (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
  rL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
         (BimodOfFunctor N (E.YY ⋙ E.XX))
  hεL_ιL : ∀ z, εL.toFun (ιL.toFun z) = 0
  hrL_ιL : ∀ z, rL.toFun (ιL.toFun z) = z
  hsplitL : ∀ w, ιL.toFun (rL.toFun w) + secL.toFun (εL.toFun w) = w
  dL : ℕ
  sFL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
        BimodHom (End N) (BimodOfFunctor N (E.YY ⋙ E.XX)) (Fin dL → FreeBimod k (End N))
  rFL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
        BimodHom (End N) (Fin dL → FreeBimod k (End N)) (BimodOfFunctor N (E.YY ⋙ E.XX))
  hretL : ∀ z, rFL.toFun (sFL.toFun z) = z
  ιR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.YY))
         (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
  rR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
       letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
       BimodHom (End N) (BalancedTensor k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX))
         (BimodOfFunctor N (E.XX ⋙ E.YY))
  hεR_ιR : ∀ z, εR.toFun (ιR.toFun z) = 0
  hrR_ιR : ∀ z, rR.toFun (ιR.toFun z) = z
  hsplitR : ∀ w, ιR.toFun (rR.toFun w) + secR.toFun (εR.toFun w) = w
  dR : ℕ
  sFR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
        BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.YY)) (Fin dR → FreeBimod k (End N))
  rFR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
        BimodHom (End N) (Fin dR → FreeBimod k (End N)) (BimodOfFunctor N (E.XX ⋙ E.YY))
  hretR : ∀ z, rFR.toFun (sFR.toFun z) = z
  hIsoL : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
          letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
          letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
          IsStablyIso k (End N) εL
  hIsoR : let N := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ ⊞ E.injCogen
          letI := BalancedTensor.leftModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
          letI := BalancedTensor.rightModule k (End N) (BimodOfFunctor N E.XX) (BimodOfFunctor N E.XX)
          IsStablyIso k (End N) εR

/-- **Proposition 4.4**: Over any field `k`, for a split finite-dimensional `k`-algebra `Λ`
(`D : SplitData k Λ`), a resolving subcategory `𝒳 ⊆ mod Λ`, and an exact approximation package
`E : ExactApproxData k Λ 𝒳` (without any splitness hypothesis on `End N`), the contractions
`ε_L, ε_R : B ⊗_Γ B → B` are split epimorphisms of `Γ`-bimodules whose kernels are isomorphic as
`Γ`-bimodules to `B_{XX ∘ YY}` (`BimodOfFunctor N (E.YY ⋙ E.XX)`) and `B_{YY ∘ XX}`
(`BimodOfFunctor N (E.XX ⋙ E.YY)`), both of which are projective `Γ`-bimodules. In particular,
`ε_L` and `ε_R` are stably invertible. -/
theorem prop_contractions [IsArtinianRing Λᵐᵒᵖ] (D : SplitData k Λ)
    {𝒳 : ObjectProperty (RightMod Λ)} (hRes : IsResolving 𝒳) (E : ExactApproxData k Λ 𝒳) :
    Nonempty (ContractionData D hRes E) := by
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  let I := E.injCogen
  let N := ΛMod ⊞ I
  let B := BimodOfFunctor N E.XX
  have hN_in_𝒳 : 𝒳 N := inAdd_N_subset_𝒳 hRes E (inAdd_self N)
  have hYYN_in_N : InAdd N (E.YY.obj N) :=
    inAdd_I_le_inAdd_N I ((E.isSubcatInjective_eq_inAdd_injCogen hRes) ▸
      E.YY_mem_isSubcatInjective_of_mem hRes hN_in_𝒳)
  obtain ⟨sN, rN, hsN, hιrN, hsumN, hsrN⟩ := E.alpha_splits_of_mem hRes hN_in_𝒳
  have hXXN_in_N : InAdd N (E.XX.obj N) := by
    let eXXN : E.XX.obj N ≅ N ⊞ E.YY.obj N :=
      { hom := biprod.lift (E.α.app N) rN
        inv := biprod.desc sN (E.ι.app N)
        hom_inv_id := by rw [biprod.lift_desc, add_comm]; exact hsumN
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, hsN,
                Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, hsrN,
                Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, E.ι_α N,
                Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, hιrN,
                Category.comp_id, biprod.inr_snd] }
    exact (inAdd_closedUnderIso N).of_iso eXXN.symm (inAdd_biprod N (inAdd_self N) hYYN_in_N)
  let ε : BimodHom (End N) B (End N) :=
    { toFun := fun b => End.of (b.val ≫ E.α.app N)
      map_add' := fun _ _ => End.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a b => End.ext (by
        change (b.val ≫ E.XX.map a.asHom) ≫ E.α.app N = (b.val ≫ E.α.app N) ≫ a.asHom
        rw [Category.assoc, E.α.naturality a.asHom, Category.assoc]; rfl)
      map_smul_right' := fun c b => End.ext (Category.assoc c.unop.asHom b.val (E.α.app N)) }
  let eBRk : B ≃ₗ[k] YonRMod N (E.XX.obj N) :=
    { toFun := fun b => ⟨b.val⟩, invFun := fun u => ⟨u.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eSwapBB : BalancedTensor k (End N) B B ≃ₗ[k]
      BalancedTensor k (End N) (YonRMod N (E.XX.obj N)) B :=
    LinearEquiv.ofLinearMap
      (balancedMap eBRk.toLinearMap LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl))
      (balancedMap eBRk.symm.toLinearMap LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl))
      (by apply balancedTensor_linearMap_ext; intro _ _; rfl)
      (by apply balancedTensor_linearMap_ext; intro _ _; rfl)
  let eYonBBk : BalancedTensor k (End N) (YonRMod N (E.XX.obj N)) B ≃ₗ[k]
      YonRMod N (E.XX.obj (E.XX.obj N)) :=
    yonRBalancedTensorEquivK N E.XX hXXN_in_N
  let eXX2k : YonRMod N (E.XX.obj (E.XX.obj N)) ≃ₗ[k] BimodOfFunctor N (E.XX ⋙ E.XX) :=
    { toFun := fun u => ⟨u.val⟩, invFun := fun b => ⟨b.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eBBk : BalancedTensor k (End N) B B ≃ₗ[k] BimodOfFunctor N (E.XX ⋙ E.XX) :=
    (eSwapBB.trans eYonBBk).trans eXX2k
  let _ := BalancedTensor.leftModule k (End N) B B
  let _ := BalancedTensor.rightModule k (End N) B B
  have heBB_left : ∀ (a : End N) (w : BalancedTensor k (End N) B B),
      eBBk (a • w) = a • eBBk w := by
    intro a w
    induction w using balancedTensor_inductionOn with
    | tmul b₁ b₂ =>
      apply BimodOfFunctor.ext
      change b₂.val ≫ E.XX.map (b₁.val ≫ E.XX.map a.asHom) =
        (b₂.val ≫ E.XX.map b₁.val) ≫ E.XX.map (E.XX.map a.asHom)
      rw [E.XX.map_comp, Category.assoc]
    | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have heBB_right : ∀ (c : (End N)ᵐᵒᵖ) (w : BalancedTensor k (End N) B B),
      eBBk (c • w) = c • eBBk w := by
    intro c w
    induction w using balancedTensor_inductionOn with
    | tmul b₁ b₂ =>
      apply BimodOfFunctor.ext
      exact (Category.assoc c.unop.asHom b₂.val (E.XX.map b₁.val)).symm
    | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  let εL_on_XX2 : BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.XX)) B :=
    { toFun := fun x => ⟨x.val ≫ E.XX.map (E.α.app N)⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a x => BimodOfFunctor.ext (by
        change (x.val ≫ E.XX.map (E.XX.map a.asHom)) ≫ E.XX.map (E.α.app N) =
          (x.val ≫ E.XX.map (E.α.app N)) ≫ E.XX.map a.asHom
        rw [Category.assoc, Category.assoc, ← E.XX.map_comp, ← E.XX.map_comp, E.α.naturality a.asHom]; rfl)
      map_smul_right' := fun c x => BimodOfFunctor.ext (Category.assoc c.unop.asHom x.val _).symm }
  let εR_on_XX2 : BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.XX)) B :=
    { toFun := fun x => ⟨x.val ≫ E.α.app (E.XX.obj N)⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a x => BimodOfFunctor.ext (by
        change (x.val ≫ E.XX.map (E.XX.map a.asHom)) ≫ E.α.app (E.XX.obj N) =
          (x.val ≫ E.α.app (E.XX.obj N)) ≫ E.XX.map a.asHom
        rw [Category.assoc, Category.assoc, E.α.naturality (E.XX.map a.asHom)]; rfl)
      map_smul_right' := fun c x => BimodOfFunctor.ext (Category.assoc c.unop.asHom x.val _).symm }
  let eBBHom : BimodHom (End N) (BalancedTensor k (End N) B B) (BimodOfFunctor N (E.XX ⋙ E.XX)) :=
    { toFun := eBBk, map_add' := eBBk.map_add,
      map_smul_left' := heBB_left, map_smul_right' := heBB_right }
  let eBBInv : BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.XX)) (BalancedTensor k (End N) B B) :=
    { toFun := eBBk.symm, map_add' := eBBk.symm.map_add,
      map_smul_left' := fun a x => eBBk.injective (by rw [eBBk.apply_symm_apply, heBB_left, eBBk.apply_symm_apply]),
      map_smul_right' := fun c x => eBBk.injective (by rw [eBBk.apply_symm_apply, heBB_right, eBBk.apply_symm_apply]) }
  let εL : BimodHom (End N) (BalancedTensor k (End N) B B) B :=
    { toFun := fun w => εL_on_XX2.toFun (eBBHom.toFun w)
      map_add' := fun w₁ w₂ => by rw [eBBHom.map_add', εL_on_XX2.map_add']
      map_smul_left' := fun a w => by rw [eBBHom.map_smul_left', εL_on_XX2.map_smul_left']
      map_smul_right' := fun c w => by rw [eBBHom.map_smul_right', εL_on_XX2.map_smul_right'] }
  let εR : BimodHom (End N) (BalancedTensor k (End N) B B) B :=
    { toFun := fun w => εR_on_XX2.toFun (eBBHom.toFun w)
      map_add' := fun w₁ w₂ => by rw [eBBHom.map_add', εR_on_XX2.map_add']
      map_smul_left' := fun a w => by rw [eBBHom.map_smul_left', εR_on_XX2.map_smul_left']
      map_smul_right' := fun c w => by rw [eBBHom.map_smul_right', εR_on_XX2.map_smul_right'] }
  have hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y := fun x y =>
    BimodOfFunctor.ext (by
      change (y.val ≫ E.XX.map x.val) ≫ E.XX.map (E.α.app N) = y.val ≫ E.XX.map (x.val ≫ E.α.app N)
      rw [Category.assoc, ← E.XX.map_comp])
  have hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x := fun x y =>
    BimodOfFunctor.ext (by
      change (y.val ≫ E.XX.map x.val) ≫ E.α.app (E.XX.obj N) = (y.val ≫ E.α.app N) ≫ x.val
      rw [Category.assoc, Category.assoc]
      exact congrArg (y.val ≫ ·) (E.α.naturality x.val))
  -- Left contraction splitting and kernel `B_{XX ∘ YY}` (`E.YY ⋙ E.XX`).
  let ΘL := E.YY ⋙ E.XX
  have hΘL_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map ΘL).ShortExact :=
    fun S hS => E.exact_XX (S.map E.YY) (E.exact_YY S hS)
  have hΘL_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (ΘL.obj M) :=
    fun M => E.XX_mem_isSubcatInjective_of_rightOrth hRes (E.YY_orth M)
  let ηL : ΘL ⟶ E.XX ⋙ E.XX := Functor.whiskerRight E.ι E.XX
  have hηL_inf : ∀ j : Fin D.m, ∃ (Q : RightMod Λ) (q : (E.XX ⋙ E.XX).obj (injEnv D j) ⟶ Q)
      (h : ηL.app (injEnv D j) ≫ q = 0),
      (ShortComplex.mk (ηL.app (injEnv D j)) q h).ShortExact ∧
      𝒳 ((E.XX ⋙ E.XX).obj (injEnv D j)) ∧ 𝒳 Q := fun j =>
    ⟨E.XX.obj (injEnv D j), E.XX.map (E.α.app (injEnv D j)),
      by change E.XX.map (E.ι.app (injEnv D j)) ≫ E.XX.map (E.α.app (injEnv D j)) = 0
         rw [← E.XX.map_comp, E.ι_α, E.XX.map_zero],
      E.exact_XX _ (E.seq_exact (injEnv D j)), E.XX_mem _, E.XX_mem _⟩
  obtain ⟨ρL, hρL⟩ := injFunctor_natRetraction D ΘL (E.XX ⋙ E.XX) hΘL_exact hΘL_inj ηL hηL_inf
  have hSeqL : (ShortComplex.mk (E.XX.map (E.ι.app N)) (E.XX.map (E.α.app N))
      (by rw [← E.XX.map_comp, E.ι_α, E.XX.map_zero])).ShortExact :=
    E.exact_XX _ (E.seq_exact N)
  have : Epi (E.XX.map (E.α.app N)) := hSeqL.epi_g
  let ρLN : E.XX.obj (E.XX.obj N) ⟶ E.XX.obj (E.YY.obj N) := ρL.app N
  have hρLN_ret : E.XX.map (E.ι.app N) ≫ ρLN = 𝟙 (E.XX.obj (E.YY.obj N)) :=
    congrArg (fun τ : ΘL ⟶ ΘL => τ.app N) hρL
  have h0L : E.XX.map (E.ι.app N) ≫ (𝟙 (E.XX.obj (E.XX.obj N)) - ρLN ≫ E.XX.map (E.ι.app N)) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hρLN_ret, Category.id_comp, sub_self]
  let sL : E.XX.obj N ⟶ E.XX.obj (E.XX.obj N) :=
    hSeqL.exact.desc (𝟙 (E.XX.obj (E.XX.obj N)) - ρLN ≫ E.XX.map (E.ι.app N)) h0L
  have hsL_g : E.XX.map (E.α.app N) ≫ sL = 𝟙 _ - ρLN ≫ E.XX.map (E.ι.app N) :=
    hSeqL.exact.g_desc _ h0L
  have hsL_sec : sL ≫ E.XX.map (E.α.app N) = 𝟙 (E.XX.obj N) := by
    apply (cancel_epi (E.XX.map (E.α.app N))).mp
    rw [← Category.assoc, hsL_g, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      ← E.XX.map_comp, E.ι_α, E.XX.map_zero, Limits.comp_zero, sub_zero]
    exact (Category.comp_id _).symm
  have hsL_nat : ∀ a : End N, E.XX.map a.asHom ≫ sL = sL ≫ E.XX.map (E.XX.map a.asHom) := fun a => by
    apply (cancel_epi (E.XX.map (E.α.app N))).mp
    have hαnat : E.XX.map a.asHom ≫ E.α.app N = E.α.app N ≫ a.asHom := E.α.naturality a.asHom
    rw [← Category.assoc, ← E.XX.map_comp, ← hαnat, E.XX.map_comp,
      Category.assoc, hsL_g, ← Category.assoc _ sL, hsL_g]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, Category.assoc]
    congr 1
    have hρnat : E.XX.map (E.XX.map a.asHom) ≫ ρLN = ρLN ≫ E.XX.map (E.YY.map a.asHom) :=
      ρL.naturality a.asHom
    have hιnat : E.XX.map (E.YY.map a.asHom) ≫ E.XX.map (E.ι.app N) =
        E.XX.map (E.ι.app N) ≫ E.XX.map (E.XX.map a.asHom) := by
      rw [← E.XX.map_comp, ← E.XX.map_comp, E.ι.naturality a.asHom]
    rw [← Category.assoc (E.XX.map (E.XX.map a.asHom)), hρnat, Category.assoc, hιnat]
  let secL_XX2 : BimodHom (End N) B (BimodOfFunctor N (E.XX ⋙ E.XX)) :=
    { toFun := fun b => ⟨b.val ≫ sL⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a b => BimodOfFunctor.ext (by
        change (b.val ≫ E.XX.map a.asHom) ≫ sL = (b.val ≫ sL) ≫ E.XX.map (E.XX.map a.asHom)
        rw [Category.assoc, hsL_nat a, Category.assoc])
      map_smul_right' := fun c b => BimodOfFunctor.ext (Category.assoc c.unop.asHom b.val sL).symm }
  let ιKL : BimodHom (End N) (BimodOfFunctor N ΘL) (BimodOfFunctor N (E.XX ⋙ E.XX)) :=
    { toFun := fun z => ⟨z.val ≫ E.XX.map (E.ι.app N)⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a z => BimodOfFunctor.ext (by
        change (z.val ≫ E.XX.map (E.YY.map a.asHom)) ≫ E.XX.map (E.ι.app N) =
          (z.val ≫ E.XX.map (E.ι.app N)) ≫ E.XX.map (E.XX.map a.asHom)
        rw [Category.assoc, Category.assoc, ← E.XX.map_comp, ← E.XX.map_comp, E.ι.naturality a.asHom])
      map_smul_right' := fun c z => BimodOfFunctor.ext (Category.assoc c.unop.asHom z.val _).symm }
  let rKL : BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.XX)) (BimodOfFunctor N ΘL) :=
    { toFun := fun x => ⟨x.val ≫ ρL.app N⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a x => BimodOfFunctor.ext (by
        change (x.val ≫ E.XX.map (E.XX.map a.asHom)) ≫ ρL.app N =
          (x.val ≫ ρL.app N) ≫ E.XX.map (E.YY.map a.asHom)
        rw [Category.assoc, Category.assoc]; exact congrArg (x.val ≫ ·) (ρL.naturality a.asHom))
      map_smul_right' := fun c x => BimodOfFunctor.ext (Category.assoc c.unop.asHom x.val _).symm }
  obtain ⟨dL, sFL, rFL, hretL⟩ := bimodOfInjFunctor_retract_freeBimod D hRes E ΘL hΘL_exact hΘL_inj
  let secL : BimodHom (End N) B (BalancedTensor k (End N) B B) :=
    { toFun := fun b => eBBInv.toFun (secL_XX2.toFun b)
      map_add' := fun _ _ => by rw [secL_XX2.map_add', eBBInv.map_add']
      map_smul_left' := fun _ _ => by rw [secL_XX2.map_smul_left', eBBInv.map_smul_left']
      map_smul_right' := fun _ _ => by rw [secL_XX2.map_smul_right', eBBInv.map_smul_right'] }
  let ιL : BimodHom (End N) (BimodOfFunctor N ΘL) (BalancedTensor k (End N) B B) :=
    { toFun := fun z => eBBInv.toFun (ιKL.toFun z)
      map_add' := fun _ _ => by rw [ιKL.map_add', eBBInv.map_add']
      map_smul_left' := fun _ _ => by rw [ιKL.map_smul_left', eBBInv.map_smul_left']
      map_smul_right' := fun _ _ => by rw [ιKL.map_smul_right', eBBInv.map_smul_right'] }
  let rL : BimodHom (End N) (BalancedTensor k (End N) B B) (BimodOfFunctor N ΘL) :=
    { toFun := fun w => rKL.toFun (eBBHom.toFun w)
      map_add' := fun _ _ => by rw [eBBHom.map_add', rKL.map_add']
      map_smul_left' := fun _ _ => by rw [eBBHom.map_smul_left', rKL.map_smul_left']
      map_smul_right' := fun _ _ => by rw [eBBHom.map_smul_right', rKL.map_smul_right'] }
  have hIsoL : IsStablyIso k (End N) εL :=
    isStablyIso_comp_bimodEquiv
      (isStablyIso_of_splitEpi_retract_freeBimod εL_on_XX2 secL_XX2
        (fun b => BimodOfFunctor.ext (by
          change (b.val ≫ sL) ≫ E.XX.map (E.α.app N) = b.val
          rw [Category.assoc, hsL_sec, Category.comp_id]))
        ιKL rKL
        (fun x => BimodOfFunctor.ext (by
          change (x.val ≫ ρLN) ≫ E.XX.map (E.ι.app N) +
            (x.val ≫ E.XX.map (E.α.app N)) ≫ sL = x.val
          rw [Category.assoc, Category.assoc, hsL_g, ← Preadditive.comp_add, add_sub_cancel]
          exact Category.comp_id x.val))
        dL sFL rFL hretL)
      eBBHom eBBInv eBBk.left_inv eBBk.right_inv
  -- Right contraction splitting and kernel `B_{YY ∘ XX}` (`E.XX ⋙ E.YY`).
  let ΘR := E.XX ⋙ E.YY
  have hΘR_exact : ∀ S : ShortComplex (RightMod Λ), S.ShortExact → (S.map ΘR).ShortExact :=
    fun S hS => E.exact_YY (S.map E.XX) (E.exact_XX S hS)
  have hΘR_inj : ∀ M : RightMod Λ, IsSubcatInjective 𝒳 (ΘR.obj M) :=
    fun M => E.YY_mem_isSubcatInjective_of_mem hRes (E.XX_mem M)
  let ηR : ΘR ⟶ E.XX ⋙ E.XX := Functor.whiskerLeft E.XX E.ι
  have hηR_inf : ∀ j : Fin D.m, ∃ (Q : RightMod Λ) (q : (E.XX ⋙ E.XX).obj (injEnv D j) ⟶ Q)
      (h : ηR.app (injEnv D j) ≫ q = 0),
      (ShortComplex.mk (ηR.app (injEnv D j)) q h).ShortExact ∧
      𝒳 ((E.XX ⋙ E.XX).obj (injEnv D j)) ∧ 𝒳 Q := fun j =>
    ⟨E.XX.obj (injEnv D j), E.α.app (E.XX.obj (injEnv D j)), E.ι_α (E.XX.obj (injEnv D j)),
      E.seq_exact (E.XX.obj (injEnv D j)), E.XX_mem _, E.XX_mem _⟩
  obtain ⟨ρR, hρR⟩ := injFunctor_natRetraction D ΘR (E.XX ⋙ E.XX) hΘR_exact hΘR_inj ηR hηR_inf
  have hSeqR := E.seq_exact (E.XX.obj N)
  have : Epi (E.α.app (E.XX.obj N)) := hSeqR.epi_g
  let ρRN : E.XX.obj (E.XX.obj N) ⟶ E.YY.obj (E.XX.obj N) := ρR.app N
  have hρRN_ret : E.ι.app (E.XX.obj N) ≫ ρRN = 𝟙 (E.YY.obj (E.XX.obj N)) :=
    congrArg (fun τ : ΘR ⟶ ΘR => τ.app N) hρR
  have h0R : E.ι.app (E.XX.obj N) ≫ (𝟙 (E.XX.obj (E.XX.obj N)) - ρRN ≫ E.ι.app (E.XX.obj N)) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hρRN_ret, Category.id_comp, sub_self]
  let sR : E.XX.obj N ⟶ E.XX.obj (E.XX.obj N) :=
    hSeqR.exact.desc (𝟙 (E.XX.obj (E.XX.obj N)) - ρRN ≫ E.ι.app (E.XX.obj N)) h0R
  have hsR_g : E.α.app (E.XX.obj N) ≫ sR = 𝟙 _ - ρRN ≫ E.ι.app (E.XX.obj N) :=
    hSeqR.exact.g_desc _ h0R
  have hsR_sec : sR ≫ E.α.app (E.XX.obj N) = 𝟙 (E.XX.obj N) := by
    apply (cancel_epi (E.α.app (E.XX.obj N))).mp
    rw [← Category.assoc, hsR_g, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      E.ι_α, Limits.comp_zero, sub_zero]
    exact (Category.comp_id _).symm
  have hsR_nat : ∀ a : End N, E.XX.map a.asHom ≫ sR = sR ≫ E.XX.map (E.XX.map a.asHom) := fun a => by
    apply (cancel_epi (E.α.app (E.XX.obj N))).mp
    have hαnat : E.XX.map (E.XX.map a.asHom) ≫ E.α.app (E.XX.obj N) =
        E.α.app (E.XX.obj N) ≫ E.XX.map a.asHom := E.α.naturality (E.XX.map a.asHom)
    rw [← Category.assoc, ← hαnat, Category.assoc, hsR_g, ← Category.assoc _ sR, hsR_g]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, Category.assoc]
    congr 1
    have hρnat : E.XX.map (E.XX.map a.asHom) ≫ ρRN = ρRN ≫ E.YY.map (E.XX.map a.asHom) :=
      ρR.naturality a.asHom
    have hιnat := E.ι.naturality (E.XX.map a.asHom)
    rw [← Category.assoc (E.XX.map (E.XX.map a.asHom)), hρnat, Category.assoc, hιnat]
  let secR_XX2 : BimodHom (End N) B (BimodOfFunctor N (E.XX ⋙ E.XX)) :=
    { toFun := fun b => ⟨b.val ≫ sR⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a b => BimodOfFunctor.ext (by
        change (b.val ≫ E.XX.map a.asHom) ≫ sR = (b.val ≫ sR) ≫ E.XX.map (E.XX.map a.asHom)
        rw [Category.assoc, hsR_nat a, Category.assoc])
      map_smul_right' := fun c b => BimodOfFunctor.ext (Category.assoc c.unop.asHom b.val sR).symm }
  let ιKR : BimodHom (End N) (BimodOfFunctor N ΘR) (BimodOfFunctor N (E.XX ⋙ E.XX)) :=
    { toFun := fun z => ⟨z.val ≫ E.ι.app (E.XX.obj N)⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a z => BimodOfFunctor.ext (by
        change (z.val ≫ E.YY.map (E.XX.map a.asHom)) ≫ E.ι.app (E.XX.obj N) =
          (z.val ≫ E.ι.app (E.XX.obj N)) ≫ E.XX.map (E.XX.map a.asHom)
        rw [Category.assoc, Category.assoc, E.ι.naturality (E.XX.map a.asHom)])
      map_smul_right' := fun c z => BimodOfFunctor.ext (Category.assoc c.unop.asHom z.val _).symm }
  let rKR : BimodHom (End N) (BimodOfFunctor N (E.XX ⋙ E.XX)) (BimodOfFunctor N ΘR) :=
    { toFun := fun x => ⟨x.val ≫ ρR.app N⟩
      map_add' := fun _ _ => BimodOfFunctor.ext (Preadditive.add_comp _ _ _ _ _ _)
      map_smul_left' := fun a x => BimodOfFunctor.ext (by
        change (x.val ≫ E.XX.map (E.XX.map a.asHom)) ≫ ρR.app N =
          (x.val ≫ ρR.app N) ≫ E.YY.map (E.XX.map a.asHom)
        rw [Category.assoc, Category.assoc]; exact congrArg (x.val ≫ ·) (ρR.naturality a.asHom))
      map_smul_right' := fun c x => BimodOfFunctor.ext (Category.assoc c.unop.asHom x.val _).symm }
  obtain ⟨dR, sFR, rFR, hretR⟩ := bimodOfInjFunctor_retract_freeBimod D hRes E ΘR hΘR_exact hΘR_inj
  let secR : BimodHom (End N) B (BalancedTensor k (End N) B B) :=
    { toFun := fun b => eBBInv.toFun (secR_XX2.toFun b)
      map_add' := fun _ _ => by rw [secR_XX2.map_add', eBBInv.map_add']
      map_smul_left' := fun _ _ => by rw [secR_XX2.map_smul_left', eBBInv.map_smul_left']
      map_smul_right' := fun _ _ => by rw [secR_XX2.map_smul_right', eBBInv.map_smul_right'] }
  let ιR : BimodHom (End N) (BimodOfFunctor N ΘR) (BalancedTensor k (End N) B B) :=
    { toFun := fun z => eBBInv.toFun (ιKR.toFun z)
      map_add' := fun _ _ => by rw [ιKR.map_add', eBBInv.map_add']
      map_smul_left' := fun _ _ => by rw [ιKR.map_smul_left', eBBInv.map_smul_left']
      map_smul_right' := fun _ _ => by rw [ιKR.map_smul_right', eBBInv.map_smul_right'] }
  let rR : BimodHom (End N) (BalancedTensor k (End N) B B) (BimodOfFunctor N ΘR) :=
    { toFun := fun w => rKR.toFun (eBBHom.toFun w)
      map_add' := fun _ _ => by rw [eBBHom.map_add', rKR.map_add']
      map_smul_left' := fun _ _ => by rw [eBBHom.map_smul_left', rKR.map_smul_left']
      map_smul_right' := fun _ _ => by rw [eBBHom.map_smul_right', rKR.map_smul_right'] }
  have hIsoR : IsStablyIso k (End N) εR :=
    isStablyIso_comp_bimodEquiv
      (isStablyIso_of_splitEpi_retract_freeBimod εR_on_XX2 secR_XX2
        (fun b => BimodOfFunctor.ext (by
          change (b.val ≫ sR) ≫ E.α.app (E.XX.obj N) = b.val
          rw [Category.assoc, hsR_sec, Category.comp_id]))
        ιKR rKR
        (fun x => BimodOfFunctor.ext (by
          change (x.val ≫ ρRN) ≫ E.ι.app (E.XX.obj N) +
            (x.val ≫ E.α.app (E.XX.obj N)) ≫ sR = x.val
          rw [Category.assoc, Category.assoc, hsR_g, ← Preadditive.comp_add, add_sub_cancel]
          exact Category.comp_id x.val))
        dR sFR rFR hretR)
      eBBHom eBBInv eBBk.left_inv eBBk.right_inv
  exact ⟨{
    ε := ε, hε := fun _ => rfl, εL := εL, εR := εR, hεL := hεL, hεR := hεR
    secL := secL, secR := secR
    hεL_sec := fun b => by
      change εL_on_XX2.toFun (eBBk (eBBk.symm (secL_XX2.toFun b))) = b
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (b.val ≫ sL) ≫ E.XX.map (E.α.app N) = b.val
        rw [Category.assoc, hsL_sec, Category.comp_id])
    hεR_sec := fun b => by
      change εR_on_XX2.toFun (eBBk (eBBk.symm (secR_XX2.toFun b))) = b
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (b.val ≫ sR) ≫ E.α.app (E.XX.obj N) = b.val
        rw [Category.assoc, hsR_sec, Category.comp_id])
    ιL := ιL, rL := rL
    hεL_ιL := fun z => by
      change εL_on_XX2.toFun (eBBk (eBBk.symm (ιKL.toFun z))) = 0
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (z.val ≫ E.XX.map (E.ι.app N)) ≫ E.XX.map (E.α.app N) = 0
        rw [Category.assoc, ← E.XX.map_comp, E.ι_α, E.XX.map_zero, Limits.comp_zero])
    hrL_ιL := fun z => by
      change rKL.toFun (eBBk (eBBk.symm (ιKL.toFun z))) = z
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (z.val ≫ E.XX.map (E.ι.app N)) ≫ ρLN = z.val
        rw [Category.assoc, hρLN_ret]
        exact Category.comp_id z.val)
    hsplitL := fun w => eBBk.injective (by
      rw [map_add]
      change eBBk (eBBk.symm (ιKL.toFun (rKL.toFun (eBBk w)))) +
        eBBk (eBBk.symm (secL_XX2.toFun (εL_on_XX2.toFun (eBBk w)))) = eBBk w
      rw [eBBk.apply_symm_apply, eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change ((eBBk w).val ≫ ρLN) ≫ E.XX.map (E.ι.app N) +
          ((eBBk w).val ≫ E.XX.map (E.α.app N)) ≫ sL = (eBBk w).val
        rw [Category.assoc, Category.assoc, hsL_g, ← Preadditive.comp_add, add_sub_cancel]
        exact Category.comp_id _))
    dL := dL, sFL := sFL, rFL := rFL, hretL := hretL
    ιR := ιR, rR := rR
    hεR_ιR := fun z => by
      change εR_on_XX2.toFun (eBBk (eBBk.symm (ιKR.toFun z))) = 0
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (z.val ≫ E.ι.app (E.XX.obj N)) ≫ E.α.app (E.XX.obj N) = 0
        rw [Category.assoc, E.ι_α, Limits.comp_zero])
    hrR_ιR := fun z => by
      change rKR.toFun (eBBk (eBBk.symm (ιKR.toFun z))) = z
      rw [eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change (z.val ≫ E.ι.app (E.XX.obj N)) ≫ ρRN = z.val
        rw [Category.assoc, hρRN_ret]
        exact Category.comp_id z.val)
    hsplitR := fun w => eBBk.injective (by
      rw [map_add]
      change eBBk (eBBk.symm (ιKR.toFun (rKR.toFun (eBBk w)))) +
        eBBk (eBBk.symm (secR_XX2.toFun (εR_on_XX2.toFun (eBBk w)))) = eBBk w
      rw [eBBk.apply_symm_apply, eBBk.apply_symm_apply]
      exact BimodOfFunctor.ext (by
        change ((eBBk w).val ≫ ρRN) ≫ E.ι.app (E.XX.obj N) +
          ((eBBk w).val ≫ E.α.app (E.XX.obj N)) ≫ sR = (eBBk w).val
        rw [Category.assoc, Category.assoc, hsR_g, ← Preadditive.comp_add, add_sub_cancel]
        exact Category.comp_id _))
    dR := dR, sFR := sFR, rFR := rFR, hretR := hretR
    hIsoL := hIsoL, hIsoR := hIsoR }⟩

/-- **Theorem 5.14 (`resolvingCountingSplit_main`)**: Let `Λ` be a split finite-dimensional `k`-algebra
over an arbitrary field `k` with `D : SplitData k Λ`, and let `𝒳 ⊆ RightMod Λ` be a
contravariantly finite resolving subcategory such that every indecomposable relatively injective
object has split endomorphism ring. Then `𝒳` admits an injective cogenerator `I` (with
`IsSubcatInjective 𝒳 = InAdd I`) and `SubcatExactK0 𝒳 ≃+ (Fin D.m → ℤ)` (so
`Module.finrank ℤ (SubcatExactK0 𝒳) = D.m`). -/
theorem resolvingCountingSplit_main
    (hsplit : IsSplitAlgebra k Λ) (D : SplitData k Λ)
    (𝒳 : ObjectProperty (RightMod Λ)) (hRes : IsResolving 𝒳) (hCF : IsContravariantlyFinite 𝒳)
    (hSplitInj : ∀ J : RightMod Λ, IsSubcatInjective 𝒳 J → Statement.IsIndecomposable J → IsSplitEnd k J) :
    (∃ I : RightMod Λ, IsSubcatInjective 𝒳 I ∧
      (∀ X : RightMod Λ, 𝒳 X → ∃ (n : ℕ) (S : ShortComplex (RightMod Λ)),
        S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = finPower I n ∧ 𝒳 S.X₃) ∧
      IsSubcatInjective 𝒳 = InAdd I) ∧
    Module.finrank ℤ (SubcatExactK0 𝒳) = D.m ∧
    Nonempty (SubcatExactK0 𝒳 ≃+ (Fin D.m → ℤ)) := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  obtain ⟨E⟩ := exists_exact_approximation hsplit 𝒳 hRes hCF
  let I := E.injCogen
  let ΛMod : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ
  let N := ΛMod ⊞ I
  have : Module.Finite k (End N) := module_finite_end N
  have : Module.Finite k (End N)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := End N))
  have : IsNoetherianRing (End N) := IsNoetherianRing.of_finite k (End N)
  have : IsNoetherianRing (End N)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End N)ᵐᵒᵖ
  -- Step 1: `End N` is a split `k`-algebra.
  have hsplitΓ : IsSplitAlgebra k (End N) := isSplitAlgebra_end_Λ_biprod_I hsplit D hRes hSplitInj E
  obtain ⟨D_Γ⟩ := SplitData.ofIsSplitAlgebra hsplitΓ
  -- Step 2 (Proposition 4.2): Biprojectivity and trace difference formula.
  let Idata : InAddSplitK0Data I := buildInAddSplitK0Data (k := k) I
  obtain ⟨_, _, hB_projL, hB_projR, _, _, hRankDiff1, hRankDiff2⟩ :=
    prop_kernel_biprojective_and_traces D hRes E Idata
  -- Step 3 (Proposition 4.4): Contractions `εL, εR` are stably invertible.
  obtain ⟨C⟩ := prop_contractions D hRes E
  -- Step 4 (Theorem 5.1): Apply the all-characteristic Bimodule Trace Theorem!
  let B := BimodOfFunctor N E.XX
  have hEqTrace : Matrix.trace (D_Γ.leftMatrix B) = Matrix.trace (D_Γ.rightMatrix B) :=
    trace_leftMatrix_eq_rightMatrix D_Γ C.ε C.εL C.εR C.hεL C.hεR C.hIsoL C.hIsoR
  have hTrL : LinearMap.trace ℤ (PropSplitK0 (isLeftProj (End N))) (leftTensorEnd k (End N) B) =
      Matrix.trace (D_Γ.leftMatrix B) := by
    rw [leftTensorEnd_eq_splitData D_Γ B, D_Γ.trace_leftProjEnd B]
  have hTrR : LinearMap.trace ℤ (PropSplitK0 (isRightProj (End N))) (rightTensorEnd k (End N) B) =
      Matrix.trace (D_Γ.rightMatrix B) := by
    rw [rightTensorEnd_eq_splitData D_Γ B, D_Γ.trace_rightProjEnd B]
  have hDiff0 : (Module.finrank ℤ (SubcatExactK0 𝒳) : ℤ) - (D.m : ℤ) = 0 := by
    rw [hRankDiff1, hRankDiff2, hTrL, hTrR, hEqTrace, sub_self]
  have hRankEq : Module.finrank ℤ (SubcatExactK0 𝒳) = D.m := by omega
  obtain ⟨hFreeK0, _⟩ := E.exactK0_free_and_rank_formula hRes D Idata
  obtain ⟨eK0⟩ := hFreeK0
  let eFin : (Fin (Module.finrank ℤ (SubcatExactK0 𝒳)) → ℤ) ≃+ (Fin D.m → ℤ) :=
    { toFun := fun f i => f (finCongr hRankEq.symm i)
      invFun := fun g j => g (finCongr hRankEq j)
      left_inv := fun f => by funext j; simp
      right_inv := fun g => by funext i; simp
      map_add' := fun _ _ => rfl }
  refine ⟨⟨I, E.injCogen_isSubcatInjective hRes,
      fun X hX => E.exists_inflation_injCogen hRes hX,
      E.isSubcatInjective_eq_inAdd_injCogen hRes⟩,
    hRankEq,
    ⟨eK0.trans eFin⟩⟩

end MainReduction

end ExactCategoriesProjectiveInjective.Reduction
