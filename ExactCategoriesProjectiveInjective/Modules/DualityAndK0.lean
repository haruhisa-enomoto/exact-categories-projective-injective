module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.SimpleModule.Basic
public import ExactCategoriesProjectiveInjective.Bimodule.ProjectiveTrace
public import ExactCategoriesProjectiveInjective.Bimodule.SplitAlgebra
public import ExactCategoriesProjectiveInjective.Modules.RadicalAndCover
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Duality, Grothendieck groups, Krull–Schmidt bases, and split endomorphism rings

This module provides the shared module-theoretic and Grothendieck-group infrastructure needed for
Section 3.3 (`ExactApproximation.lean`), Section 4 (`BimoduleReduction.lean`), and Sections 2 & 5
(`Exact/`):

1. **Direct `k`-duality** `kDual : (LeftMod Λ)ᵒᵖ ⥤ RightMod Λ` and
   `kDualOp : (RightMod Λ)ᵒᵖ ⥤ LeftMod Λ` forming an equivalence `kDualEquiv`, giving the
   injective cogenerator `DΛ k Λ : RightMod Λ` (every `M : RightMod Λ` embeds into
   `finPower (DΛ k Λ) n`).
2. **Projective–simple–injective data** for `D : SplitData k Λ`:
   `indecProjRight D i`, `simpleRight D i`, `injEnv D i`, natural `k`-linear isomorphisms
   `(indecProjRight D i ⟶ M) ≃ₗ[k] rightPeirce (D.p i) M.obj` and
   `Module.Dual k (M ⟶ injEnv D i) ≃ₗ[k] (indecProjRight D i ⟶ M)`, and the socle inclusion
   `socleIncl D i : simpleRight D i ⟶ injEnv D i`.
3. **Grothendieck group universal properties and explicit bases**:
   - `SubcatExactK0.of` / `lift` / `hom_ext` and `PropSplitK0.lift` / `hom_ext`;
   - `modK0Equiv D : SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) ≃+ (Fin D.m → ℤ)`;
   - `InAddSplitK0Data`: for any `I : RightMod Λ`, finiteness of `SubcatIndClasses (InAdd I)`
     and an explicit Krull–Schmidt isomorphism `PropSplitK0 (InAdd I) ≃+ (Fin r → ℤ)`;
   - `nat_card_subcatIndClasses_isRightProj D`: `Nat.card (SubcatIndClasses (isRightProj Λ)) = D.m`.
4. **Splitness of endomorphism rings**:
   - `isSplitEnd_of_projective_indecomposable`: indecomposable projectives over a split algebra
     have split endomorphism rings;
   - `isSplitEnd_of_isAlgClosed`: over an algebraically closed field, every indecomposable object
     in an idempotent-complete Hom-finite `k`-linear category has split endomorphism ring;
   - `isSplitAlgebra_end_of_isSplitEnd`: if `N ≅ ⨁_{a : Fin r} X a` in a `k`-linear additive
     category and each `X a` has `IsSplitEnd k (X a)`, then `IsSplitAlgebra k (End N)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace ExactCategoriesProjectiveInjective.Modules

open ExactCategoriesProjectiveInjective.Statement ExactCategoriesProjectiveInjective.Bimodule

universe u v

/-! ### 0. Compatibility helpers -/

section Helpers

variable {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

theorem isIndecomposable_iff_indecomposable (X : C) :
    Statement.IsIndecomposable X ↔ CategoryTheory.Indecomposable X :=
  ⟨fun ⟨h0, hdec⟩ => ⟨h0, fun A B e => hdec A B ⟨e⟩⟩,
   fun ⟨h0, hdec⟩ => ⟨h0, fun A B ⟨e⟩ => hdec A B e⟩⟩

/-- Helper `IsScalarTower` for `Module.compHom _ (algebraMap k R)`. -/
theorem isScalarTower_compHom (k : Type u) [CommSemiring k] (R : Type u) [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    letI : Module k M := Module.compHom M (algebraMap k R)
    IsScalarTower k R M := by
  let _ : Module k M := Module.compHom M (algebraMap k R)
  exact ⟨fun c a x => by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap k R c) a x⟩

/-- Membership characterization for `rightPeirce` of an idempotent `e` (`e * e = e`). -/
theorem mem_rightPeirce_iff {k Γ : Type u} [Field k] [Ring Γ] [Algebra k Γ]
    {M : Type*} [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    {e : Γ} (he : e * e = e) {x : M} :
    x ∈ SplitSimpleRight.rightPeirce (k := k) (M := M) e ↔ MulOpposite.op e • x = x := by
  constructor
  · rintro ⟨v, rfl⟩
    change MulOpposite.op e • (MulOpposite.op e • v) = MulOpposite.op e • v
    rw [smul_smul, ← MulOpposite.op_mul, he]
  · intro hx
    exact ⟨x, hx⟩

end Helpers

/-! ### 1. Direct `k`-duality for finite-dimensional modules over a `k`-algebra -/

section KDuality

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ]

/-- Wrapper for the `k`-dual of a left `Λ`-module `M`, equipped with its right `Λ`-module
(i.e. left `Λᵐᵒᵖ`-module) structure `(MulOpposite.op a • φ)(x) = φ(a • x)`. -/
structure RightDualMod (M : Type u) [AddCommGroup M] [Module Λ M] where
  toDual : letI : Module k M := Module.compHom M (algebraMap k Λ); Module.Dual k M

/-- Wrapper for the `k`-dual of a right `Λ`-module `N`, equipped with its left `Λ`-module
structure `(a • ψ)(y) = ψ(MulOpposite.op a • y)`. -/
structure LeftDualMod (N : Type u) [AddCommGroup N] [Module Λᵐᵒᵖ N] where
  toDual : letI : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ); Module.Dual k N

variable {k Λ}

section RightDualInst

variable {M : Type u} [AddCommGroup M] [Module Λ M]

@[ext]
theorem RightDualMod.ext {φ ψ : RightDualMod k Λ M} (h : φ.toDual = ψ.toDual) : φ = ψ := by
  cases φ; cases ψ; congr

instance : AddCommGroup (RightDualMod k Λ M) :=
  letI : Module k M := Module.compHom M (algebraMap k Λ)
  let e : RightDualMod k Λ M ≃ Module.Dual k M :=
    { toFun := RightDualMod.toDual, invFun := RightDualMod.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  e.addCommGroup

instance : Module Λᵐᵒᵖ (RightDualMod k Λ M) :=
  letI : Module k M := Module.compHom M (algebraMap k Λ)
  { smul := fun a φ =>
      ⟨{ toFun := fun x => φ.toDual (a.unop • x)
         map_add' := fun x y => by rw [smul_add, map_add]
         map_smul' := fun c x => by
           dsimp only [RingHom.id_apply]
           have hc : a.unop • (algebraMap k Λ c • x) = algebraMap k Λ c • (a.unop • x) := by
             rw [smul_smul, smul_smul, Algebra.commutes]
           change φ.toDual (a.unop • (algebraMap k Λ c • x)) = c * φ.toDual (a.unop • x)
           rw [hc]
           exact φ.toDual.map_smul c (a.unop • x) }⟩
    one_smul := fun φ => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x
      change φ.toDual ((1 : Λ) • x) = φ.toDual x; rw [one_smul]
    mul_smul := fun a b φ => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x
      change φ.toDual ((b.unop * a.unop) • x) = φ.toDual (b.unop • (a.unop • x))
      rw [mul_smul]
    smul_zero := fun a => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x; rfl
    smul_add := fun a φ ψ => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x; rfl
    add_smul := fun a b φ => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x
      change φ.toDual ((a.unop + b.unop) • x) = φ.toDual (a.unop • x) + φ.toDual (b.unop • x)
      rw [add_smul, map_add]
    zero_smul := fun φ => by
      apply RightDualMod.ext; apply LinearMap.ext; intro x
      change φ.toDual ((0 : Λ) • x) = 0
      rw [zero_smul, map_zero] }

/-- Underlying `k`-linear equivalence `RightDualMod k Λ M ≃ₗ[k] Module.Dual k M` using the
`k`-action through `Λᵐᵒᵖ`. -/
def RightDualMod.equivDual :
    letI : Module k M := Module.compHom M (algebraMap k Λ)
    letI : Module k (RightDualMod k Λ M) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
    RightDualMod k Λ M ≃ₗ[k] Module.Dual k M :=
  letI : Module k M := Module.compHom M (algebraMap k Λ)
  letI : Module k (RightDualMod k Λ M) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
  { toFun := fun φ => φ.toDual
    invFun := fun φ => ⟨φ⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun c φ => by
      apply LinearMap.ext; intro x
      change φ.toDual (algebraMap k Λ c • x) = c * φ.toDual x
      exact φ.toDual.map_smul c x }

instance [Module.Finite k Λ] [Module.Finite Λ M] : Module.Finite Λᵐᵒᵖ (RightDualMod k Λ M) := by
  let _ : Module k M := Module.compHom M (algebraMap k Λ)
  have : IsScalarTower k Λ M := isScalarTower_compHom k Λ M
  have : Module.Finite k M := Module.Finite.trans Λ M
  let _ : Module k (RightDualMod k Λ M) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
  have : IsScalarTower k Λᵐᵒᵖ (RightDualMod k Λ M) := isScalarTower_compHom k Λᵐᵒᵖ _
  have : Module.Finite k (RightDualMod k Λ M) :=
    Module.Finite.equiv (RightDualMod.equivDual (k := k) (Λ := Λ) (M := M)).symm
  exact Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ (RightDualMod k Λ M)

end RightDualInst

section LeftDualInst

variable {N : Type u} [AddCommGroup N] [Module Λᵐᵒᵖ N]

@[ext]
theorem LeftDualMod.ext {φ ψ : LeftDualMod k Λ N} (h : φ.toDual = ψ.toDual) : φ = ψ := by
  cases φ; cases ψ; congr

instance : AddCommGroup (LeftDualMod k Λ N) :=
  letI : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ)
  let e : LeftDualMod k Λ N ≃ Module.Dual k N :=
    { toFun := LeftDualMod.toDual, invFun := LeftDualMod.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  e.addCommGroup

instance : Module Λ (LeftDualMod k Λ N) :=
  letI : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ)
  { smul := fun a φ =>
      ⟨{ toFun := fun y => φ.toDual (MulOpposite.op a • y)
         map_add' := fun x y => by rw [smul_add, map_add]
         map_smul' := fun c y => by
           dsimp only [RingHom.id_apply]
           have hc : MulOpposite.op a • (MulOpposite.op (algebraMap k Λ c) • y) =
               MulOpposite.op (algebraMap k Λ c) • (MulOpposite.op a • y) := by
             rw [smul_smul, smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, Algebra.commutes]
           change φ.toDual (MulOpposite.op a • (MulOpposite.op (algebraMap k Λ c) • y)) =
             c * φ.toDual (MulOpposite.op a • y)
           rw [hc]
           exact φ.toDual.map_smul c (MulOpposite.op a • y) }⟩
    one_smul := fun φ => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y
      change φ.toDual ((1 : Λᵐᵒᵖ) • y) = φ.toDual y; rw [one_smul]
    mul_smul := fun a b φ => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y
      change φ.toDual (MulOpposite.op (a * b) • y) =
        φ.toDual (MulOpposite.op b • (MulOpposite.op a • y))
      rw [MulOpposite.op_mul, mul_smul]
    smul_zero := fun a => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y; rfl
    smul_add := fun a φ ψ => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y; rfl
    add_smul := fun a b φ => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y
      change φ.toDual (MulOpposite.op (a + b) • y) =
        φ.toDual (MulOpposite.op a • y) + φ.toDual (MulOpposite.op b • y)
      rw [MulOpposite.op_add, add_smul, map_add]
    zero_smul := fun φ => by
      apply LeftDualMod.ext; apply LinearMap.ext; intro y
      change φ.toDual ((0 : Λᵐᵒᵖ) • y) = 0
      rw [zero_smul, map_zero] }

/-- Underlying `k`-linear equivalence `LeftDualMod k Λ N ≃ₗ[k] Module.Dual k N` using the
`k`-action through `Λ`. -/
def LeftDualMod.equivDual :
    letI : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ)
    letI : Module k (LeftDualMod k Λ N) := Module.compHom _ (algebraMap k Λ)
    LeftDualMod k Λ N ≃ₗ[k] Module.Dual k N :=
  letI : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ)
  letI : Module k (LeftDualMod k Λ N) := Module.compHom _ (algebraMap k Λ)
  { toFun := fun φ => φ.toDual
    invFun := fun φ => ⟨φ⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun c φ => by
      apply LinearMap.ext; intro y
      change φ.toDual (algebraMap k Λᵐᵒᵖ c • y) = c * φ.toDual y
      exact φ.toDual.map_smul c y }

instance [Module.Finite k Λ] [Module.Finite Λᵐᵒᵖ N] : Module.Finite Λ (LeftDualMod k Λ N) := by
  let _ : Module k N := Module.compHom N (algebraMap k Λᵐᵒᵖ)
  have : IsScalarTower k Λᵐᵒᵖ N := isScalarTower_compHom k Λᵐᵒᵖ N
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  have : Module.Finite k N := Module.Finite.trans Λᵐᵒᵖ N
  let _ : Module k (LeftDualMod k Λ N) := Module.compHom _ (algebraMap k Λ)
  have : IsScalarTower k Λ (LeftDualMod k Λ N) := isScalarTower_compHom k Λ _
  have : Module.Finite k (LeftDualMod k Λ N) :=
    Module.Finite.equiv (LeftDualMod.equivDual (k := k) (Λ := Λ) (N := N)).symm
  exact Module.Finite.of_restrictScalars_finite k Λ (LeftDualMod k Λ N)

end LeftDualInst

/-- Contravariant `k`-duality `D : (LeftMod Λ)ᵒᵖ ⥤ RightMod Λ`. -/
def kDual (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ] :
    (LeftMod Λ)ᵒᵖ ⥤ RightMod Λ where
  obj M := FGModuleCat.of Λᵐᵒᵖ (RightDualMod k Λ M.unop.obj)
  map {M₁ M₂} f :=
    letI : Module k M₁.unop.obj := Module.compHom M₁.unop.obj (algebraMap k Λ)
    letI : Module k M₂.unop.obj := Module.compHom M₂.unop.obj (algebraMap k Λ)
    FGModuleCat.ofHom
      { toFun := fun φ =>
          ⟨{ toFun := fun x => φ.toDual (f.unop.hom.hom x)
             map_add' := fun x y => by rw [map_add, map_add]
             map_smul' := fun c x => by
               dsimp only [RingHom.id_apply]
               change φ.toDual (f.unop.hom.hom (algebraMap k Λ c • x)) = c * φ.toDual (f.unop.hom.hom x)
               rw [f.unop.hom.hom.map_smul]
               exact φ.toDual.map_smul c (f.unop.hom.hom x) }⟩
        map_add' := fun φ ψ => by
          apply RightDualMod.ext; apply LinearMap.ext; intro x; rfl
        map_smul' := fun a φ => by
          apply RightDualMod.ext; apply LinearMap.ext; intro x
          exact (congrArg φ.toDual (f.unop.hom.hom.map_smul a.unop x)).symm }
  map_id M := by
    let _ : Module k M.unop.obj := Module.compHom M.unop.obj (algebraMap k Λ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply RightDualMod.ext; apply LinearMap.ext; intro x; rfl
  map_comp {M₁ M₂ M₃} f g := by
    let _ : Module k M₃.unop.obj := Module.compHom M₃.unop.obj (algebraMap k Λ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply RightDualMod.ext; apply LinearMap.ext; intro x; rfl

/-- Contravariant `k`-duality `D : (RightMod Λ)ᵒᵖ ⥤ LeftMod Λ`. -/
def kDualOp (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ] :
    (RightMod Λ)ᵒᵖ ⥤ LeftMod Λ where
  obj N := FGModuleCat.of Λ (LeftDualMod k Λ N.unop.obj)
  map {N₁ N₂} f :=
    letI : Module k N₁.unop.obj := Module.compHom N₁.unop.obj (algebraMap k Λᵐᵒᵖ)
    letI : Module k N₂.unop.obj := Module.compHom N₂.unop.obj (algebraMap k Λᵐᵒᵖ)
    FGModuleCat.ofHom
      { toFun := fun φ =>
          ⟨{ toFun := fun y => φ.toDual (f.unop.hom.hom y)
             map_add' := fun x y => by rw [map_add, map_add]
             map_smul' := fun c y => by
               dsimp only [RingHom.id_apply]
               change φ.toDual (f.unop.hom.hom (algebraMap k Λᵐᵒᵖ c • y)) =
                 c * φ.toDual (f.unop.hom.hom y)
               rw [f.unop.hom.hom.map_smul]
               exact φ.toDual.map_smul c (f.unop.hom.hom y) }⟩
        map_add' := fun φ ψ => by
          apply LeftDualMod.ext; apply LinearMap.ext; intro y; rfl
        map_smul' := fun a φ => by
          apply LeftDualMod.ext; apply LinearMap.ext; intro y
          exact (congrArg φ.toDual (f.unop.hom.hom.map_smul (MulOpposite.op a) y)).symm }
  map_id N := by
    let _ : Module k N.unop.obj := Module.compHom N.unop.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply LeftDualMod.ext; apply LinearMap.ext; intro y; rfl
  map_comp {N₁ N₂ N₃} f g := by
    let _ : Module k N₃.unop.obj := Module.compHom N₃.unop.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply LeftDualMod.ext; apply LinearMap.ext; intro y; rfl

variable (k Λ) [Module.Finite k Λ]

instance : (kDual k Λ).Additive where
  map_add := by
    intro X Y f g
    let _ : Module k X.unop.obj := Module.compHom X.unop.obj (algebraMap k Λ)
    let _ : Module k Y.unop.obj := Module.compHom Y.unop.obj (algebraMap k Λ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply RightDualMod.ext; apply LinearMap.ext; intro x
    exact map_add φ.toDual (f.unop.hom.hom x) (g.unop.hom.hom x)

instance : (kDualOp k Λ).Additive where
  map_add := by
    intro X Y f g
    let _ : Module k X.unop.obj := Module.compHom X.unop.obj (algebraMap k Λᵐᵒᵖ)
    let _ : Module k Y.unop.obj := Module.compHom Y.unop.obj (algebraMap k Λᵐᵒᵖ)
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply LeftDualMod.ext; apply LinearMap.ext; intro y
    exact map_add φ.toDual (f.unop.hom.hom y) (g.unop.hom.hom y)

/-- Evaluation isomorphism `M ≅ kDualOp (kDual M)` for `M : LeftMod Λ`. -/
noncomputable def kDualEvalLeft (M : LeftMod Λ) :
    M ≅ (kDualOp k Λ).obj (op ((kDual k Λ).obj (op M))) := by
  haveI : IsNoetherianRing Λ := IsNoetherianRing.of_finite k Λ
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λ)
  haveI : IsScalarTower k Λ M.obj := isScalarTower_compHom k Λ M.obj
  haveI : Module.Finite k M.obj := Module.Finite.trans Λ M.obj
  letI : Module k (RightDualMod k Λ M.obj) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
  let ev : M.obj →ₗ[Λ] LeftDualMod k Λ (RightDualMod k Λ M.obj) :=
    { toFun := fun x =>
        ⟨{ toFun := fun φ => φ.toDual x
           map_add' := fun _ _ => rfl
           map_smul' := fun c φ => by
             change φ.toDual (algebraMap k Λ c • x) = c * φ.toDual x
             exact φ.toDual.map_smul c x }⟩
      map_add' := fun x y => by
        apply LeftDualMod.ext; apply LinearMap.ext; intro φ
        exact map_add φ.toDual x y
      map_smul' := fun a x => by
        apply LeftDualMod.ext; apply LinearMap.ext; intro φ; rfl }
  have hbij : Function.Bijective ev := by
    let : Module k (LeftDualMod k Λ (RightDualMod k Λ M.obj)) := Module.compHom _ (algebraMap k Λ)
    let e1 : LeftDualMod k Λ (RightDualMod k Λ M.obj) ≃ₗ[k] Module.Dual k (Module.Dual k M.obj) :=
      (LeftDualMod.equivDual (k := k) (Λ := Λ) (N := RightDualMod k Λ M.obj)).trans
        (RightDualMod.equivDual (k := k) (Λ := Λ) (M := M.obj)).symm.dualMap
    have hcomp : (e1 ∘ ev) =
        (Module.evalEquiv k M.obj : M.obj → Module.Dual k (Module.Dual k M.obj)) := by
      ext x φ; rfl
    have hbij_comp : Function.Bijective (e1 ∘ ev) := by
      rw [hcomp]; exact (Module.evalEquiv k M.obj).bijective
    exact (Function.Bijective.of_comp_iff' e1.bijective ev).mp hbij_comp
  exact fgModuleCatIsoOfLinearEquiv (LinearEquiv.ofBijective ev hbij)

/-- Evaluation isomorphism `N ≅ kDual (kDualOp N)` for `N : RightMod Λ`. -/
noncomputable def kDualEvalRight (N : RightMod Λ) :
    N ≅ (kDual k Λ).obj (op ((kDualOp k Λ).obj (op N))) := by
  haveI : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  letI : Module k N.obj := Module.compHom N.obj (algebraMap k Λᵐᵒᵖ)
  haveI : IsScalarTower k Λᵐᵒᵖ N.obj := isScalarTower_compHom k Λᵐᵒᵖ N.obj
  haveI : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  haveI : Module.Finite k N.obj := Module.Finite.trans Λᵐᵒᵖ N.obj
  letI : Module k (LeftDualMod k Λ N.obj) := Module.compHom _ (algebraMap k Λ)
  let ev : N.obj →ₗ[Λᵐᵒᵖ] RightDualMod k Λ (LeftDualMod k Λ N.obj) :=
    { toFun := fun y =>
        ⟨{ toFun := fun φ => φ.toDual y
           map_add' := fun _ _ => rfl
           map_smul' := fun c φ => by
             change φ.toDual (algebraMap k Λᵐᵒᵖ c • y) = c * φ.toDual y
             exact φ.toDual.map_smul c y }⟩
      map_add' := fun x y => by
        apply RightDualMod.ext; apply LinearMap.ext; intro φ
        exact map_add φ.toDual x y
      map_smul' := fun a y => by
        apply RightDualMod.ext; apply LinearMap.ext; intro φ; rfl }
  have hbij : Function.Bijective ev := by
    let : Module k (RightDualMod k Λ (LeftDualMod k Λ N.obj)) := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
    let e1 : RightDualMod k Λ (LeftDualMod k Λ N.obj) ≃ₗ[k] Module.Dual k (Module.Dual k N.obj) :=
      (RightDualMod.equivDual (k := k) (Λ := Λ) (M := LeftDualMod k Λ N.obj)).trans
        (LeftDualMod.equivDual (k := k) (Λ := Λ) (N := N.obj)).symm.dualMap
    have hcomp : (e1 ∘ ev) =
        (Module.evalEquiv k N.obj : N.obj → Module.Dual k (Module.Dual k N.obj)) := by
      ext y φ; rfl
    have hbij_comp : Function.Bijective (e1 ∘ ev) := by
      rw [hcomp]; exact (Module.evalEquiv k N.obj).bijective
    exact (Function.Bijective.of_comp_iff' e1.bijective ev).mp hbij_comp
  exact fgModuleCatIsoOfLinearEquiv (LinearEquiv.ofBijective ev hbij)

/-- The `k`-duality equivalence `(LeftMod Λ)ᵒᵖ ≌ RightMod Λ`. -/
noncomputable def kDualEquiv : (LeftMod Λ)ᵒᵖ ≌ RightMod Λ :=
  CategoryTheory.Equivalence.mk (kDual k Λ) (kDualOp k Λ).rightOp
    (NatIso.ofComponents (fun M => (kDualEvalLeft k Λ M.unop).op.symm)
      (fun {M₁ M₂} f => by
        apply Quiver.Hom.unop_inj
        change (kDualEvalLeft k Λ M₂.unop).inv ≫ f.unop =
          (kDualOp k Λ).map ((kDual k Λ).map f).op ≫ (kDualEvalLeft k Λ M₁.unop).inv
        have hnat : f.unop ≫ (kDualEvalLeft k Λ M₁.unop).hom =
            (kDualEvalLeft k Λ M₂.unop).hom ≫ (kDualOp k Λ).map ((kDual k Λ).map f).op := by
          let _ : Module k M₁.unop.obj := Module.compHom M₁.unop.obj (algebraMap k Λ)
          let _ : Module k ((kDual k Λ).obj (op M₁.unop)).obj := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply LeftDualMod.ext; apply LinearMap.ext; intro φ; rfl
        rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]))
    (NatIso.ofComponents (fun N => (kDualEvalRight k Λ N).symm)
      (fun {N₁ N₂} f => by
        have hnat : f ≫ (kDualEvalRight k Λ N₂).hom =
            (kDualEvalRight k Λ N₁).hom ≫ (kDual k Λ).map ((kDualOp k Λ).map f.op).op := by
          let _ : Module k N₂.obj := Module.compHom N₂.obj (algebraMap k Λᵐᵒᵖ)
          let _ : Module k ((kDualOp k Λ).obj (op N₂)).obj := Module.compHom _ (algebraMap k Λ)
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro y
          apply RightDualMod.ext; apply LinearMap.ext; intro φ; rfl
        change (kDual k Λ).map ((kDualOp k Λ).map f.op).op ≫ (kDualEvalRight k Λ N₂).inv =
          (kDualEvalRight k Λ N₁).inv ≫ f
        rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]))

/-- `kDual k Λ` sends projective left `Λ`-modules to injective right `Λ`-modules. -/
theorem kDual_injective_of_projective (P : LeftMod Λ) [Projective P] :
    Injective ((kDual k Λ).obj (op P)) := by
  refine ⟨fun {X Y} f i hi => ?_⟩
  let eqv := kDualEquiv k Λ
  let i' : (eqv.inverse.obj Y).unop ⟶ (eqv.inverse.obj X).unop := (eqv.inverse.map i).unop
  have : Mono (eqv.inverse.map i) := eqv.inverse.map_mono i
  have : Epi i' := inferInstance
  let f0 : X ⟶ eqv.functor.obj (op P) := f
  let f' : P ⟶ (eqv.inverse.obj X).unop :=
    (eqv.unitIso.app (op P)).inv.unop ≫ (eqv.inverse.map f0).unop
  let g' : P ⟶ (eqv.inverse.obj Y).unop := Projective.factorThru f' i'
  have hg' : g' ≫ i' = f' := Projective.factorThru_comp f' i'
  let g : Y ⟶ eqv.functor.obj (op P) :=
    eqv.fullyFaithfulInverse.preimage (g'.op ≫ (eqv.unitIso.app (op P)).hom)
  have hcomp : i ≫ g = f0 := eqv.fullyFaithfulInverse.map_injective <| by
    rw [eqv.inverse.map_comp, eqv.fullyFaithfulInverse.map_preimage, ← Category.assoc]
    have hgi : eqv.inverse.map i ≫ g'.op = f'.op := by
      apply Quiver.Hom.unop_inj; exact hg'
    rw [hgi]
    have hf' : f'.op = eqv.inverse.map f0 ≫ (eqv.unitIso.app (op P)).inv := rfl
    rw [hf', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨g, hcomp⟩

/-- The injective cogenerator `DΛ := Hom_k(Λ, k)` of `RightMod Λ`. -/
abbrev DΛ : RightMod Λ := (kDual k Λ).obj (op (FGModuleCat.of Λ Λ))

instance : Injective (DΛ k Λ) := by
  have : IsNoetherianRing Λ := IsNoetherianRing.of_finite k Λ
  have : Projective (FGModuleCat.of Λ Λ) :=
    fgModuleCat_projective_of_module_projective (FGModuleCat.of Λ Λ)
  exact kDual_injective_of_projective k Λ (FGModuleCat.of Λ Λ)

/-- Every finitely generated right `Λ`-module embeds into a finite power `finPower (DΛ k Λ) n`. -/
theorem exists_mono_finPower_DΛ (M : RightMod Λ) :
    ∃ (n : ℕ) (ι : M ⟶ finPower (DΛ k Λ) n), Mono ι := by
  let L : LeftMod Λ := (kDualOp k Λ).obj (op M)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Λ) (M := L.obj)
  let n := s.card
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let Λobj : LeftMod Λ := FGModuleCat.of Λ Λ
  have hFreeIso : ∀ m : ℕ, Nonempty (finPower Λobj m ≅ FGModuleCat.of Λ (Fin m → Λ)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨{ hom := 0, inv := 0, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
      · exact (isZero_zero _).eq_of_src _ _
      · apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; ext i; exact i.elim0
    | succ m ih =>
      obtain ⟨eM⟩ := ih
      let step : FGModuleCat.of Λ (Fin m → Λ) ⊞ Λobj ≅ FGModuleCat.of Λ (Fin (m + 1) → Λ) :=
        { hom := biprod.desc
            (FGModuleCat.ofHom
              { toFun := fun v => Fin.snoc v 0
                map_add' := fun v w => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
                map_smul' := fun r v => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp })
            (FGModuleCat.ofHom
              { toFun := fun a => Fin.snoc 0 a
                map_add' := fun a b => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
                map_smul' := fun r a => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp })
          inv := biprod.lift
            (FGModuleCat.ofHom
              { toFun := fun v => Fin.init v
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
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; ext j
                change Fin.init (Fin.snoc (α := fun _ => Λ) v 0) j = v j
                simp
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
                change Fin.snoc (α := fun _ => Λ) v (0 : Λ) (Fin.last m) = 0
                simp
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a; ext j
                change Fin.init (Fin.snoc (α := fun _ => Λ) (0 : Fin m → Λ) a) j = 0
                simp
              · rw [Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
                apply FGModuleCat.hom_ext; apply LinearMap.ext; intro a
                change Fin.snoc (α := fun _ => Λ) (0 : Fin m → Λ) a (Fin.last m) = a
                simp
          inv_hom_id := by
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; ext i
            let f1 : FGModuleCat.of Λ (Fin (m + 1) → Λ) ⟶ FGModuleCat.of Λ (Fin m → Λ) :=
              FGModuleCat.ofHom
                { toFun := fun w => Fin.init w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            let f2 : FGModuleCat.of Λ (Fin (m + 1) → Λ) ⟶ Λobj :=
              FGModuleCat.ofHom
                { toFun := fun w => w (Fin.last m), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            let g1 : FGModuleCat.of Λ (Fin m → Λ) ⟶ FGModuleCat.of Λ (Fin (m + 1) → Λ) :=
              FGModuleCat.ofHom
                { toFun := fun w => Fin.snoc (α := fun _ => Λ) w 0
                  map_add' := fun w₁ w₂ => by ext j; refine Fin.lastCases ?_ (fun r => ?_) j <;> simp
                  map_smul' := fun r w => by ext j; refine Fin.lastCases ?_ (fun r' => ?_) j <;> simp }
            let g2 : Λobj ⟶ FGModuleCat.of Λ (Fin (m + 1) → Λ) :=
              FGModuleCat.ofHom
                { toFun := fun a => Fin.snoc (α := fun _ => Λ) 0 a
                  map_add' := fun a b => by ext j; refine Fin.lastCases ?_ (fun r => ?_) j <;> simp
                  map_smul' := fun r a => by ext j; refine Fin.lastCases ?_ (fun r' => ?_) j <;> simp }
            have hld : biprod.lift f1 f2 ≫ biprod.desc g1 g2 = f1 ≫ g1 + f2 ≫ g2 :=
              biprod.lift_desc
            have hval := congrArg (fun h : FGModuleCat.of Λ (Fin (m + 1) → Λ) ⟶
                FGModuleCat.of Λ (Fin (m + 1) → Λ) => h.hom.hom v i) hld
            refine hval.trans ?_
            change Fin.snoc (α := fun _ => Λ) (Fin.init v) 0 i +
              Fin.snoc (α := fun _ => Λ) (0 : Fin m → Λ) (v (Fin.last m)) i = v i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init] }
      exact ⟨biprod.mapIso eM (Iso.refl Λobj) ≪≫ step⟩
  obtain ⟨eFn⟩ := hFreeIso n
  let pFun : (Fin n → Λ) →ₗ[Λ] L.obj :=
    { toFun := fun v => ∑ i : Fin n, v i • (e i).1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_smul] }
  have hp_surj : Function.Surjective pFun := by
    intro x
    have hx : x ∈ Submodule.span Λ (s : Set L.obj) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => c (e i), ?_⟩
    simp only [pFun, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype c (fun i a => a • (i : L.obj)) (fun _ => zero_smul Λ _)]
    exact Fintype.sum_equiv e (fun i => c (e i) • (e i).1) (fun a => c a • (a : L.obj)) fun _ => rfl
  let pHom : FGModuleCat.of Λ (Fin n → Λ) ⟶ L := FGModuleCat.ofHom pFun
  let p : finPower Λobj n ⟶ L := eFn.hom ≫ pHom
  have hp_epi : Epi p := by
    have : Epi pHom :=
      ⟨fun {Z} g₁ g₂ hg => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        obtain ⟨v, rfl⟩ := hp_surj x
        exact congrArg (fun h : FGModuleCat.of Λ (Fin n → Λ) ⟶ Z => h.hom.hom v) hg⟩
    exact epi_comp eFn.hom pHom
  have hDualPow : ∀ m : ℕ,
      Nonempty ((kDual k Λ).obj (op (finPower Λobj m)) ≅ finPower (DΛ k Λ) m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨((IsZero.iff_id_eq_zero ((kDual k Λ).obj (op 0))).mpr ?_).iso (isZero_zero _)⟩
      have : Subsingleton ((kDual k Λ).obj (op (0 : LeftMod Λ))).obj :=
        ⟨fun φ ψ => by
          let _ : Module k ((0 : LeftMod Λ).obj) := Module.compHom _ (algebraMap k Λ)
          apply RightDualMod.ext; apply LinearMap.ext; intro x
          have hx : x = 0 := by
            have h0 := (isZero_zero (LeftMod Λ)).eq_of_tgt
              (FGModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ x)) 0
            have h1 := congrArg (fun f : FGModuleCat.of Λ Λ ⟶ (0 : LeftMod Λ) => f.hom.hom 1) h0
            change (LinearMap.toSpanSingleton Λ _ x) 1 = 0 at h1
            rwa [LinearMap.toSpanSingleton_apply_one] at h1
          rw [hx, map_zero, map_zero]⟩
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ; exact Subsingleton.elim _ _
    | succ m ih =>
      obtain ⟨eM⟩ := ih
      let A := finPower Λobj m
      let eBip : (kDual k Λ).obj (op (A ⊞ Λobj)) ≅
          (kDual k Λ).obj (op A) ⊞ (kDual k Λ).obj (op Λobj) :=
        { hom := biprod.lift
            ((kDual k Λ).map (biprod.inl (X := A) (Y := Λobj)).op)
            ((kDual k Λ).map (biprod.inr (X := A) (Y := Λobj)).op)
          inv := biprod.desc
            ((kDual k Λ).map (biprod.fst (X := A) (Y := Λobj)).op)
            ((kDual k Λ).map (biprod.snd (X := A) (Y := Λobj)).op)
          hom_inv_id := by
            rw [biprod.lift_desc, ← (kDual k Λ).map_comp, ← (kDual k Λ).map_comp, ← (kDual k Λ).map_add]
            have htot : (biprod.inl (X := A) (Y := Λobj)).op ≫ (biprod.fst (X := A) (Y := Λobj)).op +
                (biprod.inr (X := A) (Y := Λobj)).op ≫ (biprod.snd (X := A) (Y := Λobj)).op = 𝟙 _ := by
              apply Quiver.Hom.unop_inj
              exact biprod.total
            rw [htot, (kDual k Λ).map_id]
          inv_hom_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← (kDual k Λ).map_comp]
                change (kDual k Λ).map (biprod.inl ≫ biprod.fst).op = _
                rw [biprod.inl_fst, op_id, (kDual k Λ).map_id, Category.comp_id, biprod.inl_fst]
              · rw [Category.assoc, biprod.lift_snd, ← (kDual k Λ).map_comp]
                change (kDual k Λ).map (biprod.inr ≫ biprod.fst).op = _
                rw [biprod.inr_fst, op_zero, (kDual k Λ).map_zero, Category.comp_id, biprod.inl_snd]
            · rw [biprod.inr_desc_assoc]; apply biprod.hom_ext
              · rw [Category.assoc, biprod.lift_fst, ← (kDual k Λ).map_comp]
                change (kDual k Λ).map (biprod.inl ≫ biprod.snd).op = _
                rw [biprod.inl_snd, op_zero, (kDual k Λ).map_zero, Category.comp_id, biprod.inr_fst]
              · rw [Category.assoc, biprod.lift_snd, ← (kDual k Λ).map_comp]
                change (kDual k Λ).map (biprod.inr ≫ biprod.snd).op = _
                rw [biprod.inr_snd, op_id, (kDual k Λ).map_id, Category.comp_id, biprod.inr_snd] }
      exact ⟨eBip ≪≫ biprod.mapIso eM (Iso.refl (DΛ k Λ))⟩
  obtain ⟨eDP⟩ := hDualPow n
  have : Mono p.op := inferInstance
  have : Mono ((kDual k Λ).map p.op) := (kDualEquiv k Λ).functor.map_mono p.op
  refine ⟨n, (kDualEvalRight k Λ M).hom ≫ (kDual k Λ).map p.op ≫ eDP.hom, ?_⟩
  have : Mono ((kDual k Λ).map p.op ≫ eDP.hom) := mono_comp _ _
  exact mono_comp _ _

end KDuality

/-! ### 2. Projective–simple–injective data for a split finite-dimensional algebra -/

section SplitModuleData

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]
variable (D : SplitData k Λ)

/-- The `i`-th indecomposable projective right `Λ`-module `P_i = p_i Λ` in `RightMod Λ`. -/
noncomputable abbrev indecProjRight (i : Fin D.m) : RightMod Λ :=
  letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  D.op.indecLeftProj i

/-- The `i`-th simple right `Λ`-module `S_i` in `RightMod Λ`. -/
noncomputable abbrev simpleRight (i : Fin D.m) : RightMod Λ :=
  FGModuleCat.of Λᵐᵒᵖ (SplitSimpleRight D i)

/-- The `i`-th indecomposable injective right `Λ`-module `E(S_i) = D(Λ p_i)` in `RightMod Λ`. -/
noncomputable abbrev injEnv (i : Fin D.m) : RightMod Λ :=
  letI := IsNoetherianRing.of_finite k Λ
  (kDual k Λ).obj (op (D.indecLeftProj i))

instance indecProjRight_projective (i : Fin D.m) : Projective (indecProjRight D i) := by
  let := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  exact D.op.isLeftProj_indecLeftProj i

instance injEnv_injective (i : Fin D.m) : Injective (injEnv D i) := by
  let := IsNoetherianRing.of_finite k Λ
  have : Projective (D.indecLeftProj i) := D.isLeftProj_indecLeftProj i
  exact kDual_injective_of_projective k Λ (D.indecLeftProj i)

/-- Natural `k`-linear equivalence `(P_i ⟶ M) ≃ₗ[k] M · p_i` (`rightPeirce`). -/
noncomputable def homIndecProjRightEquiv (i : Fin D.m) (M : RightMod Λ) :
    letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
    letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
    (indecProjRight D i ⟶ M) ≃ₗ[k] SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i) := by
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  have hp_idem : MulOpposite.op (D.p i) * MulOpposite.op (D.p i) = MulOpposite.op (D.p i) := by
    rw [← MulOpposite.op_mul, D.p_idem i]
  let e_elem : (indecProjRight D i).obj := ⟨MulOpposite.op (D.p i), Ideal.subset_span rfl⟩
  refine
    { toFun := fun f =>
        ⟨f.hom.hom e_elem, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
          rw [← f.hom.hom.map_smul]
          congr 1; apply Subtype.ext; exact hp_idem⟩
      invFun := fun ⟨x, hx⟩ =>
        FGModuleCat.ofHom
          { toFun := fun r => r.1 • x
            map_add' := fun r s => add_smul r.1 s.1 x
            map_smul' := fun a r => mul_smul a r.1 x }
      left_inv := fun f => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨r, hr⟩
        rw [Submodule.mem_span_singleton] at hr
        obtain ⟨a, rfl⟩ := hr
        change (a * MulOpposite.op (D.p i)) • f.hom.hom e_elem =
          f.hom.hom ⟨a * MulOpposite.op (D.p i), _⟩
        rw [← f.hom.hom.map_smul]
        congr 1; apply Subtype.ext
        change (a * MulOpposite.op (D.p i)) * MulOpposite.op (D.p i) = a * MulOpposite.op (D.p i)
        rw [mul_assoc, hp_idem]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        exact (mem_rightPeirce_iff (D.p_idem i)).mp hx
      map_add' := fun f g => by apply Subtype.ext; rfl
      map_smul' := fun c f => by apply Subtype.ext; rfl }

/-- Naturality of `homIndecProjRightEquiv` in `M`. -/
theorem homIndecProjRightEquiv_comp (i : Fin D.m) {M N : RightMod Λ}
    (f : indecProjRight D i ⟶ M) (g : M ⟶ N) :
    ((homIndecProjRightEquiv D i N) (f ≫ g)).1 =
      g.hom.hom ((homIndecProjRightEquiv D i M) f).1 := rfl

/-- Natural `k`-linear equivalence `(M ⟶ E(S_i)) ≃ₗ[k] Module.Dual k (M · p_i)`. -/
noncomputable def homInjEnvEquiv (i : Fin D.m) (M : RightMod Λ) :
    letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
    letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
    (M ⟶ injEnv D i) ≃ₗ[k]
      Module.Dual k (SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) := by
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  letI : Module k (D.indecLeftProj i).obj := Module.compHom _ (algebraMap k Λ)
  let pe : (D.indecLeftProj i).obj := ⟨D.p i, Ideal.subset_span rfl⟩
  have hp_mem : ∀ (a : (D.indecLeftProj i).obj) (x : M.obj),
      MulOpposite.op a.1 • x ∈ SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i) := by
    rintro ⟨a, ha⟩ x
    rw [Submodule.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [mem_rightPeirce_iff (D.p_idem i), smul_smul, ← MulOpposite.op_mul]
    change MulOpposite.op ((r * D.p i) * D.p i) • x = MulOpposite.op (r * D.p i) • x
    rw [mul_assoc, D.p_idem i]
  refine
    { toFun := fun f =>
        { toFun := fun ⟨x, _⟩ => (f.hom.hom x).toDual pe
          map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => by
            change (f.hom.hom (x + y)).toDual pe = _
            rw [map_add]; rfl
          map_smul' := fun c ⟨x, _⟩ => by
            dsimp only [RingHom.id_apply]
            change (f.hom.hom (algebraMap k Λᵐᵒᵖ c • x)).toDual pe = _
            rw [f.hom.hom.map_smul]
            change (f.hom.hom x).toDual (algebraMap k Λ c • pe) = _
            exact (f.hom.hom x).toDual.map_smul c pe }
      invFun := fun φ =>
        FGModuleCat.ofHom
          { toFun := fun x =>
              ⟨{ toFun := fun a => φ ⟨MulOpposite.op a.1 • x, hp_mem a x⟩
                 map_add' := fun a b => by
                   have h : (⟨MulOpposite.op (a.1 + b.1) • x, hp_mem (a + b) x⟩ :
                       SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) =
                       ⟨MulOpposite.op a.1 • x, hp_mem a x⟩ +
                       ⟨MulOpposite.op b.1 • x, hp_mem b x⟩ := by
                     apply Subtype.ext
                     change MulOpposite.op (a.1 + b.1) • x =
                       MulOpposite.op a.1 • x + MulOpposite.op b.1 • x
                     rw [MulOpposite.op_add, add_smul]
                   exact (congrArg φ h).trans (map_add φ _ _)
                 map_smul' := fun c a => by
                   dsimp only [RingHom.id_apply]
                   have h : (⟨MulOpposite.op (algebraMap k Λ c * a.1) • x,
                       hp_mem (algebraMap k Λ c • a) x⟩ :
                       SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) =
                       c • ⟨MulOpposite.op a.1 • x, hp_mem a x⟩ := by
                     apply Subtype.ext
                     change MulOpposite.op (algebraMap k Λ c * a.1) • x =
                       MulOpposite.op (algebraMap k Λ c) • (MulOpposite.op a.1 • x)
                     rw [Algebra.commutes, MulOpposite.op_mul, mul_smul]
                   exact (congrArg φ h).trans (φ.map_smul c _) }⟩
            map_add' := fun x y => by
              apply RightDualMod.ext; apply LinearMap.ext; intro a
              have h : (⟨MulOpposite.op a.1 • (x + y), hp_mem a (x + y)⟩ :
                  SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) =
                  ⟨MulOpposite.op a.1 • x, hp_mem a x⟩ + ⟨MulOpposite.op a.1 • y, hp_mem a y⟩ := by
                apply Subtype.ext; exact smul_add (MulOpposite.op a.1) x y
              exact (congrArg φ h).trans (map_add φ _ _)
            map_smul' := fun r x => by
              apply RightDualMod.ext; apply LinearMap.ext; intro a
              have h : (⟨MulOpposite.op a.1 • (r • x), hp_mem a (r • x)⟩ :
                  SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) =
                  ⟨MulOpposite.op (r.unop * a.1) • x, hp_mem (r.unop • a) x⟩ := by
                apply Subtype.ext
                change MulOpposite.op a.1 • (r • x) = MulOpposite.op (r.unop * a.1) • x
                rw [MulOpposite.op_mul, smul_smul]; rfl
              exact congrArg φ h }
      left_inv := fun f => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        apply RightDualMod.ext; apply LinearMap.ext; rintro ⟨a, ha⟩
        change (f.hom.hom (MulOpposite.op a • x)).toDual pe = (f.hom.hom x).toDual ⟨a, ha⟩
        rw [f.hom.hom.map_smul]
        change (f.hom.hom x).toDual (a • pe) = (f.hom.hom x).toDual ⟨a, ha⟩
        congr 1; apply Subtype.ext
        rw [Submodule.mem_span_singleton] at ha
        obtain ⟨r, rfl⟩ := ha
        change (r * D.p i) * D.p i = r * D.p i
        rw [mul_assoc, D.p_idem i]
      right_inv := fun φ => by
        apply LinearMap.ext; rintro ⟨x, hx⟩
        change φ ⟨MulOpposite.op (D.p i) • x, _⟩ = φ ⟨x, hx⟩
        congr 1; apply Subtype.ext; exact (mem_rightPeirce_iff (D.p_idem i)).mp hx
      map_add' := fun f g => by apply LinearMap.ext; rintro ⟨x, hx⟩; rfl
      map_smul' := fun c f => by
        apply LinearMap.ext; rintro ⟨x, hx⟩
        change (algebraMap k Λᵐᵒᵖ c • f.hom.hom x).toDual pe = c * (f.hom.hom x).toDual pe
        change (f.hom.hom x).toDual (algebraMap k Λ c • pe) = c * (f.hom.hom x).toDual pe
        exact (f.hom.hom x).toDual.map_smul c pe }

/-- Natural dual-Yoneda isomorphism `D Hom_Λ(M, E(S_i)) ≃ₗ[k] Hom_Λ(P_i, M)`. -/
noncomputable def dualHomInjEnvEquiv (i : Fin D.m) (M : RightMod Λ) :
    Module.Dual k (M ⟶ injEnv D i) ≃ₗ[k] (indecProjRight D i ⟶ M) := by
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  haveI : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  haveI : Module.Finite k M.obj := Module.Finite.trans Λᵐᵒᵖ M.obj
  exact (homInjEnvEquiv D i M).symm.dualMap.trans
    ((Module.evalEquiv k _).symm.trans (homIndecProjRightEquiv D i M).symm)

/-- Explicit evaluation formula for the inverse of `dualHomInjEnvEquiv`. -/
theorem dualHomInjEnvEquiv_symm_apply (i : Fin D.m) (M : RightMod Λ)
    (u : indecProjRight D i ⟶ M) (f : M ⟶ injEnv D i) :
    (dualHomInjEnvEquiv D i M).symm u f =
      RightDualMod.toDual ((u ≫ f).hom.hom ⟨MulOpposite.op (D.p i), Ideal.subset_span rfl⟩)
        ⟨D.p i, Ideal.subset_span rfl⟩ := by
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  have : Module.Finite k M.obj := Module.Finite.trans Λᵐᵒᵖ M.obj
  simp only [dualHomInjEnvEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    Module.evalEquiv_apply]
  rfl

/-- Naturality of `dualHomInjEnvEquiv.symm` in `M`. -/
theorem dualHomInjEnvEquiv_symm_comp (i : Fin D.m) {M N : RightMod Λ}
    (u : indecProjRight D i ⟶ M) (g : M ⟶ N) (f : N ⟶ injEnv D i) :
    (dualHomInjEnvEquiv D i N).symm (u ≫ g) f =
      (dualHomInjEnvEquiv D i M).symm u (g ≫ f) := by
  rw [dualHomInjEnvEquiv_symm_apply, dualHomInjEnvEquiv_symm_apply, Category.assoc]

/-- Naturality of `dualHomInjEnvEquiv` in `M`. -/
theorem dualHomInjEnvEquiv_natural (i : Fin D.m) {M N : RightMod Λ}
    (g : M ⟶ N) (Φ : Module.Dual k (M ⟶ injEnv D i)) :
    dualHomInjEnvEquiv D i N
        { toFun := fun f => Φ (g ≫ f)
          map_add' := fun f₁ f₂ => by rw [Preadditive.comp_add, map_add]
          map_smul' := fun c f => by
            dsimp only [RingHom.id_apply]
            rw [Linear.comp_smul, map_smul, smul_eq_mul] } =
      dualHomInjEnvEquiv D i M Φ ≫ g := by
  apply (dualHomInjEnvEquiv D i N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply LinearMap.ext; intro f
  rw [dualHomInjEnvEquiv_symm_comp]
  exact (LinearMap.congr_fun ((dualHomInjEnvEquiv D i M).symm_apply_apply Φ) (g ≫ f)).symm

omit [Module.Finite k Λ] in
private theorem finrank_rightPeirce_compHom_eq (i j : Fin D.m) :
    (letI : Module k (simpleRight D i).obj := Module.compHom (simpleRight D i).obj (algebraMap k Λᵐᵒᵖ)
     letI : IsScalarTower k Λᵐᵒᵖ (simpleRight D i).obj := isScalarTower_compHom k Λᵐᵒᵖ _
     Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := (simpleRight D i).obj) (D.p j))) =
    Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j)) := by
  let e : (letI : Module k (simpleRight D i).obj := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
           letI : IsScalarTower k Λᵐᵒᵖ (simpleRight D i).obj := isScalarTower_compHom k Λᵐᵒᵖ _
           SplitSimpleRight.rightPeirce (k := k) (M := (simpleRight D i).obj) (D.p j)) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, by rcases hx with ⟨v, rfl⟩; exact ⟨v, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, by rcases hx with ⟨v, rfl⟩; exact ⟨v, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c ⟨x, _⟩ => by
        apply Subtype.ext
        change MulOpposite.op (algebraMap k Λ c) • x = c • x
        rw [← algebraMap_smul Λᵐᵒᵖ c x]; rfl }
  exact e.finrank_eq

theorem finrank_hom_indecProjRight_simpleRight (i j : Fin D.m) :
    Module.finrank k (indecProjRight D j ⟶ simpleRight D i) = if i = j then 1 else 0 := by
  rw [(homIndecProjRightEquiv D j (simpleRight D i)).finrank_eq,
    finrank_rightPeirce_compHom_eq D i j]
  exact SplitSimpleRight.finrank_rightPeirce_simpleRight D i j

theorem finrank_hom_simpleRight_injEnv (i j : Fin D.m) :
    Module.finrank k (simpleRight D i ⟶ injEnv D j) = if i = j then 1 else 0 := by
  let _ : Module k (simpleRight D i).obj := Module.compHom (simpleRight D i).obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ (simpleRight D i).obj := isScalarTower_compHom k Λᵐᵒᵖ _
  rw [(homInjEnvEquiv D j (simpleRight D i)).finrank_eq, Subspace.dual_finrank_eq]
  rw [← (homIndecProjRightEquiv D j (simpleRight D i)).finrank_eq]
  exact finrank_hom_indecProjRight_simpleRight D i j

/-- There are no nonzero maps `S_i ⟶ E(S_j)` for `i ≠ j`. -/
theorem hom_simpleRight_injEnv_eq_zero_of_ne {i j : Fin D.m} (h : i ≠ j)
    (f : simpleRight D i ⟶ injEnv D j) : f = 0 := by
  have h0 : Module.finrank k (simpleRight D i ⟶ injEnv D j) = 0 := by
    rw [finrank_hom_simpleRight_injEnv]; simp [h]
  have : Subsingleton (simpleRight D i ⟶ injEnv D j) :=
    (Module.finrank_zero_iff (R := k)).mp h0
  exact Subsingleton.elim f 0

/-- Choice of nonzero socle inclusion `s_i : S_i ↪ E(S_i)`. -/
noncomputable def socleIncl (i : Fin D.m) : simpleRight D i ⟶ injEnv D i :=
  have h1 : Module.finrank k (simpleRight D i ⟶ injEnv D i) = 1 := by
    rw [finrank_hom_simpleRight_injEnv]; simp
  haveI : Nontrivial (simpleRight D i ⟶ injEnv D i) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  (exists_ne (0 : simpleRight D i ⟶ injEnv D i)).choose

theorem socleIncl_ne_zero (i : Fin D.m) : socleIncl D i ≠ 0 := by
  have h1 : Module.finrank k (simpleRight D i ⟶ injEnv D i) = 1 := by
    rw [finrank_hom_simpleRight_injEnv]; simp
  have : Nontrivial (simpleRight D i ⟶ injEnv D i) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  exact (exists_ne (0 : simpleRight D i ⟶ injEnv D i)).choose_spec

instance socleIncl_mono (i : Fin D.m) : Mono (socleIncl D i) := by
  have hker : LinearMap.ker (socleIncl D i).hom.hom = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker (socleIncl D i).hom.hom) with h | h
    · exact h
    · exfalso
      apply socleIncl_ne_zero D i
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hx : x ∈ LinearMap.ker (socleIncl D i).hom.hom := by rw [h]; trivial
      exact LinearMap.mem_ker.mp hx
  have hinj : Function.Injective (socleIncl D i).hom.hom := LinearMap.ker_eq_bot.mp hker
  exact ConcreteCategory.mono_of_injective (socleIncl D i) hinj

/-- Every morphism `S_i ⟶ E(S_i)` is a `k`-scalar multiple of `socleIncl D i`. -/
theorem hom_simpleRight_injEnv_eq_smul_socleIncl (i : Fin D.m)
    (f : simpleRight D i ⟶ injEnv D i) :
    ∃ c : k, f = c • socleIncl D i := by
  have h1 : Module.finrank k (simpleRight D i ⟶ injEnv D i) = 1 := by
    rw [finrank_hom_simpleRight_injEnv]; simp
  have htop : Submodule.span k ({socleIncl D i} : Set (simpleRight D i ⟶ injEnv D i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (socleIncl_ne_zero D i), h1]
  have hf : f ∈ Submodule.span k ({socleIncl D i} : Set (simpleRight D i ⟶ injEnv D i)) := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  exact ⟨c, hc.symm⟩

end SplitModuleData

/-! ### 3. Grothendieck groups and Krull–Schmidt bases -/

section GrothendieckHelpers

variable {Λ : Type u} [Ring Λ]

/-- Class of an object in `SubcatExactK0 𝒞`. -/
noncomputable def SubcatExactK0.of {𝒞 : ObjectProperty (RightMod Λ)} (X : RightMod Λ) (hX : 𝒞 X) :
    SubcatExactK0 𝒞 :=
  QuotientAddGroup.mk (FreeAddCommGroup.of (propIsoClassOf X hX))

theorem isoClassOf_eq_of_iso {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {X Y : C} (e : X ≅ Y) : isoClassOf X = isoClassOf Y :=
  Quotient.sound ⟨(equivSmallModel.{u} C).functor.mapIso e⟩

theorem iso_of_isoClassOf_eq {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {X Y : C} (h : isoClassOf X = isoClassOf Y) : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := Quotient.exact h
  exact ⟨(equivSmallModel.{u} C).unitIso.app X ≪≫
    (equivSmallModel.{u} C).inverse.mapIso e ≪≫ ((equivSmallModel.{u} C).unitIso.app Y).symm⟩

theorem propIsoClassOf_eq_of_iso {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {P : ObjectProperty C} {X Y : C} (hX : P X) (hY : P Y) (e : X ≅ Y) :
    propIsoClassOf X hX = propIsoClassOf Y hY :=
  Subtype.ext (isoClassOf_eq_of_iso e)

theorem SubcatExactK0.of_congr {𝒞 : ObjectProperty (RightMod Λ)}
    {X Y : RightMod Λ} (hX : 𝒞 X) (hY : 𝒞 Y) (e : X ≅ Y) :
    SubcatExactK0.of X hX = SubcatExactK0.of Y hY := by
  unfold SubcatExactK0.of
  rw [propIsoClassOf_eq_of_iso hX hY e]

theorem SubcatExactK0.of_shortExact {𝒞 : ObjectProperty (RightMod Λ)}
    {S : ShortComplex (RightMod Λ)} (hS : S.ShortExact)
    (h1 : 𝒞 S.X₁) (h2 : 𝒞 S.X₂) (h3 : 𝒞 S.X₃) :
    SubcatExactK0.of S.X₂ h2 = SubcatExactK0.of S.X₁ h1 + SubcatExactK0.of S.X₃ h3 := by
  have hmem : FreeAddCommGroup.of (propIsoClassOf S.X₂ h2) -
      FreeAddCommGroup.of (propIsoClassOf S.X₁ h1) -
      FreeAddCommGroup.of (propIsoClassOf S.X₃ h3) ∈ subcatConflationRelations 𝒞 :=
    AddSubgroup.subset_closure ⟨S, h1, h2, h3, hS, rfl⟩
  have h0 : QuotientAddGroup.mk (s := subcatConflationRelations 𝒞)
      (FreeAddCommGroup.of (propIsoClassOf S.X₂ h2) -
       FreeAddCommGroup.of (propIsoClassOf S.X₁ h1) -
       FreeAddCommGroup.of (propIsoClassOf S.X₃ h3)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change SubcatExactK0.of S.X₂ h2 - SubcatExactK0.of S.X₁ h1 - SubcatExactK0.of S.X₃ h3 = 0 at h0
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

theorem SubcatExactK0.of_biprod {𝒞 : ObjectProperty (RightMod Λ)}
    {X Y : RightMod Λ} (hX : 𝒞 X) (hY : 𝒞 Y) (hXY : 𝒞 (X ⊞ Y)) :
    SubcatExactK0.of (X ⊞ Y) hXY = SubcatExactK0.of X hX + SubcatExactK0.of Y hY := by
  let S : ShortComplex (RightMod Λ) :=
    ShortComplex.mk (biprod.inl (X := X) (Y := Y)) (biprod.snd (X := X) (Y := Y)) (by simp)
  have hS : S.ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst (X := X) (Y := Y), s := biprod.inr (X := X) (Y := Y),
        f_r := biprod.inl_fst, s_g := biprod.inr_snd, id := biprod.total }
  exact SubcatExactK0.of_shortExact hS hX hXY hY

theorem SubcatExactK0.of_zero {𝒞 : ObjectProperty (RightMod Λ)} (h0 : 𝒞 0) :
    SubcatExactK0.of 0 h0 = 0 := by
  have hS : (ShortComplex.mk (0 : (0 : RightMod Λ) ⟶ 0) 0 (by simp)).ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := 0, s := 0,
        f_r := (isZero_zero _).eq_of_src _ _,
        s_g := (isZero_zero _).eq_of_src _ _,
        id := (isZero_zero _).eq_of_src _ _ }
  have h2 := SubcatExactK0.of_shortExact hS h0 h0 h0
  exact add_eq_right.mp h2.symm

/-- Universal property of `SubcatExactK0 𝒞`. -/
noncomputable def SubcatExactK0.lift {𝒞 : ObjectProperty (RightMod Λ)} {G : Type*} [AddCommGroup G]
    (f : ∀ X : RightMod Λ, 𝒞 X → G)
    (hiso : ∀ {X Y : RightMod Λ} (hX : 𝒞 X) (hY : 𝒞 Y), Nonempty (X ≅ Y) → f X hX = f Y hY)
    (hexact : ∀ (S : ShortComplex (RightMod Λ)), S.ShortExact →
      ∀ (h1 : 𝒞 S.X₁) (h2 : 𝒞 S.X₂) (h3 : 𝒞 S.X₃), f S.X₂ h2 = f S.X₁ h1 + f S.X₃ h3) :
    SubcatExactK0 𝒞 →+ G := by
  let g : PropIsoClass 𝒞 → G := fun c => f c.2.choose c.2.choose_spec.2
  have hg : ∀ (X : RightMod Λ) (hX : 𝒞 X), g (propIsoClassOf X hX) = f X hX := fun X hX =>
    hiso _ hX (iso_of_isoClassOf_eq (propIsoClassOf X hX).2.choose_spec.1.symm)
  refine QuotientAddGroup.lift (subcatConflationRelations 𝒞) (FreeAddCommGroup.lift g) ?_
  intro x hx
  refine AddSubgroup.closure_induction (p := fun y _ => FreeAddCommGroup.lift g y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨S, h1, h2, h3, hS, rfl⟩
    simp only [map_sub, FreeAddCommGroup.lift_apply_of, hg]
    rw [hexact S hS h1 h2 h3]; abel
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a _ ha; rw [map_neg, ha, neg_zero]

@[simp]
theorem SubcatExactK0.lift_of {𝒞 : ObjectProperty (RightMod Λ)} {G : Type*} [AddCommGroup G]
    (f : ∀ X : RightMod Λ, 𝒞 X → G)
    (hiso : ∀ {X Y : RightMod Λ} (hX : 𝒞 X) (hY : 𝒞 Y), Nonempty (X ≅ Y) → f X hX = f Y hY)
    (hexact : ∀ (S : ShortComplex (RightMod Λ)), S.ShortExact →
      ∀ (h1 : 𝒞 S.X₁) (h2 : 𝒞 S.X₂) (h3 : 𝒞 S.X₃), f S.X₂ h2 = f S.X₁ h1 + f S.X₃ h3)
    (X : RightMod Λ) (hX : 𝒞 X) :
    SubcatExactK0.lift f hiso hexact (SubcatExactK0.of X hX) = f X hX := by
  dsimp only [SubcatExactK0.lift, SubcatExactK0.of]
  erw [QuotientAddGroup.lift_mk, FreeAddCommGroup.lift_apply_of]
  exact hiso _ hX (iso_of_isoClassOf_eq (propIsoClassOf X hX).2.choose_spec.1.symm)

theorem SubcatExactK0.hom_ext {𝒞 : ObjectProperty (RightMod Λ)} {G : Type*} [AddCommGroup G]
    {φ ψ : SubcatExactK0 𝒞 →+ G} (h : ∀ (X : RightMod Λ) (hX : 𝒞 X),
      φ (SubcatExactK0.of X hX) = ψ (SubcatExactK0.of X hX)) : φ = ψ := by
  apply AddMonoidHom.ext; intro x
  refine QuotientAddGroup.induction_on x fun y => ?_
  induction y using FreeAddCommGroup.induction_on with
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | of c =>
    obtain ⟨X, hXc, hX⟩ := c.2
    have hc : c = propIsoClassOf X hX := Subtype.ext hXc
    rw [hc]
    exact h X hX
  | neg c hc =>
    erw [QuotientAddGroup.mk_neg, map_neg, map_neg, hc]
  | add a b ha hb =>
    erw [QuotientAddGroup.mk_add, map_add, map_add, ha, hb]

/-- Universal property of `PropSplitK0 P`. -/
noncomputable def PropSplitK0.lift {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    {G : Type*} [AddCommGroup G]
    (f : ∀ X : C, P X → G)
    (hiso : ∀ {X Y : C} (hX : P X) (hY : P Y), Nonempty (X ≅ Y) → f X hX = f Y hY)
    (hbip : ∀ (X Y : C) (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)),
      f (X ⊞ Y) hXY = f X hX + f Y hY) :
    PropSplitK0 P →+ G := by
  let g : PropIsoClass P → G := fun c => f c.2.choose c.2.choose_spec.2
  have hg : ∀ (X : C) (hX : P X), g (propIsoClassOf X hX) = f X hX := fun X hX =>
    hiso _ hX (iso_of_isoClassOf_eq (propIsoClassOf X hX).2.choose_spec.1.symm)
  refine QuotientAddGroup.lift (propSplitRelations P) (FreeAddCommGroup.lift g) ?_
  intro x hx
  refine AddSubgroup.closure_induction (p := fun y _ => FreeAddCommGroup.lift g y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨X, Y, hX, hY, hXY, rfl⟩
    simp only [map_sub, FreeAddCommGroup.lift_apply_of, hg]
    rw [hbip X Y hX hY hXY]; abel
  · exact map_zero _
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a _ ha; rw [map_neg, ha, neg_zero]

@[simp]
theorem PropSplitK0.lift_of {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    {G : Type*} [AddCommGroup G]
    (f : ∀ X : C, P X → G)
    (hiso : ∀ {X Y : C} (hX : P X) (hY : P Y), Nonempty (X ≅ Y) → f X hX = f Y hY)
    (hbip : ∀ (X Y : C) (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)),
      f (X ⊞ Y) hXY = f X hX + f Y hY)
    (X : C) (hX : P X) :
    PropSplitK0.lift f hiso hbip (PropSplitK0.of X hX) = f X hX := by
  dsimp only [PropSplitK0.lift, PropSplitK0.of]
  erw [QuotientAddGroup.lift_mk, FreeAddCommGroup.lift_apply_of]
  exact hiso _ hX (iso_of_isoClassOf_eq (propIsoClassOf X hX).2.choose_spec.1.symm)

theorem PropSplitK0.of_congr {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    {X Y : C} (hX : P X) (hY : P Y) (e : X ≅ Y) :
    PropSplitK0.of X hX = PropSplitK0.of Y hY := by
  unfold PropSplitK0.of
  rw [propIsoClassOf_eq_of_iso hX hY e]

theorem PropSplitK0.of_biprod {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    {X Y : C} (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)) :
    PropSplitK0.of (X ⊞ Y) hXY = PropSplitK0.of X hX + PropSplitK0.of Y hY := by
  have hmem : FreeAddCommGroup.of (propIsoClassOf (X ⊞ Y) hXY) -
      FreeAddCommGroup.of (propIsoClassOf X hX) -
      FreeAddCommGroup.of (propIsoClassOf Y hY) ∈ propSplitRelations P :=
    AddSubgroup.subset_closure ⟨X, Y, hX, hY, hXY, rfl⟩
  have h0 : QuotientAddGroup.mk (s := propSplitRelations P)
      (FreeAddCommGroup.of (propIsoClassOf (X ⊞ Y) hXY) -
       FreeAddCommGroup.of (propIsoClassOf X hX) -
       FreeAddCommGroup.of (propIsoClassOf Y hY)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change PropSplitK0.of (X ⊞ Y) hXY - PropSplitK0.of X hX - PropSplitK0.of Y hY = 0 at h0
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

theorem PropSplitK0.of_zero {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    (h0 : P 0) (hiso : P.IsClosedUnderIsomorphisms) :
    PropSplitK0.of 0 h0 = 0 := by
  have e : (0 : C) ⊞ 0 ≅ 0 :=
    { hom := 0, inv := 0,
      hom_inv_id := by apply biprod.hom_ext' <;> exact (isZero_zero _).eq_of_src _ _,
      inv_hom_id := (isZero_zero _).eq_of_src _ _ }
  have h00 : P ((0 : C) ⊞ 0) := hiso.of_iso e.symm h0
  have h := PropSplitK0.of_biprod h0 h0 h00
  rw [PropSplitK0.of_congr h00 h0 e] at h
  exact add_eq_right.mp h.symm

theorem PropSplitK0.hom_ext {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [EssentiallySmall.{u} C] {P : ObjectProperty C}
    {G : Type*} [AddCommGroup G]
    {φ ψ : PropSplitK0 P →+ G} (h : ∀ (X : C) (hX : P X),
      φ (PropSplitK0.of X hX) = ψ (PropSplitK0.of X hX)) : φ = ψ := by
  apply AddMonoidHom.ext; intro x
  refine QuotientAddGroup.induction_on x fun y => ?_
  induction y using FreeAddCommGroup.induction_on with
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | of c =>
    obtain ⟨X, hXc, hX⟩ := c.2
    have hc : c = propIsoClassOf X hX := Subtype.ext hXc
    rw [hc]
    exact h X hX
  | neg c hc =>
    erw [QuotientAddGroup.mk_neg, map_neg, map_neg, hc]
  | add a b ha hb =>
    erw [QuotientAddGroup.mk_add, map_add, map_add, ha, hb]

end GrothendieckHelpers

section ModK0

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- The Peirce dimension `M ↦ finrank k (M · p_i)` is additive on short exact sequences. -/
theorem finrank_rightPeirce_shortExact (D : SplitData k Λ) (i : Fin D.m)
    (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact) :
    letI : Module k S.X₁.obj := Module.compHom S.X₁.obj (algebraMap k Λᵐᵒᵖ)
    letI : IsScalarTower k Λᵐᵒᵖ S.X₁.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₁.obj
    letI : Module k S.X₂.obj := Module.compHom S.X₂.obj (algebraMap k Λᵐᵒᵖ)
    letI : IsScalarTower k Λᵐᵒᵖ S.X₂.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₂.obj
    letI : Module k S.X₃.obj := Module.compHom S.X₃.obj (algebraMap k Λᵐᵒᵖ)
    letI : IsScalarTower k Λᵐᵒᵖ S.X₃.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₃.obj
    Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := S.X₂.obj) (D.p i)) =
      Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := S.X₁.obj) (D.p i)) +
      Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := S.X₃.obj) (D.p i)) := by
  have : IsNoetherianRing Λᵐᵒᵖ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  let _ : Module k S.X₁.obj := Module.compHom S.X₁.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ S.X₁.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₁.obj
  let _ : Module k S.X₂.obj := Module.compHom S.X₂.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ S.X₂.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₂.obj
  let _ : Module k S.X₃.obj := Module.compHom S.X₃.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ S.X₃.obj := isScalarTower_compHom k Λᵐᵒᵖ S.X₃.obj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  have : Module.Finite k S.X₁.obj := Module.Finite.trans Λᵐᵒᵖ S.X₁.obj
  have : Module.Finite k S.X₂.obj := Module.Finite.trans Λᵐᵒᵖ S.X₂.obj
  have : Module.Finite k S.X₃.obj := Module.Finite.trans Λᵐᵒᵖ S.X₃.obj
  let P₁ := SplitSimpleRight.rightPeirce (k := k) (M := S.X₁.obj) (D.p i)
  let P₂ := SplitSimpleRight.rightPeirce (k := k) (M := S.X₂.obj) (D.p i)
  let P₃ := SplitSimpleRight.rightPeirce (k := k) (M := S.X₃.obj) (D.p i)
  let fP : P₁ →ₗ[k] P₂ :=
    { toFun := fun ⟨x, hx⟩ => ⟨S.f.hom.hom x, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
        rw [← S.f.hom.hom.map_smul, (mem_rightPeirce_iff (D.p_idem i)).mp hx]⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add S.f.hom.hom _ _
      map_smul' := fun c ⟨x, _⟩ => by
        apply Subtype.ext; exact S.f.hom.hom.map_smul (algebraMap k Λᵐᵒᵖ c) x }
  let gP : P₂ →ₗ[k] P₃ :=
    { toFun := fun ⟨y, hy⟩ => ⟨S.g.hom.hom y, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
        rw [← S.g.hom.hom.map_smul, (mem_rightPeirce_iff (D.p_idem i)).mp hy]⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add S.g.hom.hom _ _
      map_smul' := fun c ⟨y, _⟩ => by
        apply Subtype.ext; exact S.g.hom.hom.map_smul (algebraMap k Λᵐᵒᵖ c) y }
  obtain ⟨hfi, hgs, hex⟩ := (shortExact_iff_fg S).mp hS
  have hf_inj : Function.Injective fP := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
    Subtype.ext (hfi (congrArg Subtype.val h))
  have hg_surj : Function.Surjective gP := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := hgs z
    refine ⟨⟨MulOpposite.op (D.p i) • y, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
      rw [smul_smul, ← MulOpposite.op_mul, D.p_idem i]⟩, ?_⟩
    apply Subtype.ext
    change S.g.hom.hom (MulOpposite.op (D.p i) • y) = z
    rw [S.g.hom.hom.map_smul, hy, (mem_rightPeirce_iff (D.p_idem i)).mp hz]
  have hker_eq : LinearMap.ker gP = LinearMap.range fP := by
    ext ⟨y, hy⟩
    constructor
    · intro hgy
      have hgy' : S.g.hom.hom y = 0 := congrArg Subtype.val hgy
      obtain ⟨x, hx⟩ := hex y hgy'
      have hx_mem : x ∈ P₁ := (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
        apply hfi
        rw [S.f.hom.hom.map_smul, hx, (mem_rightPeirce_iff (D.p_idem i)).mp hy]
      exact ⟨⟨x, hx_mem⟩, Subtype.ext hx⟩
    · rintro ⟨⟨x, _⟩, hxy⟩
      apply Subtype.ext
      change S.g.hom.hom y = 0
      have hy' : S.f.hom.hom x = y := congrArg Subtype.val hxy
      rw [← hy']
      exact congrArg (fun h : S.X₁ ⟶ S.X₃ => h.hom.hom x) S.zero
  have hrn := LinearMap.finrank_range_add_finrank_ker gP
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hf_inj, add_comm] at hrn
  exact hrn.symm

/-- Every nonzero finite-dimensional right `Λ`-module has a simple submodule isomorphic to some
`simpleRight D i`, giving induction on `finrank k M.obj`. -/
theorem exists_shortExact_simpleRight_of_finrank_pos (D : SplitData k Λ)
    (M : RightMod Λ)
    (hpos : 0 < (letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
                 Module.finrank k M.obj)) :
    ∃ (i : Fin D.m) (Q : RightMod Λ) (S : ShortComplex (RightMod Λ)),
      S.ShortExact ∧ S.X₁ = simpleRight D i ∧ S.X₂ = M ∧ S.X₃ = Q ∧
      (letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Λᵐᵒᵖ)
       letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
       Module.finrank k Q.obj < Module.finrank k M.obj) := by
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have : IsArtinian Λᵐᵒᵖ M.obj := isArtinian_of_tower Λᵐᵒᵖ inferInstance
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
  have : Module.Finite k M.obj := Module.Finite.trans Λᵐᵒᵖ M.obj
  have hnt : Nontrivial M.obj := Module.nontrivial_of_finrank_pos hpos
  have hne : ({ N : Submodule Λᵐᵒᵖ M.obj | N ≠ ⊥ }).Nonempty := ⟨⊤, top_ne_bot⟩
  obtain ⟨L, hLne, hLmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule Λᵐᵒᵖ M.obj)) _ hne
  have hLsimple : IsSimpleModule Λᵐᵒᵖ L := by
    have : Nontrivial (Submodule Λᵐᵒᵖ L) :=
      ⟨⟨⊥, ⊤, fun h => hLne <| (Submodule.eq_bot_iff L).mpr fun x hx => by
        have hmem : (⟨x, hx⟩ : L) ∈ (⊥ : Submodule Λᵐᵒᵖ L) := by rw [h]; trivial
        exact congrArg Subtype.val ((Submodule.mem_bot Λᵐᵒᵖ).mp hmem)⟩⟩
    have : IsSimpleOrder (Submodule Λᵐᵒᵖ L) := ⟨fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        have hmap_ne : N.map L.subtype ≠ ⊥ := by
          intro hbot
          apply hN
          exact (Submodule.eq_bot_iff N).mpr fun ⟨x, hx⟩ hmem => by
            have : x ∈ N.map L.subtype := ⟨⟨x, hx⟩, hmem, rfl⟩
            rw [hbot] at this
            exact Subtype.ext ((Submodule.mem_bot Λᵐᵒᵖ).mp this)
        have hmap_le : N.map L.subtype ≤ L := by
          rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
        have hmap_eq : N.map L.subtype = L :=
          eq_of_le_of_not_lt hmap_le fun hlt => hLmin (N.map L.subtype) hmap_ne hlt
        apply Submodule.eq_top_iff'.mpr; rintro ⟨x, hx⟩
        have hx' : x ∈ N.map L.subtype := by rw [hmap_eq]; exact hx
        obtain ⟨⟨y, hy⟩, hyN, hyx⟩ := hx'
        have hEqL : (⟨y, hy⟩ : L) = ⟨x, hx⟩ := Subtype.ext hyx
        exact hEqL ▸ hyN⟩
    exact ⟨⟩
  obtain ⟨i, ⟨eL⟩⟩ := exists_iso_splitSimpleRight D L
  let Q : RightMod Λ := FGModuleCat.of Λᵐᵒᵖ (M.obj ⧸ L)
  let f : simpleRight D i ⟶ M := FGModuleCat.ofHom (L.subtype.comp eL.symm.toLinearMap)
  let g : M ⟶ Q := FGModuleCat.ofHom L.mkQ
  have hfg : f ≫ g = 0 := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    change L.mkQ (eL.symm x).1 = 0
    exact (Submodule.Quotient.mk_eq_zero L).mpr (eL.symm x).2
  let S : ShortComplex (RightMod Λ) := ShortComplex.mk f g hfg
  have hS : S.ShortExact := by
    rw [shortExact_iff_fg]
    refine ⟨Subtype.val_injective.comp eL.symm.injective, Submodule.mkQ_surjective L, fun y hy => ?_⟩
    have hyL : y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hy
    exact ⟨eL ⟨y, hyL⟩, by change (eL.symm (eL ⟨y, hyL⟩)).1 = y; rw [eL.symm_apply_apply]⟩
  have hfin : (letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Λᵐᵒᵖ)
      Module.finrank k Q.obj) < Module.finrank k M.obj := by
    let _ : Module k Q.obj := Module.compHom Q.obj (algebraMap k Λᵐᵒᵖ)
    let _ : IsScalarTower k Λᵐᵒᵖ Q.obj := isScalarTower_compHom k Λᵐᵒᵖ Q.obj
    let gK : M.obj →ₗ[k] Q.obj :=
      { toFun := L.mkQ
        map_add' := L.mkQ.map_add
        map_smul' := fun c x => L.mkQ.map_smul (algebraMap k Λᵐᵒᵖ c) x }
    have hker : LinearMap.ker gK = L.restrictScalars k := by
      ext x; exact Submodule.Quotient.mk_eq_zero L
    have hgK_surj : Function.Surjective gK := Submodule.mkQ_surjective L
    have hrn := LinearMap.finrank_range_add_finrank_ker gK
    rw [LinearMap.range_eq_top.mpr hgK_surj, finrank_top, hker] at hrn
    have hLpos : 0 < Module.finrank k (L.restrictScalars k) := by
      have : Nontrivial (L.restrictScalars k) := by
        obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
        exact ⟨⟨⟨x, hxL⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    omega
  exact ⟨i, Q, S, hS, rfl, rfl, rfl, hfin⟩

/-- Peirce dimension vector `M ↦ (dim_k (M · p_i))_i` on objects of `RightMod Λ`. -/
noncomputable def modK0ObjFun (D : SplitData k Λ) (M : RightMod Λ)
    (_ : (⊤ : ObjectProperty (RightMod Λ)) M) (i : Fin D.m) : ℤ :=
  letI : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  letI : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) : ℤ)

omit [Module.Finite k Λ] in
theorem modK0ToFun_hiso (D : SplitData k Λ) {M N : RightMod Λ} (hM : (⊤ : ObjectProperty (RightMod Λ)) M)
    (hN : (⊤ : ObjectProperty (RightMod Λ)) N) (he : Nonempty (M ≅ N)) :
    modK0ObjFun D M hM = modK0ObjFun D N hN := by
  obtain ⟨e⟩ := he
  funext i
  dsimp only [modK0ObjFun]
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  let _ : Module k N.obj := Module.compHom N.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ N.obj := isScalarTower_compHom k Λᵐᵒᵖ N.obj
  let eP : SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := N.obj) (D.p i) :=
    { toFun := fun ⟨x, hx⟩ => ⟨e.hom.hom.hom x, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
        rw [← e.hom.hom.hom.map_smul, (mem_rightPeirce_iff (D.p_idem i)).mp hx]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.inv.hom.hom y, (mem_rightPeirce_iff (D.p_idem i)).mpr <| by
        rw [← e.inv.hom.hom.map_smul, (mem_rightPeirce_iff (D.p_idem i)).mp hy]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (congrArg (fun h : M ⟶ M => h.hom.hom x) e.hom_inv_id)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (congrArg (fun h : N ⟶ N => h.hom.hom y) e.inv_hom_id)
      map_add' := fun _ _ => Subtype.ext (map_add e.hom.hom.hom _ _)
      map_smul' := fun c ⟨x, _⟩ => Subtype.ext (e.hom.hom.hom.map_smul (algebraMap k Λᵐᵒᵖ c) x) }
  exact congrArg (Nat.cast : ℕ → ℤ) eP.finrank_eq

theorem modK0ToFun_hexact (D : SplitData k Λ) (S : ShortComplex (RightMod Λ)) (hS : S.ShortExact)
    (h₁ : (⊤ : ObjectProperty (RightMod Λ)) S.X₁)
    (h₂ : (⊤ : ObjectProperty (RightMod Λ)) S.X₂)
    (h₃ : (⊤ : ObjectProperty (RightMod Λ)) S.X₃) :
    modK0ObjFun D S.X₂ h₂ = modK0ObjFun D S.X₁ h₁ + modK0ObjFun D S.X₃ h₃ := by
  funext i
  rw [Pi.add_apply]
  dsimp only [modK0ObjFun]
  have h := finrank_rightPeirce_shortExact D i S hS
  exact_mod_cast h

/-- Forward homomorphism `K₀(mod Λ) →+ (Fin D.m → ℤ)` via Peirce dimensions. -/
noncomputable def modK0ToFun (D : SplitData k Λ) :
    SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) →+ (Fin D.m → ℤ) :=
  SubcatExactK0.lift (modK0ObjFun D) (modK0ToFun_hiso D) (modK0ToFun_hexact D)

theorem modK0ToFun_of (D : SplitData k Λ) (M : RightMod Λ) (i : Fin D.m) :
    modK0ToFun D (SubcatExactK0.of M trivial) i = modK0ObjFun D M trivial i :=
  congrFun (SubcatExactK0.lift_of (modK0ObjFun D) (modK0ToFun_hiso D) (modK0ToFun_hexact D) M trivial) i

/-- Explicit isomorphism `K₀(mod Λ) ≃+ (Fin D.m → ℤ)` for a split finite-dimensional `k`-algebra
`Λ` with split Wedderburn data `D : SplitData k Λ`. -/
noncomputable def modK0Equiv (D : SplitData k Λ) :
    SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) ≃+ (Fin D.m → ℤ) := by
  let toFun := modK0ToFun D
  have hto_simple : ∀ i j : Fin D.m,
      toFun (SubcatExactK0.of (simpleRight D i) trivial) j = if i = j then 1 else 0 := by
    intro i j
    rw [show toFun = modK0ToFun D from rfl, modK0ToFun_of]
    dsimp only [modK0ObjFun]
    let _ : Module k (simpleRight D i).obj := Module.compHom _ (algebraMap k Λᵐᵒᵖ)
    let _ : IsScalarTower k Λᵐᵒᵖ (simpleRight D i).obj := isScalarTower_compHom k Λᵐᵒᵖ _
    rw [← (homIndecProjRightEquiv D j (simpleRight D i)).finrank_eq,
      finrank_hom_indecProjRight_simpleRight]
    split_ifs <;> rfl
  let invFun : (Fin D.m → ℤ) →+ SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)) :=
    { toFun := fun v => ∑ i : Fin D.m, v i • SubcatExactK0.of (simpleRight D i) trivial
      map_zero' := by simp
      map_add' := fun v w => by simp [add_zsmul, Finset.sum_add_distrib] }
  have hRight : ∀ v : Fin D.m → ℤ, toFun (invFun v) = v := by
    intro v
    funext j
    dsimp only [invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [map_zsmul, Pi.smul_apply, smul_eq_mul, hto_simple j j]; simp
    · intro i _ hij
      rw [map_zsmul, Pi.smul_apply, smul_eq_mul, hto_simple i j]; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hLeft : ∀ x : SubcatExactK0 (⊤ : ObjectProperty (RightMod Λ)), invFun (toFun x) = x := by
    have hEq : invFun.comp toFun = AddMonoidHom.id _ := by
      apply SubcatExactK0.hom_ext
      intro M _
      change invFun (toFun (SubcatExactK0.of M trivial)) = SubcatExactK0.of M trivial
      suffices hInd : ∀ n : ℕ, ∀ X : RightMod Λ,
          (letI : Module k X.obj := Module.compHom X.obj (algebraMap k Λᵐᵒᵖ)
           Module.finrank k X.obj) ≤ n →
          invFun (toFun (SubcatExactK0.of X trivial)) = SubcatExactK0.of X trivial by
        let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
        exact hInd (Module.finrank k M.obj) M le_rfl
      intro n
      induction n with
      | zero =>
        intro X hle
        let _ : Module k X.obj := Module.compHom X.obj (algebraMap k Λᵐᵒᵖ)
        let _ : IsScalarTower k Λᵐᵒᵖ X.obj := isScalarTower_compHom k Λᵐᵒᵖ X.obj
        have : Module.Finite k Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := Λ))
        have : Module.Finite k X.obj := Module.Finite.trans Λᵐᵒᵖ X.obj
        have h0 : Module.finrank k X.obj = 0 := Nat.eq_zero_of_le_zero hle
        have : Subsingleton X.obj := (Module.finrank_zero_iff (R := k)).mp h0
        have e0 : X ≅ 0 :=
          { hom := 0, inv := 0,
            hom_inv_id := by
              apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _,
            inv_hom_id := (isZero_zero _).eq_of_src _ _ }
        rw [SubcatExactK0.of_congr trivial trivial e0, SubcatExactK0.of_zero trivial,
          map_zero, map_zero]
      | succ n ih =>
        intro X hle
        let _ : Module k X.obj := Module.compHom X.obj (algebraMap k Λᵐᵒᵖ)
        by_cases hpos : 0 < Module.finrank k X.obj
        · obtain ⟨i, Q, S, hS, h1, h2, h3, hlt⟩ :=
            exists_shortExact_simpleRight_of_finrank_pos D X hpos
          have hStep : SubcatExactK0.of (𝒞 := ⊤) X trivial =
              SubcatExactK0.of (𝒞 := ⊤) (simpleRight D i) trivial +
              SubcatExactK0.of (𝒞 := ⊤) Q trivial := by
            have := SubcatExactK0.of_shortExact (𝒞 := ⊤) hS trivial trivial trivial
            rw [h1, h2, h3] at this
            exact this
          have hSimple : invFun (toFun (SubcatExactK0.of (simpleRight D i) trivial)) =
              SubcatExactK0.of (simpleRight D i) trivial := by
            have hv : toFun (SubcatExactK0.of (simpleRight D i) trivial) = Pi.single i (1 : ℤ) := by
              funext j
              rw [hto_simple i j]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij, Ne.symm hij]
            rw [hv]
            dsimp only [invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [Finset.sum_eq_single i]
            · rw [Pi.single_eq_same, one_zsmul]
            · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_zsmul]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hQ : invFun (toFun (SubcatExactK0.of Q trivial)) = SubcatExactK0.of Q trivial :=
            ih Q (by omega)
          rw [hStep, map_add, map_add, hSimple, hQ]
        · exact ih X (by omega)
    exact fun x => DFunLike.congr_fun hEq x
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      map_add' := toFun.map_add }

theorem modK0Equiv_of (D : SplitData k Λ) (M : RightMod Λ) (i : Fin D.m) :
    modK0Equiv D (SubcatExactK0.of M trivial) i =
      (Module.finrank k (indecProjRight D i ⟶ M) : ℤ) := by
  let _ : Module k M.obj := Module.compHom M.obj (algebraMap k Λᵐᵒᵖ)
  let _ : IsScalarTower k Λᵐᵒᵖ M.obj := isScalarTower_compHom k Λᵐᵒᵖ M.obj
  have h1 : modK0Equiv D (SubcatExactK0.of M trivial) i =
      (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M.obj) (D.p i)) : ℤ) :=
    modK0ToFun_of D M i
  rw [h1]
  exact congrArg (Nat.cast : ℕ → ℤ) (homIndecProjRightEquiv D i M).finrank_eq.symm

theorem modK0Equiv_symm_single (D : SplitData k Λ) (i : Fin D.m) :
    (modK0Equiv D).symm (Pi.single i (1 : ℤ)) = SubcatExactK0.of (simpleRight D i) trivial := by
  apply (modK0Equiv D).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  rw [modK0Equiv_of, finrank_hom_indecProjRight_simpleRight]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end ModK0

/-! ### 4. Krull–Schmidt basis for `PropSplitK0 (InAdd I)` and cardinality of `ind(proj Λ)` -/

section InAddSplitK0

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Module.Finite k Λ]

/-- Helper: `InAdd I X` is equivalent to `TauCeti.additiveClosure I X` in `RightMod Λ`. -/
theorem inAdd_iff_additiveClosure (I X : RightMod Λ) :
    InAdd I X ↔ TauCeti.additiveClosure I X := by
  have hPowIso : ∀ n : ℕ, Nonempty (finPower I n ≅ ⨁ fun _ : Fin n => I) := by
    intro n
    induction n with
    | zero =>
      exact ⟨(isZero_zero _).iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩
    | succ n ih =>
      obtain ⟨eN⟩ := ih
      let step : (⨁ fun _ : Fin n => I) ⊞ I ≅ ⨁ fun _ : Fin (n + 1) => I :=
        { hom := biprod.desc
            (biproduct.desc fun i : Fin n => biproduct.ι (fun _ : Fin (n + 1) => I) i.castSucc)
            (biproduct.ι (fun _ : Fin (n + 1) => I) (Fin.last n))
          inv := biproduct.desc
            (Fin.lastCases biprod.inr fun i => biproduct.ι (fun _ : Fin n => I) i ≫ biprod.inl)
          hom_inv_id := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc]
              apply biproduct.hom_ext'; intro i
              rw [biproduct.ι_desc_assoc, biproduct.ι_desc, Fin.lastCases_castSucc, Category.comp_id]
            · rw [biprod.inr_desc_assoc, biproduct.ι_desc, Fin.lastCases_last, Category.comp_id]
          inv_hom_id := by
            apply biproduct.hom_ext'; intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · rw [biproduct.ι_desc_assoc, Fin.lastCases_last, biprod.inr_desc, Category.comp_id]
            · rw [biproduct.ι_desc_assoc, Fin.lastCases_castSucc, Category.assoc,
                biprod.inl_desc, biproduct.ι_desc, Category.comp_id] }
      exact ⟨biprod.mapIso eN (Iso.refl I) ≪≫ step⟩
  rw [TauCeti.additiveClosure_iff]
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    obtain ⟨eN⟩ := hPowIso n
    exact ⟨n, ⟨r.trans eN.retract⟩⟩
  · rintro ⟨n, ⟨r⟩⟩
    obtain ⟨eN⟩ := hPowIso n
    exact ⟨n, ⟨r.trans eN.symm.retract⟩⟩

/-- Closure properties of `InAdd I`: replete, contains zero, closed under biproducts and retracts. -/
theorem inAdd_closedUnderIso (I : RightMod Λ) : (InAdd I).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨n, ⟨r⟩⟩ => ⟨n, ⟨e.symm.retract.trans r⟩⟩⟩

theorem inAdd_zero (I : RightMod Λ) : InAdd I 0 :=
  ⟨0, ⟨Retract.refl 0⟩⟩

theorem inAdd_biprod (I : RightMod Λ) {X Y : RightMod Λ} (hX : InAdd I X) (hY : InAdd I Y) :
    InAdd I (X ⊞ Y) := by
  have hAdd : ∀ a b : ℕ, Nonempty (finPower I a ⊞ finPower I b ≅ finPower I (a + b)) := by
    intro a b
    induction b with
    | zero =>
      exact ⟨{
        hom := biprod.fst
        inv := biprod.inl
        hom_inv_id := by
          apply biprod.hom_ext'
          · simp
          · exact (isZero_zero _).eq_of_src _ _
        inv_hom_id := by simp }⟩
    | succ b ih =>
      obtain ⟨eAB⟩ := ih
      exact ⟨(biprod.associator (finPower I a) (finPower I b) I).symm ≪≫
        biprod.mapIso eAB (Iso.refl I)⟩
  obtain ⟨n₁, ⟨r₁⟩⟩ := hX
  obtain ⟨n₂, ⟨r₂⟩⟩ := hY
  obtain ⟨e12⟩ := hAdd n₁ n₂
  refine ⟨n₁ + n₂, ⟨{
    i := biprod.map r₁.i r₂.i ≫ e12.hom
    r := e12.inv ≫ biprod.map r₁.r r₂.r
    retract := by
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      apply biprod.hom_ext' <;> simp }⟩⟩

theorem inAdd_retract (I : RightMod Λ) {X Y : RightMod Λ} (r : Retract X Y) (hY : InAdd I Y) :
    InAdd I X := by
  obtain ⟨n, ⟨r'⟩⟩ := hY
  exact ⟨n, ⟨r.trans r'⟩⟩

theorem inAdd_self (I : RightMod Λ) : InAdd I I := by
  rw [inAdd_iff_additiveClosure]
  exact TauCeti.additiveClosure_self I

/-- Krull–Schmidt basis package for `InAdd I` and `PropSplitK0 (InAdd I)`. -/
structure InAddSplitK0Data (I : RightMod Λ) [IsNoetherianRing Λᵐᵒᵖ] where
  finInd : Finite (SubcatIndClasses (InAdd I))
  rank : ℕ
  rank_eq : rank = Nat.card (SubcatIndClasses (InAdd I))
  rep : Fin rank → RightMod Λ
  rep_mem : ∀ j, InAdd I (rep j)
  rep_ind : ∀ j, Statement.IsIndecomposable (rep j)
  rep_not_iso : ∀ {i j}, i ≠ j → IsEmpty (rep i ≅ rep j)
  exists_rep : ∀ X : RightMod Λ, InAdd I X → Statement.IsIndecomposable X →
    ∃ j, Nonempty (X ≅ rep j)
  equiv : PropSplitK0 (InAdd I) ≃+ (Fin rank → ℤ)
  equiv_of_rep : ∀ j, equiv (PropSplitK0.of (rep j) (rep_mem j)) = Pi.single j 1
  equiv_symm_single : ∀ j, equiv.symm (Pi.single j 1) = PropSplitK0.of (rep j) (rep_mem j)
  equiv_of_biproduct : ∀ {n : ℕ} (L : Fin n → Fin rank) (M : RightMod Λ) (hM : InAdd I M),
    Nonempty (M ≅ ⨁ fun a => rep (L a)) →
    ∀ j, equiv (PropSplitK0.of M hM) j = ((Finset.univ.filter fun a => L a = j).card : ℤ)

/-- Construct the Krull–Schmidt basis and `PropSplitK0 (InAdd I) ≃+ (Fin r → ℤ)` for any
`I : RightMod Λ`. -/
noncomputable def buildInAddSplitK0Data (I : RightMod Λ) :
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    InAddSplitK0Data I := by
  letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  haveI : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have hI_dec := FGModuleCat.exists_indecomposable_iso_biproduct I
  let m : ℕ := hI_dec.choose
  let Qs : Fin m → RightMod Λ := hI_dec.choose_spec.choose
  have hQs_ind : ∀ a, Indecomposable (Qs a).obj := hI_dec.choose_spec.choose_spec.1
  have heI : Nonempty (I ≅ ⨁ Qs) := hI_dec.choose_spec.choose_spec.2
  have hQs_loc : ∀ a : Fin m, IsLocalRing (End (Qs a)) := fun a =>
    FGModuleCat.isLocalRing_end_of_indecomposable (hQs_ind a)
  have hInd_in_Qs : ∀ X : RightMod Λ, InAdd I X → Statement.IsIndecomposable X →
      ∃ a : Fin m, Nonempty (X ≅ Qs a) := by
    intro X hX hXind
    have hXind' : Indecomposable X := (isIndecomposable_iff_indecomposable X).mp hXind
    have hXind_obj : Indecomposable X.obj := (FGModuleCat.indecomposable_obj_iff X).mpr hXind'
    have : IsLocalRing (End X) := FGModuleCat.isLocalRing_end_of_indecomposable hXind_obj
    rw [inAdd_iff_additiveClosure] at hX
    have hX' : TauCeti.additiveClosure (⨁ Qs) X := by
      have hr : Nonempty (Retract X I) := TauCeti.additiveClosure_iff_nonempty_retract.mp hX
      obtain ⟨r⟩ := hr
      obtain ⟨eI⟩ := heI
      exact TauCeti.additiveClosure_iff_nonempty_retract.mpr ⟨r.trans eI.retract⟩
    exact (TauCeti.additiveClosure_biproduct_iff_exists_iso Qs hQs_loc).mp hX'
  have hFin : Finite (SubcatIndClasses (InAdd I)) := by
    let f : Fin m → IsoClass (RightMod Λ) := fun a => isoClassOf (Qs a)
    have hSub : Set.range (Subtype.val : SubcatIndClasses (InAdd I) → IsoClass (RightMod Λ)) ⊆
        Set.range f := by
      rintro _ ⟨⟨c, X, rfl, hX, hXind⟩, rfl⟩
      obtain ⟨a, ⟨eXa⟩⟩ := hInd_in_Qs X hX hXind
      exact ⟨a, (isoClassOf_eq_of_iso eXa).symm⟩
    have hFinRange : (Set.range (Subtype.val : SubcatIndClasses (InAdd I) → IsoClass (RightMod Λ))).Finite :=
      (Set.finite_range f).subset hSub
    exact @Finite.of_injective_finite_range _ _ Subtype.val Subtype.val_injective hFinRange.to_subtype
  let r : ℕ := Nat.card (SubcatIndClasses (InAdd I))
  haveI : Finite (SubcatIndClasses (InAdd I)) := hFin
  let enum : Fin r ≃ SubcatIndClasses (InAdd I) := (Finite.equivFinOfCardEq rfl).symm
  let rep : Fin r → RightMod Λ := fun j => (enum j).2.choose
  have hrep_cls : ∀ j, (enum j).1 = isoClassOf (rep j) := fun j => (enum j).2.choose_spec.1
  have hrep_mem : ∀ j, InAdd I (rep j) := fun j => (enum j).2.choose_spec.2.1
  have hrep_ind : ∀ j, Statement.IsIndecomposable (rep j) := fun j => (enum j).2.choose_spec.2.2
  have hrep_loc : ∀ j, IsLocalRing (End (rep j)) := fun j =>
    FGModuleCat.isLocalRing_end_of_indecomposable
      ((FGModuleCat.indecomposable_obj_iff (rep j)).mpr
        ((isIndecomposable_iff_indecomposable (rep j)).mp (hrep_ind j)))
  have hrep_not_iso : ∀ {i j : Fin r}, i ≠ j → IsEmpty (rep i ≅ rep j) := by
    intro i j hij
    refine ⟨fun e => hij (enum.injective (Subtype.ext ?_))⟩
    rw [hrep_cls i, hrep_cls j]
    exact isoClassOf_eq_of_iso e
  have hexists_rep : ∀ X : RightMod Λ, InAdd I X → Statement.IsIndecomposable X →
      ∃ j : Fin r, Nonempty (X ≅ rep j) := by
    intro X hX hXind
    let c : SubcatIndClasses (InAdd I) := ⟨isoClassOf X, ⟨X, rfl, hX, hXind⟩⟩
    let j : Fin r := enum.symm c
    have hc : isoClassOf X = isoClassOf (rep j) := by
      have h1 : enum j = c := enum.apply_symm_apply c
      rw [← hrep_cls j, h1]
    exact ⟨j, iso_of_isoClassOf_eq hc⟩
  have hDecomp : ∀ M : RightMod Λ, InAdd I M →
      ∃ (n : ℕ) (L : Fin n → Fin r), Nonempty (M ≅ ⨁ fun a => rep (L a)) := by
    intro M hM
    obtain ⟨n, Ms, hMs_ind, ⟨eM⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct M
    have hMs_rep : ∀ a : Fin n, ∃ j : Fin r, Nonempty (Ms a ≅ rep j) := fun a => by
      have hRet : Retract (Ms a) M :=
        { i := biproduct.ι Ms a ≫ eM.inv, r := eM.hom ≫ biproduct.π Ms a, retract := by simp }
      have hMa_mem : InAdd I (Ms a) := inAdd_retract I hRet hM
      have hMa_ind : Statement.IsIndecomposable (Ms a) :=
        (isIndecomposable_iff_indecomposable (Ms a)).mpr ((FGModuleCat.indecomposable_obj_iff _).mp (hMs_ind a))
      exact hexists_rep (Ms a) hMa_mem hMa_ind
    let L : Fin n → Fin r := fun a => (hMs_rep a).choose
    let eA (a : Fin n) : Ms a ≅ rep (L a) := Classical.choice (hMs_rep a).choose_spec
    exact ⟨n, L, ⟨eM ≪≫ biproduct.mapIso eA⟩⟩
  have hMultUniq : ∀ {n₁ n₂ : ℕ} (L₁ : Fin n₁ → Fin r) (L₂ : Fin n₂ → Fin r),
      Nonempty ((⨁ fun a => rep (L₁ a)) ≅ (⨁ fun b => rep (L₂ b))) →
      ∀ j : Fin r, (Finset.univ.filter fun a => L₁ a = j).card =
        (Finset.univ.filter fun b => L₂ b = j).card := by
    intro n₁ n₂ L₁ L₂ ⟨e⟩ j
    obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing
      (fun a => rep (L₁ a)) (fun b => rep (L₂ b)) (fun a => hrep_loc (L₁ a)) (fun b => hrep_loc (L₂ b)) e
    have hL : ∀ a, L₁ a = L₂ (σ a) := fun a => by
      by_contra hne
      exact (hrep_not_iso hne).false (Classical.choice (hσ a))
    refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, (hL a).symm.trans ha.2⟩
    · intro a₁ _ a₂ _ h; exact σ.injective h
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hL (σ.symm b)).trans (by rw [σ.apply_symm_apply]; exact hb.2)⟩
  let multFun (M : RightMod Λ) (hM : InAdd I M) (j : Fin r) : ℤ :=
    let n := (hDecomp M hM).choose
    let L := (hDecomp M hM).choose_spec.choose
    ((Finset.univ.filter fun a : Fin n => L a = j).card : ℤ)
  have hMult_eq : ∀ {n : ℕ} (L : Fin n → Fin r) (M : RightMod Λ) (hM : InAdd I M),
      Nonempty (M ≅ ⨁ fun a => rep (L a)) →
      ∀ j, multFun M hM j = ((Finset.univ.filter fun a => L a = j).card : ℤ) := by
    intro n L M hM ⟨eML⟩ j
    dsimp only [multFun]
    obtain ⟨eM0⟩ := (hDecomp M hM).choose_spec.choose_spec
    exact congrArg (Nat.cast : ℕ → ℤ) (hMultUniq _ L ⟨eM0.symm ≪≫ eML⟩ j)
  have hMult_iso : ∀ {M₁ M₂ : RightMod Λ} (h₁ : InAdd I M₁) (h₂ : InAdd I M₂),
      Nonempty (M₁ ≅ M₂) → multFun M₁ h₁ = multFun M₂ h₂ := by
    intro M₁ M₂ h₁ h₂ ⟨e⟩
    funext j
    obtain ⟨n, L, ⟨e2⟩⟩ := hDecomp M₂ h₂
    rw [hMult_eq L M₁ h₁ ⟨e ≪≫ e2⟩ j, hMult_eq L M₂ h₂ ⟨e2⟩ j]
  have hMult_bip : ∀ (M₁ M₂ : RightMod Λ) (h₁ : InAdd I M₁) (h₂ : InAdd I M₂)
      (h₁₂ : InAdd I (M₁ ⊞ M₂)),
      multFun (M₁ ⊞ M₂) h₁₂ = multFun M₁ h₁ + multFun M₂ h₂ := by
    intro M₁ M₂ h₁ h₂ h₁₂
    obtain ⟨n₁, L₁, ⟨e₁⟩⟩ := hDecomp M₁ h₁
    obtain ⟨n₂, L₂, ⟨e₂⟩⟩ := hDecomp M₂ h₂
    let L : Fin (n₁ + n₂) → Fin r := Fin.append L₁ L₂
    have hL_left (a : Fin n₁) : rep (L₁ a) = rep (L (Fin.castAdd n₂ a)) :=
      congrArg rep (Fin.append_left L₁ L₂ a).symm
    have hL_right (b : Fin n₂) : rep (L₂ b) = rep (L (Fin.natAdd n₁ b)) :=
      congrArg rep (Fin.append_right L₁ L₂ b).symm
    let eSum : (⨁ fun a => rep (L₁ a)) ⊞ (⨁ fun b => rep (L₂ b)) ≅ ⨁ fun c => rep (L c) :=
      { hom := biprod.desc
          (biproduct.desc fun a => eqToHom (hL_left a) ≫ biproduct.ι (fun c => rep (L c)) (Fin.castAdd n₂ a))
          (biproduct.desc fun b => eqToHom (hL_right b) ≫ biproduct.ι (fun c => rep (L c)) (Fin.natAdd n₁ b))
        inv := biproduct.desc fun c =>
          Fin.addCases (motive := fun c => rep (L c) ⟶ (⨁ fun a => rep (L₁ a)) ⊞ (⨁ fun b => rep (L₂ b)))
            (fun a => eqToHom (hL_left a).symm ≫ biproduct.ι (fun a => rep (L₁ a)) a ≫ biprod.inl)
            (fun b => eqToHom (hL_right b).symm ≫ biproduct.ι (fun b => rep (L₂ b)) b ≫ biprod.inr) c
        hom_inv_id := by
          apply biprod.hom_ext'
          · rw [biprod.inl_desc_assoc]
            apply biproduct.hom_ext'; intro a
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc]
            erw [Fin.addCases_left]
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
          · rw [biprod.inr_desc_assoc]
            apply biproduct.hom_ext'; intro b
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc]
            erw [Fin.addCases_right]
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
        inv_hom_id := by
          apply biproduct.hom_ext'; intro c
          rw [biproduct.ι_desc_assoc]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) c
          · erw [Fin.addCases_left]
            rw [Category.assoc, Category.assoc, biprod.inl_desc, biproduct.ι_desc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
          · erw [Fin.addCases_right]
            rw [Category.assoc, Category.assoc, biprod.inr_desc, biproduct.ι_desc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] }
    funext j
    rw [hMult_eq L (M₁ ⊞ M₂) h₁₂ ⟨biprod.mapIso e₁ e₂ ≪≫ eSum⟩ j,
      Pi.add_apply, hMult_eq L₁ M₁ h₁ ⟨e₁⟩ j, hMult_eq L₂ M₂ h₂ ⟨e₂⟩ j]
    norm_cast
    let s₁ := Finset.univ.filter fun a : Fin n₁ => L₁ a = j
    let s₂ := Finset.univ.filter fun b : Fin n₂ => L₂ b = j
    let s := Finset.univ.filter fun c : Fin (n₁ + n₂) => L c = j
    have hcard : s.card = s₁.card + s₂.card := by
      have hbij : s.card = (s₁.disjSum s₂).card := by
        refine Finset.card_bij (fun c _ => Fin.addCases Sum.inl Sum.inr c) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc
          refine Fin.addCases (fun a ha => ?_) (fun b hb => ?_) c hc.2
          · simp only [Fin.addCases_left, Finset.mem_disjSum, s₁, Finset.mem_filter, Finset.mem_univ,
              true_and]
            simpa [L] using ha
          · simp only [Fin.addCases_right, Finset.mem_disjSum, s₂, Finset.mem_filter, Finset.mem_univ,
              true_and]
            simpa [L] using hb
        · intro c₁ _ c₂ _ h
          refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) c₁ h
            <;> refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) c₂
          · intro h12; rw [Fin.addCases_left, Fin.addCases_left] at h12
            exact congrArg (Fin.castAdd n₂) (Sum.inl.inj h12)
          · intro h12; rw [Fin.addCases_left, Fin.addCases_right] at h12; cases h12
          · intro h12; rw [Fin.addCases_right, Fin.addCases_left] at h12; cases h12
          · intro h12; rw [Fin.addCases_right, Fin.addCases_right] at h12
            exact congrArg (Fin.natAdd n₁) (Sum.inr.inj h12)
        · intro x hx
          rcases x with a | b
          · have ha : a ∈ s₁ := Finset.inl_mem_disjSum.mp hx
            exact ⟨Fin.castAdd n₂ a,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [L]; rw [Fin.append_left]; exact (Finset.mem_filter.mp ha).2⟩,
              Fin.addCases_left a⟩
          · have hb : b ∈ s₂ := Finset.inr_mem_disjSum.mp hx
            exact ⟨Fin.natAdd n₁ b,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [L]; rw [Fin.append_right]; exact (Finset.mem_filter.mp hb).2⟩,
              Fin.addCases_right b⟩
      rw [hbij, Finset.card_disjSum]
    exact hcard
  let toFun : PropSplitK0 (InAdd I) →+ (Fin r → ℤ) :=
    PropSplitK0.lift multFun hMult_iso hMult_bip
  let invFun : (Fin r → ℤ) →+ PropSplitK0 (InAdd I) :=
    { toFun := fun v => ∑ j : Fin r, v j • PropSplitK0.of (rep j) (hrep_mem j)
      map_zero' := by simp
      map_add' := fun v w => by simp [add_zsmul, Finset.sum_add_distrib] }
  have hto_rep : ∀ j : Fin r, toFun (PropSplitK0.of (rep j) (hrep_mem j)) = Pi.single j 1 := by
    intro j
    rw [PropSplitK0.lift_of]
    have e1 : rep j ≅ ⨁ fun _ : Fin 1 => rep j :=
      { hom := biproduct.ι (fun _ : Fin 1 => rep j) 0
        inv := biproduct.π (fun _ : Fin 1 => rep j) 0
        hom_inv_id := by simp
        inv_hom_id := by
          apply biproduct.hom_ext'; intro a
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha; simp }
    funext j'
    rw [hMult_eq (fun _ : Fin 1 => j) (rep j) (hrep_mem j) ⟨e1⟩ j']
    by_cases hjj : j' = j
    · subst hjj; rw [Pi.single_eq_same]; simp
    · rw [Pi.single_eq_of_ne hjj]; simp [Ne.symm hjj]
  have hRight : ∀ v : Fin r → ℤ, toFun (invFun v) = v := by
    intro v
    funext j'
    dsimp only [invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j']
    · rw [map_zsmul, hto_rep, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hjj'
      rw [map_zsmul, hto_rep, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hjj'), smul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j') hj'
  have hLeft : ∀ x : PropSplitK0 (InAdd I), invFun (toFun x) = x := by
    have hEq : invFun.comp toFun = AddMonoidHom.id _ := by
      apply PropSplitK0.hom_ext
      intro M hM
      change invFun (toFun (PropSplitK0.of M hM)) = PropSplitK0.of M hM
      obtain ⟨n, L, ⟨eM⟩⟩ := hDecomp M hM
      have hBipK0 : ∀ (m' : ℕ) (L' : Fin m' → Fin r) (hB : InAdd I (⨁ fun a => rep (L' a))),
          PropSplitK0.of (⨁ fun a => rep (L' a)) hB =
            ∑ a : Fin m', PropSplitK0.of (rep (L' a)) (hrep_mem (L' a)) := by
        intro m'
        induction m' with
        | zero =>
          intro L' hB
          have e0 : (⨁ fun a : Fin 0 => rep (L' a)) ≅ 0 :=
            (TauCeti.isZero_biproduct_of_isEmpty _).iso (isZero_zero _)
          rw [Finset.univ_eq_empty, Finset.sum_empty,
            PropSplitK0.of_congr hB (inAdd_zero I) e0,
            PropSplitK0.of_zero (inAdd_zero I) (inAdd_closedUnderIso I)]
        | succ m' ih =>
          intro L' hB
          let Linit : Fin m' → Fin r := fun a => L' a.castSucc
          have hInit : InAdd I (⨁ fun a => rep (Linit a)) := by
            rw [inAdd_iff_additiveClosure]
            exact (TauCeti.additiveClosure I).prop_of_isLimit (biproduct.isLimit _)
              (fun ⟨a⟩ => (inAdd_iff_additiveClosure I _).mp (hrep_mem (Linit a)))
          let eSplit : (⨁ fun a => rep (L' a)) ≅
              (⨁ fun a => rep (Linit a)) ⊞ rep (L' (Fin.last m')) :=
            { hom := biproduct.desc
                (Fin.lastCases (motive := fun c => rep (L' c) ⟶ (⨁ fun a => rep (Linit a)) ⊞ rep (L' (Fin.last m')))
                  biprod.inr fun a => biproduct.ι (fun a => rep (Linit a)) a ≫ biprod.inl)
              inv := biprod.desc
                (biproduct.desc fun a => biproduct.ι (fun c => rep (L' c)) a.castSucc)
                (biproduct.ι (fun c => rep (L' c)) (Fin.last m'))
              hom_inv_id := by
                apply biproduct.hom_ext'; intro c
                rw [biproduct.ι_desc_assoc]
                refine Fin.lastCases ?_ (fun a => ?_) c
                · rw [Fin.lastCases_last, biprod.inr_desc, Category.comp_id]
                · rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, biproduct.ι_desc,
                    Category.comp_id]
              inv_hom_id := by
                apply biprod.hom_ext'
                · rw [biprod.inl_desc_assoc]
                  apply biproduct.hom_ext'; intro a
                  rw [biproduct.ι_desc_assoc, biproduct.ι_desc, Fin.lastCases_castSucc, Category.comp_id]
                · rw [biprod.inr_desc_assoc, biproduct.ι_desc, Fin.lastCases_last, Category.comp_id] }
          have hB' : InAdd I ((⨁ fun a => rep (Linit a)) ⊞ rep (L' (Fin.last m'))) :=
            inAdd_biprod I hInit (hrep_mem (L' (Fin.last m')))
          rw [PropSplitK0.of_congr hB hB' eSplit, PropSplitK0.of_biprod hInit (hrep_mem _) hB',
            ih Linit hInit, Fin.sum_univ_castSucc]
      have hB : InAdd I (⨁ fun a => rep (L a)) := (inAdd_closedUnderIso I).of_iso eM hM
      rw [PropSplitK0.of_congr hM hB eM, hBipK0 n L hB, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [hto_rep (L a)]
      dsimp only [invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single (L a)]
      · rw [Pi.single_eq_same, one_zsmul]
      · intro j _ hne; rw [Pi.single_eq_of_ne hne, zero_zsmul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact fun x => DFunLike.congr_fun hEq x
  let eqv : PropSplitK0 (InAdd I) ≃+ (Fin r → ℤ) :=
    { toFun := toFun, invFun := invFun, left_inv := hLeft, right_inv := hRight,
      map_add' := toFun.map_add }
  exact
    { finInd := hFin
      rank := r
      rank_eq := rfl
      rep := rep
      rep_mem := hrep_mem
      rep_ind := hrep_ind
      rep_not_iso := hrep_not_iso
      exists_rep := hexists_rep
      equiv := eqv
      equiv_of_rep := hto_rep
      equiv_symm_single := fun j => by
        apply eqv.injective
        rw [AddEquiv.apply_symm_apply]
        exact (hto_rep j).symm
      equiv_of_biproduct := fun L M hM hIso j =>
        (congrFun (PropSplitK0.lift_of multFun hMult_iso hMult_bip M hM) j).trans
          (hMult_eq L M hM hIso j) }

/-- For a split finite-dimensional `k`-algebra `Λ` with `D : SplitData k Λ`, the indecomposable
projective right `Λ`-modules are in bijection with `Fin D.m`. -/
theorem nat_card_subcatIndClasses_isRightProj (D : SplitData k Λ) :
    letI := IsNoetherianRing.of_finite k Λᵐᵒᵖ
    Finite (SubcatIndClasses (isRightProj Λ)) ∧
    Nat.card (SubcatIndClasses (isRightProj Λ)) = D.m := by
  let _ := IsNoetherianRing.of_finite k Λᵐᵒᵖ
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  have hZeroOfHomZero : ∀ (P : RightMod Λ),
      (∀ j : Fin D.m, Module.finrank k (P ⟶ simpleRight D j) = 0) → IsZero P := by
    intro P hP
    by_contra hnz
    have hnt : Nontrivial P.obj := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnz ((IsZero.iff_id_eq_zero P).mpr (by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _))
    have hntTop : Nontrivial (topObj P).obj := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have htop_eq : moduleRad P = ⊤ := by
        apply Submodule.eq_top_iff'.mpr; intro x
        have hx : (moduleRad P).mkQ x = 0 := @Subsingleton.elim _ hsub _ _
        exact (Submodule.Quotient.mk_eq_zero _).mp hx
      have hPowTop : ∀ n : ℕ, ((Ring.jacobson Λᵐᵒᵖ) ^ n) • (⊤ : Submodule Λᵐᵒᵖ P.obj) = ⊤ := by
        intro n
        induction n with
        | zero =>
          apply Submodule.eq_top_iff'.mpr; intro x
          have h1 : (1 : Λᵐᵒᵖ) ∈ (Ring.jacobson Λᵐᵒᵖ) ^ 0 := by
            rw [Submodule.pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl
          simpa using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := x))
        | succ n ih =>
          have hp : (Ring.jacobson Λᵐᵒᵖ) ^ (n + 1) = (Ring.jacobson Λᵐᵒᵖ) ^ n * Ring.jacobson Λᵐᵒᵖ :=
            Submodule.pow_succ (Ring.jacobson Λᵐᵒᵖ)
          have htop' : Ring.jacobson Λᵐᵒᵖ • (⊤ : Submodule Λᵐᵒᵖ P.obj) = ⊤ := htop_eq
          rw [hp, Submodule.mul_smul, htop', ih]
      have hP0 : (⊤ : Submodule Λᵐᵒᵖ P.obj) = ⊥ := by
        have h := hPowTop (loewyLength Λᵐᵒᵖ)
        rw [jacobson_pow_loewyLength_eq_zero Λᵐᵒᵖ, Ideal.zero_eq_bot, Submodule.bot_smul] at h
        exact h.symm
      obtain ⟨x, hx⟩ := exists_ne (0 : P.obj)
      have hxbot : x ∈ (⊥ : Submodule Λᵐᵒᵖ P.obj) := by rw [← hP0]; trivial
      exact hx ((Submodule.mem_bot Λᵐᵒᵖ).mp hxbot)
    have hneProp : ({ N : Submodule Λᵐᵒᵖ (topObj P).obj | N ≠ ⊤ }).Nonempty := ⟨⊥, bot_ne_top⟩
    obtain ⟨M, hMne, hMmax⟩ := WellFounded.has_min
      (wellFounded_gt (α := Submodule Λᵐᵒᵖ (topObj P).obj)) _ hneProp
    have hMsimple : IsSimpleModule Λᵐᵒᵖ ((topObj P).obj ⧸ M) := by
      have : Nontrivial (Submodule Λᵐᵒᵖ ((topObj P).obj ⧸ M)) :=
        ⟨⟨⊥, ⊤, fun h => hMne <| Submodule.eq_top_iff'.mpr fun x => by
          have hx : M.mkQ x ∈ (⊥ : Submodule Λᵐᵒᵖ ((topObj P).obj ⧸ M)) := by rw [h]; trivial
          exact (Submodule.Quotient.mk_eq_zero M).mp ((Submodule.mem_bot Λᵐᵒᵖ).mp hx)⟩⟩
      have : IsSimpleOrder (Submodule Λᵐᵒᵖ ((topObj P).obj ⧸ M)) := ⟨fun N => by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          let K : Submodule Λᵐᵒᵖ (topObj P).obj := N.comap M.mkQ
          have hMK : M < K := by
            refine lt_of_le_of_ne (fun x hx => by
              change M.mkQ x ∈ N
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hx]; exact N.zero_mem) ?_
            intro hEq
            apply hN
            apply (Submodule.eq_bot_iff N).mpr; intro y hy
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M y
            have hxM : x ∈ M := hEq ▸ hy
            exact (Submodule.Quotient.mk_eq_zero M).mpr hxM
          have hKtop : K = ⊤ := by_contra fun hK => hMmax K hK hMK
          apply Submodule.eq_top_iff'.mpr; intro y
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M y
          have hxK : x ∈ K := by rw [hKtop]; trivial
          exact hxK⟩
      exact ⟨⟩
    obtain ⟨j, ⟨eS⟩⟩ := exists_iso_splitSimpleRight D ((topObj P).obj ⧸ M)
    let φ : P ⟶ simpleRight D j := topProj P ≫ FGModuleCat.ofHom (eS.toLinearMap.comp M.mkQ)
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have : Nontrivial (simpleRight D j).obj := IsSimpleModule.nontrivial Λᵐᵒᵖ (simpleRight D j).obj
      obtain ⟨y, hy⟩ := exists_ne (0 : (simpleRight D j).obj)
      obtain ⟨q, hq⟩ := Submodule.mkQ_surjective M (eS.symm y)
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (moduleRad P) q
      have hφx : φ.hom.hom x = y := by
        change eS (M.mkQ ((moduleRad P).mkQ x)) = y
        rw [hx, hq, eS.apply_symm_apply]
      have hφx0 : φ.hom.hom x = 0 := congrArg (fun f : P ⟶ simpleRight D j => f.hom.hom x) h0
      exact hy (hφx.symm.trans hφx0)
    have : Subsingleton (P ⟶ simpleRight D j) := (Module.finrank_zero_iff (R := k)).mp (hP j)
    exact hφ_ne (Subsingleton.elim φ 0)
  have hP_ind : ∀ i : Fin D.m, Statement.IsIndecomposable (indecProjRight D i) := by
    intro i
    have hsum : ∀ (X : RightMod Λ),
        (∀ A B : RightMod Λ, Nonempty (X ≅ A ⊞ B) →
          ∑ j : Fin D.m, Module.finrank k (X ⟶ simpleRight D j) =
            (∑ j : Fin D.m, Module.finrank k (A ⟶ simpleRight D j)) +
            (∑ j : Fin D.m, Module.finrank k (B ⟶ simpleRight D j))) := by
      intro X A B ⟨e⟩
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      let eHom : (X ⟶ simpleRight D j) ≃ₗ[k] (A ⟶ simpleRight D j) × (B ⟶ simpleRight D j) :=
        { toFun := fun f => (biprod.inl ≫ e.inv ≫ f, biprod.inr ≫ e.inv ≫ f)
          invFun := fun p => e.hom ≫ biprod.desc p.1 p.2
          left_inv := fun f => by
            rw [← Iso.eq_inv_comp]
            apply biprod.hom_ext' <;> simp
          right_inv := fun ⟨f₁, f₂⟩ => by
            ext <;> simp [Iso.inv_hom_id_assoc]
          map_add' := fun f g => by ext <;> simp [Preadditive.comp_add]
          map_smul' := fun c f => by ext <;> simp [Linear.comp_smul] }
      rw [eHom.finrank_eq, Module.finrank_prod]
    have hPi_sum : ∑ j : Fin D.m, Module.finrank k (indecProjRight D i ⟶ simpleRight D j) = 1 := by
      rw [Finset.sum_eq_single i]
      · rw [finrank_hom_indecProjRight_simpleRight]; simp
      · intro j _ hji; rw [finrank_hom_indecProjRight_simpleRight]; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    constructor
    · intro h0
      have h0' : ∀ j, Module.finrank k (indecProjRight D i ⟶ simpleRight D j) = 0 := fun j => by
        have : Subsingleton (indecProjRight D i ⟶ simpleRight D j) :=
          ⟨fun f g => h0.eq_of_src f g⟩
        exact Module.finrank_zero_of_subsingleton
      simp [h0'] at hPi_sum
    · intro A B hAB
      have h := hsum (indecProjRight D i) A B hAB
      rw [hPi_sum] at h
      have hOr : (∑ j : Fin D.m, Module.finrank k (A ⟶ simpleRight D j)) = 0 ∨
          (∑ j : Fin D.m, Module.finrank k (B ⟶ simpleRight D j)) = 0 := by omega
      rcases hOr with hA | hB
      · left; exact hZeroOfHomZero A fun j => (Finset.sum_eq_zero_iff.mp hA) j (Finset.mem_univ j)
      · right; exact hZeroOfHomZero B fun j => (Finset.sum_eq_zero_iff.mp hB) j (Finset.mem_univ j)
  have hP_not_iso : ∀ {i j : Fin D.m}, i ≠ j → IsEmpty (indecProjRight D i ≅ indecProjRight D j) := by
    intro i j hij
    refine ⟨fun e => ?_⟩
    let eHom : (indecProjRight D i ⟶ simpleRight D i) ≃ₗ[k]
        (indecProjRight D j ⟶ simpleRight D i) :=
      { toFun := fun f => e.inv ≫ f
        invFun := fun g => e.hom ≫ g
        left_inv := fun f => by simp
        right_inv := fun g => by simp
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    have hfin := eHom.finrank_eq
    rw [finrank_hom_indecProjRight_simpleRight, finrank_hom_indecProjRight_simpleRight] at hfin
    simp [hij] at hfin
  have hP_surj : ∀ Q : RightMod Λ, isRightProj Λ Q → Statement.IsIndecomposable Q →
      ∃ i : Fin D.m, Nonempty (Q ≅ indecProjRight D i) := by
    intro Q hQproj hQind
    have : Projective Q := hQproj
    have : Module.Projective Λᵐᵒᵖ Q.obj := module_projective_of_fgModuleCat_projective Q hQproj
    obtain ⟨n, f, ⟨eQ⟩⟩ := D.op.exists_iso_pi_indecLeftProj Q.obj
    let Fs : Fin n → RightMod Λ := fun a => indecProjRight D (f a)
    let ePi : FGModuleCat.of Λᵐᵒᵖ (∀ a : Fin n, (Fs a).obj) ≅ ⨁ Fs :=
      { hom := biproduct.lift fun a => FGModuleCat.ofHom (LinearMap.proj (R := Λᵐᵒᵖ) a)
        inv := biproduct.desc fun a => FGModuleCat.ofHom (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a)
        hom_inv_id := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
          let l : FGModuleCat.of Λᵐᵒᵖ (∀ a : Fin n, (Fs a).obj) ⟶ ⨁ Fs :=
            biproduct.lift fun a => FGModuleCat.ofHom (LinearMap.proj (R := Λᵐᵒᵖ) a)
          let d : (⨁ Fs) ⟶ FGModuleCat.of Λᵐᵒᵖ (∀ a : Fin n, (Fs a).obj) :=
            biproduct.desc fun a => FGModuleCat.ofHom (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a)
          have hld : l ≫ d = ∑ a : Fin n,
              FGModuleCat.ofHom (LinearMap.proj (R := Λᵐᵒᵖ) a) ≫
                FGModuleCat.ofHom (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a) :=
            biproduct.lift_desc
          change (l ≫ d).hom.hom v = v
          rw [hld]
          ext b
          have hsum_eval : ∀ (s : Finset (Fin n))
              (g : Fin n → (FGModuleCat.of Λᵐᵒᵖ (∀ a : Fin n, (Fs a).obj) ⟶
                FGModuleCat.of Λᵐᵒᵖ (∀ a : Fin n, (Fs a).obj))),
              (∑ a ∈ s, g a).hom.hom v b = ∑ a ∈ s, (g a).hom.hom v b := by
            intro s g
            classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact congrArg (fun t => (g x).hom.hom v b + t) ih
          rw [hsum_eval, Finset.sum_eq_single b]
          · change (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) b (v b)) b = v b
            simp
          · intro a _ hab
            change (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a (v a)) b = 0
            simp [hab]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        inv_hom_id := by
          apply biproduct.hom_ext'; intro a
          erw [← Category.assoc, biproduct.ι_desc]
          apply biproduct.hom_ext; intro b
          erw [Category.assoc, biproduct.lift_π, biproduct.ι_π]
          by_cases hab : a = b
          · subst hab
            simp only [dite_true, eqToHom_refl]
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
            change (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a x) a = x; simp
          · simp only [hab, dite_false]
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
            change (LinearMap.single Λᵐᵒᵖ (fun a => (Fs a).obj) a x) b = 0; simp [hab] }
    have eQcat : Q ≅ ⨁ Fs := fgModuleCatIsoOfLinearEquiv eQ ≪≫ ePi
    have : IsLocalRing (End Q) :=
      FGModuleCat.isLocalRing_end_of_indecomposable
        ((FGModuleCat.indecomposable_obj_iff Q).mpr ((isIndecomposable_iff_indecomposable Q).mp hQind))
    obtain ⟨a, ha⟩ := TauCeti.exists_isIso_comp_π Fs eQcat
    exact ⟨f a, ⟨@asIso _ _ _ _ (eQcat.hom ≫ biproduct.π Fs a) ha⟩⟩
  let toClass : Fin D.m → SubcatIndClasses (isRightProj Λ) := fun i =>
    ⟨isoClassOf (indecProjRight D i),
      ⟨indecProjRight D i, rfl, indecProjRight_projective D i, hP_ind i⟩⟩
  have hbij : Function.Bijective toClass := by
    constructor
    · intro i j hij
      by_contra hne
      have hcls : isoClassOf (indecProjRight D i) = isoClassOf (indecProjRight D j) :=
        congrArg Subtype.val hij
      exact (hP_not_iso hne).false (Classical.choice (iso_of_isoClassOf_eq hcls))
    · rintro ⟨c, Q, rfl, hQproj, hQind⟩
      obtain ⟨i, ⟨eQi⟩⟩ := hP_surj Q hQproj hQind
      exact ⟨i, Subtype.ext (isoClassOf_eq_of_iso eQi.symm)⟩
  let eqv : Fin D.m ≃ SubcatIndClasses (isRightProj Λ) := Equiv.ofBijective toClass hbij
  exact ⟨Finite.of_equiv (Fin D.m) eqv, by rw [Nat.card_congr eqv.symm, Nat.card_fin]⟩

end InAddSplitK0

/-! ### 5. Splitness of endomorphism rings (`IsSplitEnd` and `IsSplitAlgebra (End N)`) -/

section SplitEnd

/-- If `Λ` is a split finite-dimensional `k`-algebra, every indecomposable projective right
`Λ`-module `Q` has split endomorphism ring (`IsSplitEnd k Q`). -/
theorem isSplitEnd_of_projective_indecomposable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Module.Finite k Λ] (hsplit : IsSplitAlgebra k Λ)
    (Q : RightMod Λ) [Projective Q] (hInd : Statement.IsIndecomposable Q) :
    IsSplitEnd k Q := by
  have : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  intro f
  have hInd' : Indecomposable Q := (isIndecomposable_iff_indecomposable Q).mp hInd
  obtain ⟨c, hc, _⟩ := split_end_indecProj_decomp hsplit hInd' f
  refine ⟨c, loewyLength Λᵐᵒᵖ, ?_⟩
  let g : Q ⟶ Q := f - c • 𝟙 Q
  have hpow : ∀ n : ℕ, ∀ x : Q.obj,
      ((End.of g ^ n).asHom.hom.hom x) ∈ ((Ring.jacobson Λᵐᵒᵖ) ^ n) • (⊤ : Submodule Λᵐᵒᵖ Q.obj) := by
    intro n
    induction n with
    | zero =>
      intro x
      have h1 : (1 : Λᵐᵒᵖ) ∈ (Ring.jacobson Λᵐᵒᵖ) ^ 0 := by
        rw [Submodule.pow_zero, Submodule.one_eq_span]; exact Submodule.subset_span rfl
      have hmem := Submodule.smul_mem_smul h1
        (Submodule.mem_top (x := (End.of g ^ 0).asHom.hom.hom x))
      rwa [one_smul] at hmem
    | succ n ih =>
      intro x
      have h1 : (End.of g ^ (n + 1)).asHom = (End.of g ^ n).asHom ≫ g := by
        rw [pow_succ']; rfl
      rw [h1]
      change g.hom.hom ((End.of g ^ n).asHom.hom.hom x) ∈
        ((Ring.jacobson Λᵐᵒᵖ) ^ (n + 1)) • (⊤ : Submodule Λᵐᵒᵖ Q.obj)
      have hxn : (End.of g ^ n).asHom.hom.hom x ∈
          ((Ring.jacobson Λᵐᵒᵖ) ^ n) • (⊤ : Submodule Λᵐᵒᵖ Q.obj) := ih x
      rw [Submodule.pow_succ, Submodule.mul_smul]
      refine Submodule.smul_induction_on hxn ?_ ?_
      · intro r hr y _
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem_smul hr (hc ⟨y, rfl⟩)
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
  apply End.ext
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
  have hx := hpow (loewyLength Λᵐᵒᵖ) x
  rw [jacobson_pow_loewyLength_eq_zero Λᵐᵒᵖ, Ideal.zero_eq_bot, Submodule.bot_smul] at hx
  exact (Submodule.mem_bot Λᵐᵒᵖ).mp hx

/-- Over an algebraically closed field `k`, every indecomposable object in an idempotent-complete
Hom-finite `k`-linear additive category has split endomorphism ring. -/
theorem isSplitEnd_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] [Linear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (X : C) (hInd : Statement.IsIndecomposable X) :
    IsSplitEnd k X := by
  let eEnd : End X ≃ₗ[k] (X ⟶ X) :=
    { toFun := End.asHom, invFun := End.of, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite k (End X) := Module.Finite.equiv eEnd.symm
  have : IsArtinianRing (End X) := IsArtinianRing.of_finite k (End X)
  have : IsLocalRing (End X) :=
    TauCeti.isLocalRing_end_of_indecomposable (R := k) ((isIndecomposable_iff_indecomposable X).mp hInd)
  intro f
  let a : End X := End.of f
  have hint : IsIntegral k a := Algebra.IsIntegral.isIntegral a
  have hexists_nonunit : ∃ c : k, ¬ IsUnit (a - algebraMap k (End X) c) := by
    suffices hProd : ∀ p : Polynomial k, p.Monic → Polynomial.aeval a p = 0 →
        ∃ c : k, ¬ IsUnit (a - algebraMap k (End X) c) by
      exact hProd (minpoly k a) (minpoly.monic hint) (minpoly.aeval k a)
    intro p
    induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | ind d ih =>
      intro hmon hzero
      by_cases hd0 : d = 0
      · exfalso
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (hn.trans hd0)
        rw [hp1, map_one] at hzero
        exact one_ne_zero hzero
      · have hdeg : p.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact_mod_cast (hn.trans_ne hd0)
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hdeg
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hq_mon : q.Monic := (Polynomial.monic_X_sub_C c).of_mul_monic_left (hq ▸ hmon)
        have hq_deg : q.natDegree < d := by
          have h1 := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C c).ne_zero hq_mon.ne_zero
          rw [← hq, Polynomial.natDegree_X_sub_C] at h1
          omega
        by_cases hu : IsUnit (a - algebraMap k (End X) c)
        · have hmul : (a - algebraMap k (End X) c) * Polynomial.aeval a q = 0 := by
            have h1 : Polynomial.aeval a (Polynomial.X - Polynomial.C c) =
                a - algebraMap k (End X) c := by simp
            rw [← h1, ← map_mul, ← hq]
            exact hzero
          have hq0 : Polynomial.aeval a q = 0 := by
            obtain ⟨u, hu_eq⟩ := hu
            have h1 := congrArg (fun x : End X => ((u⁻¹ : (End X)ˣ) : End X) * x) hmul
            simpa [← hu_eq, ← mul_assoc] using h1
          exact ih q.natDegree hq_deg q rfl hq_mon hq0
        · exact ⟨c, hu⟩
  obtain ⟨c, hc⟩ := hexists_nonunit
  have hmemJ : a - algebraMap k (End X) c ∈ Ring.jacobson (End X) := by
    rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
    rintro I hImax
    by_contra hnot
    have htop : I ⊔ Ideal.span {a - algebraMap k (End X) c} = ⊤ :=
      hImax.2 _ (lt_of_le_of_ne le_sup_left fun hEq =>
        hnot (hEq ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)))
    have h1 : (1 : End X) ∈ I ⊔ Ideal.span {a - algebraMap k (End X) c} := by rw [htop]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨m, hmI, z, hz, hm_add⟩ := h1
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨r, rfl⟩ := hz
    have hnm : ¬ IsUnit m := by
      rintro ⟨u, rfl⟩
      apply hImax.1
      rw [Ideal.eq_top_iff_one]
      have h1I : ((u⁻¹ : (End X)ˣ) : End X) • (u : End X) ∈ I := I.smul_mem _ hmI
      simpa [smul_eq_mul] using h1I
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hm_add with h1 | h2
    · exact hnm h1
    · apply hc
      obtain ⟨u, hu⟩ := h2
      let x : End X := a - algebraMap k (End X) c
      let l : End X := ((u⁻¹ : (End X)ˣ) : End X) * r
      have hl : l * x = 1 := by
        dsimp only [l, x]
        rw [mul_assoc, show r * (a - algebraMap k (End X) c) = (u : End X) from hu.symm]
        exact Units.inv_mul u
      have hinj : Function.Injective (LinearMap.mulLeft k x) := fun y₁ y₂ hy => by
        have h' := congrArg (fun t => l * t) hy
        change l * (x * y₁) = l * (x * y₂) at h'
        simpa [← mul_assoc, hl] using h'
      obtain ⟨r', hr'⟩ := LinearMap.injective_iff_surjective.mp hinj 1
      have hrl : r' = l := by
        calc r' = 1 * r' := (one_mul _).symm
          _ = (l * x) * r' := by rw [hl]
          _ = l * (x * r') := mul_assoc _ _ _
          _ = l * 1 := by rw [show x * r' = 1 from hr']
          _ = l := mul_one _
      have hxl : x * l = 1 := hrl ▸ hr'
      exact ⟨⟨x, l, hxl, hl⟩, rfl⟩
  have hpow0 : (Ring.jacobson (End X)) ^ (loewyLength (End X)) = 0 :=
    jacobson_pow_loewyLength_eq_zero (End X)
  refine ⟨c, loewyLength (End X), ?_⟩
  have hpow_mem : (a - algebraMap k (End X) c) ^ (loewyLength (End X)) ∈
      (Ring.jacobson (End X)) ^ (loewyLength (End X)) :=
    Ideal.pow_mem_pow hmemJ (loewyLength (End X))
  rw [hpow0] at hpow_mem
  have hEq : End.of (f - c • 𝟙 X) = a - algebraMap k (End X) c := by
    apply End.ext
    change f - c • 𝟙 X = f - (algebraMap k (End X) c).asHom
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [hEq]
  exact Ideal.mem_bot.mp hpow_mem

/-- **Endomorphism algebra splitness**: if `N` in a `k`-linear additive category decomposes as a
finite biproduct `N ≅ ⨁_{a : Fin r} X a` where every `X a` has split endomorphism ring
(`IsSplitEnd k (X a)`), then `End N` is a split `k`-algebra (`IsSplitAlgebra k (End N)`). -/
theorem isSplitAlgebra_end_of_isSplitEnd {k : Type u} [Field k]
    {C : Type v} [Category.{u} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    [HasFiniteBiproducts C] [Linear k C]
    {r : ℕ} (X : Fin r → C) (N : C)
    (e : N ≅ ⨁ X)
    (hX : ∀ a : Fin r, IsSplitEnd k (X a)) :
    IsSplitAlgebra k (End N) := by
  intro I hI
  let Γ := End N
  let L := Γᵐᵒᵖ ⧸ I
  have : IsSimpleModule Γᵐᵒᵖ L :=
    isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl _ _⟩⟩
  have : Nontrivial L := Submodule.Quotient.nontrivial_iff.mpr hI.ne_top
  constructor
  · have : Nontrivial (Module.End Γᵐᵒᵖ L) :=
      ⟨⟨LinearMap.id, 0, fun h => by
        obtain ⟨x, hx⟩ := exists_ne (0 : L)
        exact hx (LinearMap.congr_fun h x)⟩⟩
    exact (algebraMap k (Module.End Γᵐᵒᵖ L)).injective
  · intro φ
    let p (a : Fin r) : Γ := End.of (e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv)
    have hp_idem : ∀ a : Fin r, p a * p a = p a := fun a => by
      apply End.ext
      change (e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv) ≫
          (e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv) =
        e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc]
    have hp_sum : ∑ a : Fin r, p a = 1 := by
      apply End.ext
      rw [End.sum_asHom]
      change ∑ a : Fin r, e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv = 𝟙 N
      calc ∑ a : Fin r, e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv
          = e.hom ≫ (∑ a : Fin r, biproduct.π X a ≫ biproduct.ι X a) ≫ e.inv := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = e.hom ≫ 𝟙 (⨁ X) ≫ e.inv := by rw [biproduct.total]
        _ = 𝟙 N := by simp
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : L)
    have hexists_a : ∃ a : Fin r, MulOpposite.op (p a) • x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx₀
      have h1 : (1 : Γᵐᵒᵖ) • x₀ = x₀ := one_smul _ x₀
      have hsumOp : (1 : Γᵐᵒᵖ) = ∑ a : Fin r, MulOpposite.op (p a) := by
        change MulOpposite.opAddEquiv (1 : Γ) = ∑ a : Fin r, MulOpposite.opAddEquiv (p a)
        rw [← map_sum MulOpposite.opAddEquiv, hp_sum]
      rw [← h1, hsumOp, Finset.sum_smul]
      exact Finset.sum_eq_zero fun a _ => hall a
    obtain ⟨a, ha⟩ := hexists_a
    let J_a : Ideal Γᵐᵒᵖ := Ideal.span {MulOpposite.op (p a)}
    let π : J_a →ₗ[Γᵐᵒᵖ] L :=
      { toFun := fun w => w.1 • x₀
        map_add' := fun w₁ w₂ => add_smul w₁.1 w₂.1 x₀
        map_smul' := fun r w => mul_smul r w.1 x₀ }
    have hπ_surj : Function.Surjective π := by
      have hran_ne : LinearMap.range π ≠ ⊥ := by
        intro hbot
        apply ha
        have hmem : MulOpposite.op (p a) • x₀ ∈ LinearMap.range π :=
          ⟨⟨MulOpposite.op (p a), Ideal.subset_span rfl⟩, rfl⟩
        rw [hbot] at hmem
        exact (Submodule.mem_bot Γᵐᵒᵖ).mp hmem
      have hran_top : LinearMap.range π = ⊤ :=
        (eq_bot_or_eq_top (LinearMap.range π)).resolve_left hran_ne
      exact LinearMap.range_eq_top.mp hran_top
    obtain ⟨y, hy⟩ := hπ_surj (φ (MulOpposite.op (p a) • x₀))
    have hy_right : y.1 * MulOpposite.op (p a) = y.1 := by
      have hmem : y.1 ∈ Ideal.span {MulOpposite.op (p a)} := y.2
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      rw [← ht, smul_eq_mul, mul_assoc, ← MulOpposite.op_mul, hp_idem a]
    let g : Γ := p a * y.1.unop * p a
    have hg_eq : MulOpposite.op g = MulOpposite.op (p a) * y.1 := by
      dsimp only [g]
      rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_unop, hy_right]
    have hg_left : p a * g = g := by dsimp only [g]; rw [← mul_assoc, ← mul_assoc, hp_idem a]
    have hg_right : g * p a = g := by dsimp only [g]; rw [mul_assoc, hp_idem a]
    have hπ_u : ∀ w : J_a, (w.1 * MulOpposite.op g) • x₀ = φ (w.1 • x₀) := by
      intro w
      have hw_right : w.1 * MulOpposite.op (p a) = w.1 := by
        have hmem : w.1 ∈ Ideal.span {MulOpposite.op (p a)} := w.2
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨t, ht⟩ := hmem
        rw [← ht, smul_eq_mul, mul_assoc, ← MulOpposite.op_mul, hp_idem a]
      calc (w.1 * MulOpposite.op g) • x₀
          = (w.1 * (MulOpposite.op (p a) * y.1)) • x₀ := by rw [hg_eq]
        _ = ((w.1 * MulOpposite.op (p a)) * y.1) • x₀ := by rw [mul_assoc]
        _ = (w.1 * y.1) • x₀ := by rw [hw_right]
        _ = w.1 • (y.1 • x₀) := mul_smul _ _ _
        _ = w.1 • φ (MulOpposite.op (p a) • x₀) := by rw [show y.1 • x₀ = π y from rfl, hy]
        _ = φ (w.1 • (MulOpposite.op (p a) • x₀)) := (φ.map_smul w.1 _).symm
        _ = φ ((w.1 * MulOpposite.op (p a)) • x₀) := by rw [← mul_smul]
        _ = φ (w.1 • x₀) := by rw [hw_right]
    let f : X a ⟶ X a := biproduct.ι X a ≫ e.inv ≫ g.asHom ≫ e.hom ≫ biproduct.π X a
    obtain ⟨c, n, hfn⟩ := hX a f
    let δ : Γ := g - c • p a
    have hδ_hom : δ.asHom =
        e.hom ≫ biproduct.π X a ≫ (f - c • 𝟙 (X a)) ≫ biproduct.ι X a ≫ e.inv := by
      have hg_hom : g.asHom = e.hom ≫ biproduct.π X a ≫ f ≫ biproduct.ι X a ≫ e.inv := by
        have h1 : p a * g * p a = g := by rw [hg_left, hg_right]
        rw [← h1]
        dsimp only [p, f]
        change (e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv) ≫ g.asHom ≫
            (e.hom ≫ biproduct.π X a ≫ biproduct.ι X a ≫ e.inv) = _
        simp only [Category.assoc]
      change g.asHom - c • (p a).asHom = _
      rw [hg_hom]
      dsimp only [p]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
        Category.id_comp]
    have hδ_pow : ∀ m : ℕ, (δ ^ (m + 1)).asHom =
        e.hom ≫ biproduct.π X a ≫ (End.of (f - c • 𝟙 (X a)) ^ (m + 1)).asHom ≫
          biproduct.ι X a ≫ e.inv := by
      intro m
      induction m with
      | zero =>
        simp only [zero_add, pow_one]
        exact hδ_hom
      | succ m ih =>
        have h1 : (δ ^ (m + 2)).asHom = δ.asHom ≫ (δ ^ (m + 1)).asHom := by
          rw [pow_succ]; rfl
        have h2 : (End.of (f - c • 𝟙 (X a)) ^ (m + 2)).asHom =
            (f - c • 𝟙 (X a)) ≫ (End.of (f - c • 𝟙 (X a)) ^ (m + 1)).asHom := by
          rw [pow_succ]; rfl
        rw [h1, hδ_hom, ih, h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc]
    have hδ_nil : δ ^ (n + 1) = 0 := by
      apply End.ext
      rw [hδ_pow n]
      have hfn1 : (End.of (f - c • 𝟙 (X a)) ^ (n + 1)).asHom = 0 := by
        rw [pow_succ, hfn, zero_mul]; rfl
      rw [hfn1, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
      rfl
    let ψ : Module.End Γᵐᵒᵖ L := φ - algebraMap k (Module.End Γᵐᵒᵖ L) c
    have hψ_pow : ∀ m : ℕ, ∀ w : J_a, (ψ ^ m) (w.1 • x₀) = (w.1 * MulOpposite.op (δ ^ m)) • x₀ := by
      intro m
      induction m with
      | zero =>
        intro w
        simp [pow_zero]
      | succ m ih =>
        intro w
        have hstep : (ψ ^ (m + 1)) (w.1 • x₀) = ψ ((ψ ^ m) (w.1 • x₀)) := by
          rw [pow_succ']; rfl
        rw [hstep, ih w]
        let w' : J_a := ⟨w.1 * MulOpposite.op (δ ^ m), by
          have hw_mem : w.1 ∈ Ideal.span {MulOpposite.op (p a)} := w.2
          rw [Submodule.mem_span_singleton] at hw_mem ⊢
          obtain ⟨t, ht⟩ := hw_mem
          cases m with
          | zero =>
            refine ⟨t, ?_⟩
            rw [pow_zero, MulOpposite.op_one, mul_one]
            exact ht
          | succ m' =>
            have hδl : p a * δ ^ (m' + 1) = δ ^ (m' + 1) := by
              rw [pow_succ', ← mul_assoc]
              have : p a * δ = δ := by
                dsimp only [δ]; rw [mul_sub, hg_left, mul_smul_comm, hp_idem a]
              rw [this]
            refine ⟨w.1 * MulOpposite.op (δ ^ (m' + 1)), ?_⟩
            rw [smul_eq_mul, mul_assoc, ← MulOpposite.op_mul, hδl]⟩
        have hψw' : ψ (w'.1 • x₀) = (w'.1 * MulOpposite.op δ) • x₀ := by
          have hsub_app : ψ (w'.1 • x₀) = φ (w'.1 • x₀) - algebraMap k Γᵐᵒᵖ c • (w'.1 • x₀) := by
            change φ (w'.1 • x₀) - (algebraMap k (Module.End Γᵐᵒᵖ L) c) (w'.1 • x₀) = _
            rw [Algebra.algebraMap_eq_smul_one]
            change φ (w'.1 • x₀) - c • (w'.1 • x₀) = φ (w'.1 • x₀) - algebraMap k Γᵐᵒᵖ c • (w'.1 • x₀)
            rw [algebraMap_smul]
          rw [hsub_app, ← hπ_u w']
          have hw'p : w'.1 * MulOpposite.op (p a) = w'.1 := by
            have hmem : w'.1 ∈ Ideal.span {MulOpposite.op (p a)} := w'.2
            rw [Submodule.mem_span_singleton] at hmem
            obtain ⟨t, ht⟩ := hmem
            rw [← ht, smul_eq_mul, mul_assoc, ← MulOpposite.op_mul, hp_idem a]
          have hsub : MulOpposite.op δ = MulOpposite.op g - MulOpposite.op (c • p a) := by
            dsimp only [δ]; rw [MulOpposite.op_sub]
          rw [hsub, mul_sub, sub_smul]
          congr 1
          have hsc : MulOpposite.op (c • p a) = algebraMap k Γᵐᵒᵖ c * MulOpposite.op (p a) := by
            rw [Algebra.smul_def, MulOpposite.op_mul]
            exact (Algebra.commutes c (MulOpposite.op (p a))).symm
          rw [hsc, ← mul_assoc, ← mul_smul]
          have hcomm : w'.1 * algebraMap k Γᵐᵒᵖ c = algebraMap k Γᵐᵒᵖ c * w'.1 :=
            (Algebra.commutes c w'.1).symm
          rw [hcomm, mul_assoc, hw'p, mul_smul]
        change ψ (w'.1 • x₀) = (w.1 * MulOpposite.op (δ ^ (m + 1))) • x₀
        rw [hψw']
        dsimp only [w']
        rw [mul_assoc, ← MulOpposite.op_mul, ← pow_succ']
    have hψ_nil : ψ ^ (n + 1) = 0 := by
      apply LinearMap.ext; intro z
      obtain ⟨w, rfl⟩ := hπ_surj z
      change (ψ ^ (n + 1)) (w.1 • x₀) = 0
      rw [hψ_pow (n + 1) w, hδ_nil, MulOpposite.op_zero, mul_zero, zero_smul]
    have hψ_zero : ψ = 0 := by
      by_contra hne
      have hker : LinearMap.ker ψ = ⊥ := by
        rcases eq_bot_or_eq_top (LinearMap.ker ψ) with h | h
        · exact h
        · exfalso; apply hne
          apply LinearMap.ext; intro z
          exact LinearMap.mem_ker.mp (by rw [h]; trivial)
      have hinj : Function.Injective ψ := LinearMap.ker_eq_bot.mp hker
      have hpow_inj : Function.Injective (ψ ^ (n + 1)) := by
        clear hψ_nil
        induction n + 1 with
        | zero => exact Function.injective_id
        | succ m ih =>
          rw [pow_succ']
          exact hinj.comp ih
      obtain ⟨z, hz⟩ := exists_ne (0 : L)
      have h0 : (ψ ^ (n + 1)) z = (ψ ^ (n + 1)) 0 := by rw [hψ_nil]; rfl
      exact hz (hpow_inj h0)
    exact ⟨c, (sub_eq_zero.mp hψ_zero).symm⟩

end SplitEnd

end ExactCategoriesProjectiveInjective.Modules
