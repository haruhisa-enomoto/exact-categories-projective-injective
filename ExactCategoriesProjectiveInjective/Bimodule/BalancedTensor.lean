module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import ExactCategoriesProjectiveInjective.Statement

/-!
# Balanced tensor products, bimodule homomorphisms, and dual bases

This file develops the working API for `ExactCategoriesProjectiveInjective.Statement.BalancedTensor`,
`ExactCategoriesProjectiveInjective.Statement.BimodHom`, and `ExactCategoriesProjectiveInjective.Statement.FreeBimod` over a
finite-dimensional `k`-algebra `Γ`, together with iterated tensor powers and finite dual bases
for projective left and right `Γ`-modules.
-/

@[expose] public section

open scoped TensorProduct

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u

section BalancedTensorAPI

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- The balancing submodule inside `M ⊗[k] N` whose quotient is `BalancedTensor k Γ M N`. -/
abbrev balanceSubmodule (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module Γᵐᵒᵖ M] [Module Γ N] : Submodule k (M ⊗[k] N) :=
  Submodule.span k
    { z : M ⊗[k] N | ∃ (m : M) (r : Γ) (n : N),
      z = (MulOpposite.op r • m) ⊗ₜ[k] n - m ⊗ₜ[k] (r • n) }

variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P] [Module Γᵐᵒᵖ M] [Module Γ N]

/-- Pure tensor balancing identity `(op r • m) ⊗_Γ n = m ⊗_Γ (r • n)`. -/
theorem tmul_balanced (m : M) (r : Γ) (n : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op r • m) n =
      BalancedTensor.tmul (k := k) (Γ := Γ) m (r • n) := by
  unfold BalancedTensor.tmul
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨m, r, n, rfl⟩

@[simp] theorem tmul_add_left (m₁ m₂ : M) (n : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) (m₁ + m₂) n =
      BalancedTensor.tmul (k := k) (Γ := Γ) m₁ n + BalancedTensor.tmul (k := k) (Γ := Γ) m₂ n := by
  unfold BalancedTensor.tmul
  rw [TensorProduct.add_tmul, Submodule.Quotient.mk_add]

@[simp] theorem tmul_add_right (m : M) (n₁ n₂ : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) m (n₁ + n₂) =
      BalancedTensor.tmul (k := k) (Γ := Γ) m n₁ + BalancedTensor.tmul (k := k) (Γ := Γ) m n₂ := by
  unfold BalancedTensor.tmul
  rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]

@[simp] theorem tmul_zero_left (n : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) (0 : M) n = 0 := by
  unfold BalancedTensor.tmul
  rw [TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]

@[simp] theorem tmul_zero_right (m : M) :
    BalancedTensor.tmul (k := k) (Γ := Γ) m (0 : N) = 0 := by
  unfold BalancedTensor.tmul
  rw [TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

@[simp] theorem tmul_smul_left (c : k) (m : M) (n : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) (c • m) n =
      c • BalancedTensor.tmul (k := k) (Γ := Γ) m n := by
  unfold BalancedTensor.tmul
  rw [← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]

@[simp] theorem tmul_smul_right (c : k) (m : M) (n : N) :
    BalancedTensor.tmul (k := k) (Γ := Γ) m (c • n) =
      c • BalancedTensor.tmul (k := k) (Γ := Γ) m n := by
  unfold BalancedTensor.tmul
  rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]

/-- Induction principle on `BalancedTensor k Γ M N`. -/
@[elab_as_elim]
theorem balancedTensor_inductionOn {motive : BalancedTensor k Γ M N → Prop}
    (x : BalancedTensor k Γ M N)
    (tmul : ∀ (m : M) (n : N), motive (BalancedTensor.tmul m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact tmul m n
    | add a b ha hb =>
      rw [Submodule.Quotient.mk_add]
      exact add _ _ ha hb

/-- Universal property of `BalancedTensor k Γ M N`: a `Γ`-balanced `k`-bilinear map descends to
a `k`-linear map out of `BalancedTensor k Γ M N`. -/
noncomputable def balancedLift (f : M →ₗ[k] N →ₗ[k] P)
    (hbal : ∀ (m : M) (r : Γ) (n : N), f (MulOpposite.op r • m) n = f m (r • n)) :
    BalancedTensor k Γ M N →ₗ[k] P :=
  Submodule.liftQ (balanceSubmodule k Γ M N) (TensorProduct.lift f) (by
    rw [Submodule.span_le]
    rintro _ ⟨m, r, n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      sub_eq_zero]
    exact hbal m r n)

@[simp]
theorem balancedLift_tmul (f : M →ₗ[k] N →ₗ[k] P)
    (hbal : ∀ (m : M) (r : Γ) (n : N), f (MulOpposite.op r • m) n = f m (r • n))
    (m : M) (n : N) :
    balancedLift f hbal (BalancedTensor.tmul m n) = f m n :=
  TensorProduct.lift.tmul m n

/-- Extensionality for `k`-linear maps out of `BalancedTensor k Γ M N`. -/
@[ext]
theorem balancedTensor_linearMap_ext {f g : BalancedTensor k Γ M N →ₗ[k] P}
    (h : ∀ (m : M) (n : N), f (BalancedTensor.tmul m n) = g (BalancedTensor.tmul m n)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using balancedTensor_inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Extensionality for additive homomorphisms out of `BalancedTensor k Γ M N`. -/
theorem balancedTensor_addMonoidHom_ext {G : Type*} [AddCommGroup G]
    {f g : BalancedTensor k Γ M N →+ G}
    (h : ∀ (m : M) (n : N), f (BalancedTensor.tmul m n) = g (BalancedTensor.tmul m n)) :
    f = g := by
  ext x
  induction x using balancedTensor_inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `BalancedTensor k Γ M N` is finite-dimensional over `k` when `M` and `N` are. -/
instance balancedTensor_finite [Module.Finite k M] [Module.Finite k N] :
    Module.Finite k (BalancedTensor k Γ M N) :=
  Module.Finite.of_surjective (Submodule.mkQ (balanceSubmodule k Γ M N))
    (Submodule.mkQ_surjective _)

/-- Functoriality of `BalancedTensor` on `k`-linear maps respecting the inner `Γ`-actions. -/
noncomputable def balancedMap {M' N' : Type u} [AddCommGroup M'] [AddCommGroup N']
    [Module k M'] [Module k N'] [Module Γᵐᵒᵖ M'] [Module Γ N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (r : Γᵐᵒᵖ) (m : M), f (r • m) = r • f m)
    (hg : ∀ (r : Γ) (n : N), g (r • n) = r • g n) :
    BalancedTensor k Γ M N →ₗ[k] BalancedTensor k Γ M' N' :=
  Submodule.mapQ _ _ (TensorProduct.map f g) (by
    rw [Submodule.span_le]
    rintro _ ⟨m, r, n, rfl⟩
    refine Submodule.subset_span ⟨f m, r, g n, ?_⟩
    rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, hf, hg])

@[simp]
theorem balancedMap_tmul {M' N' : Type u} [AddCommGroup M'] [AddCommGroup N']
    [Module k M'] [Module k N'] [Module Γᵐᵒᵖ M'] [Module Γ N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (r : Γᵐᵒᵖ) (m : M), f (r • m) = r • f m)
    (hg : ∀ (r : Γ) (n : N), g (r • n) = r • g n) (m : M) (n : N) :
    balancedMap f g hf hg (BalancedTensor.tmul m n) = BalancedTensor.tmul (f m) (g n) :=
  rfl

/-- Left `Γ`-action on pure tensors in `BalancedTensor k Γ M N`. -/
@[simp]
theorem balancedTensor_left_smul_tmul [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M]
    (r : Γ) (m : M) (n : N) :
    letI := BalancedTensor.leftModule k Γ M N
    r • BalancedTensor.tmul (k := k) (Γ := Γ) m n = BalancedTensor.tmul (r • m) n :=
  rfl

/-- Right `Γ`-action on pure tensors in `BalancedTensor k Γ M N`. -/
@[simp]
theorem balancedTensor_right_smul_tmul [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N]
    [IsScalarTower k Γᵐᵒᵖ N] (r : Γᵐᵒᵖ) (m : M) (n : N) :
    letI := BalancedTensor.rightModule k Γ M N
    r • BalancedTensor.tmul (k := k) (Γ := Γ) m n = BalancedTensor.tmul m (r • n) :=
  rfl

/-- The left and right `Γ`-actions on `BalancedTensor k Γ M N` commute. -/
theorem balancedTensor_smulCommClass [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M]
    [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N] [IsScalarTower k Γᵐᵒᵖ N] :
    letI := BalancedTensor.leftModule k Γ M N
    letI := BalancedTensor.rightModule k Γ M N
    SMulCommClass Γ Γᵐᵒᵖ (BalancedTensor k Γ M N) := by
  let _ := BalancedTensor.leftModule k Γ M N
  let _ := BalancedTensor.rightModule k Γ M N
  refine ⟨fun r s x => ?_⟩
  induction x using balancedTensor_inductionOn with
  | tmul m n => rfl
  | add x y hx hy => rw [smul_add, smul_add, smul_add, smul_add, hx, hy]

/-- Scalar tower `k → Γ → BalancedTensor k Γ M N`. -/
theorem balancedTensor_isScalarTower_left [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M]
    [IsScalarTower k Γ M] :
    letI := BalancedTensor.leftModule k Γ M N
    IsScalarTower k Γ (BalancedTensor k Γ M N) := by
  let _ := BalancedTensor.leftModule k Γ M N
  refine ⟨fun c r x => ?_⟩
  induction x using balancedTensor_inductionOn with
  | tmul m n =>
    change BalancedTensor.tmul ((c • r) • m) n = c • BalancedTensor.tmul (r • m) n
    rw [smul_assoc, tmul_smul_left]
  | add x y hx hy => rw [smul_add, smul_add, smul_add, hx, hy]

/-- Scalar tower `k → Γᵐᵒᵖ → BalancedTensor k Γ M N`. -/
theorem balancedTensor_isScalarTower_right [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N]
    [IsScalarTower k Γᵐᵒᵖ N] :
    letI := BalancedTensor.rightModule k Γ M N
    IsScalarTower k Γᵐᵒᵖ (BalancedTensor k Γ M N) := by
  let _ := BalancedTensor.rightModule k Γ M N
  refine ⟨fun c r x => ?_⟩
  induction x using balancedTensor_inductionOn with
  | tmul m n =>
    change BalancedTensor.tmul m ((c • r) • n) = c • BalancedTensor.tmul m (r • n)
    rw [smul_assoc, tmul_smul_right]
  | add x y hx hy => rw [smul_add, smul_add, smul_add, hx, hy]

/- Scoped bimodule instances for `BalancedTensor k Γ M N`, definitionally equal to
`BalancedTensor.leftModule` and `BalancedTensor.rightModule`. Open with
`open scoped ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod`. -/
namespace BalancedTensorBimod

noncomputable scoped instance leftModule [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M]
    [IsScalarTower k Γ M] :
    Module Γ (BalancedTensor k Γ M N) :=
  BalancedTensor.leftModule k Γ M N

noncomputable scoped instance rightModule [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N]
    [IsScalarTower k Γᵐᵒᵖ N] :
    Module Γᵐᵒᵖ (BalancedTensor k Γ M N) :=
  BalancedTensor.rightModule k Γ M N

scoped instance smulCommClass [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M]
    [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N] [IsScalarTower k Γᵐᵒᵖ N] :
    SMulCommClass Γ Γᵐᵒᵖ (BalancedTensor k Γ M N) :=
  balancedTensor_smulCommClass

scoped instance isScalarTower_left [Module Γ M] [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M] :
    IsScalarTower k Γ (BalancedTensor k Γ M N) :=
  balancedTensor_isScalarTower_left

scoped instance isScalarTower_right [Module Γᵐᵒᵖ N] [SMulCommClass Γ Γᵐᵒᵖ N]
    [IsScalarTower k Γᵐᵒᵖ N] :
    IsScalarTower k Γᵐᵒᵖ (BalancedTensor k Γ M N) :=
  balancedTensor_isScalarTower_right

end BalancedTensorBimod

/-- Left unit equivalence `Γ ⊗_Γ N ≃ₗ[k] N`. -/
noncomputable def balancedLid [IsScalarTower k Γ N] :
    BalancedTensor k Γ Γ N ≃ₗ[k] N :=
  LinearEquiv.ofLinearMap
    (balancedLift
      { toFun := fun r =>
          { toFun := fun n => r • n
            map_add' := smul_add r
            map_smul' := fun c n => by
              change r • (c • n) = c • (r • n)
              rw [← algebraMap_smul Γ c n, ← algebraMap_smul Γ c (r • n), smul_smul, smul_smul,
                Algebra.commutes] }
        map_add' := fun r₁ r₂ => by ext n; exact add_smul r₁ r₂ n
        map_smul' := fun c r => by ext n; exact smul_assoc c r n }
      (fun m r n => by
        change (m * r) • n = m • (r • n)
        exact mul_smul m r n))
    { toFun := fun n => BalancedTensor.tmul (1 : Γ) n
      map_add' := fun n₁ n₂ => tmul_add_right 1 n₁ n₂
      map_smul' := fun c n => tmul_smul_right c 1 n }
    (by ext n; simp [balancedLift_tmul])
    (by
      apply balancedTensor_linearMap_ext
      intro r n
      simp only [LinearMap.comp_apply, LinearMap.id_apply, balancedLift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      have h := tmul_balanced (k := k) (Γ := Γ) (1 : Γ) r n
      simpa [MulOpposite.op_smul] using h.symm)

/-- Right unit equivalence `M ⊗_Γ Γ ≃ₗ[k] M`. -/
noncomputable def balancedRid [IsScalarTower k Γᵐᵒᵖ M] :
    BalancedTensor k Γ M Γ ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap
    (balancedLift
      { toFun := fun m =>
          { toFun := fun r => MulOpposite.op r • m
            map_add' := fun r₁ r₂ => by rw [MulOpposite.op_add, add_smul]
            map_smul' := fun c r => by
              change MulOpposite.op (c • r) • m = c • (MulOpposite.op r • m)
              rw [MulOpposite.op_smul, smul_assoc] }
        map_add' := fun m₁ m₂ => by ext r; exact smul_add (MulOpposite.op r) m₁ m₂
        map_smul' := fun c m => by
          ext r
          change MulOpposite.op r • (c • m) = c • (MulOpposite.op r • m)
          rw [← algebraMap_smul Γᵐᵒᵖ c m, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • m),
            smul_smul, smul_smul, Algebra.commutes] }
      (fun m r n => by
        change MulOpposite.op n • (MulOpposite.op r • m) = MulOpposite.op (r * n) • m
        rw [smul_smul, ← MulOpposite.op_mul]))
    { toFun := fun m => BalancedTensor.tmul m (1 : Γ)
      map_add' := fun m₁ m₂ => tmul_add_left m₁ m₂ 1
      map_smul' := fun c m => tmul_smul_left c m 1 }
    (by ext m; simp [balancedLift_tmul])
    (by
      apply balancedTensor_linearMap_ext
      intro m r
      simp only [LinearMap.comp_apply, LinearMap.id_apply, balancedLift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      simpa using tmul_balanced (k := k) (Γ := Γ) m r (1 : Γ))

/-- Associativity equivalence `(X ⊗_Γ Y) ⊗_Γ Z ≃ₗ[k] X ⊗_Γ (Y ⊗_Γ Z)`. -/
noncomputable def balancedAssoc {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module k X] [Module k Y] [Module k Z]
    [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [SMulCommClass Γ Γᵐᵒᵖ Y]
    [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] [Module Γ Z] :
    letI := BalancedTensor.rightModule k Γ X Y
    letI := BalancedTensor.leftModule k Γ Y Z
    BalancedTensor k Γ (BalancedTensor k Γ X Y) Z ≃ₗ[k]
      BalancedTensor k Γ X (BalancedTensor k Γ Y Z) := by
  letI := BalancedTensor.rightModule k Γ X Y
  letI := BalancedTensor.leftModule k Γ Y Z
  let toFun : BalancedTensor k Γ (BalancedTensor k Γ X Y) Z →ₗ[k]
      BalancedTensor k Γ X (BalancedTensor k Γ Y Z) :=
    balancedLift
      (balancedLift
        { toFun := fun x =>
            { toFun := fun y =>
                { toFun := fun z => BalancedTensor.tmul x (BalancedTensor.tmul y z)
                  map_add' := fun z₁ z₂ => by rw [tmul_add_right, tmul_add_right]
                  map_smul' := fun c z => by rw [tmul_smul_right, tmul_smul_right]; rfl }
              map_add' := fun y₁ y₂ => by
                ext z; simp [tmul_add_left, tmul_add_right]
              map_smul' := fun c y => by
                ext z; simp [tmul_smul_left, tmul_smul_right] }
          map_add' := fun x₁ x₂ => by
            ext y z; simp [tmul_add_left]
          map_smul' := fun c x => by
            ext y z; simp [tmul_smul_left] }
        (fun x r y => by
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          exact tmul_balanced (k := k) (Γ := Γ) x r (BalancedTensor.tmul y z)))
      (fun xy r z => by
        induction xy using balancedTensor_inductionOn with
        | tmul x y =>
          change BalancedTensor.tmul x (BalancedTensor.tmul (MulOpposite.op r • y) z) =
            BalancedTensor.tmul x (BalancedTensor.tmul y (r • z))
          rw [tmul_balanced]
        | add a b ha hb => simp only [smul_add, map_add, LinearMap.add_apply, ha, hb])
  let invFun : BalancedTensor k Γ X (BalancedTensor k Γ Y Z) →ₗ[k]
      BalancedTensor k Γ (BalancedTensor k Γ X Y) Z :=
    balancedLift
      { toFun := fun x =>
          balancedLift
            { toFun := fun y =>
                { toFun := fun z => BalancedTensor.tmul (BalancedTensor.tmul x y) z
                  map_add' := fun z₁ z₂ => tmul_add_right _ z₁ z₂
                  map_smul' := fun c z => tmul_smul_right c _ z }
              map_add' := fun y₁ y₂ => by
                ext z; simp [tmul_add_right, tmul_add_left]
              map_smul' := fun c y => by
                ext z; simp [tmul_smul_right, tmul_smul_left] }
            (fun y r z => by
              change BalancedTensor.tmul (MulOpposite.op r • BalancedTensor.tmul x y) z =
                BalancedTensor.tmul (BalancedTensor.tmul x y) (r • z)
              exact tmul_balanced _ r z)
        map_add' := fun x₁ x₂ => by
          apply balancedTensor_linearMap_ext
          intro y z
          simp [balancedLift_tmul, tmul_add_left]
        map_smul' := fun c x => by
          apply balancedTensor_linearMap_ext
          intro y z
          simp [balancedLift_tmul, tmul_smul_left] }
      (fun x r yz => by
        induction yz using balancedTensor_inductionOn with
        | tmul y z =>
          change BalancedTensor.tmul (BalancedTensor.tmul (MulOpposite.op r • x) y) z =
            BalancedTensor.tmul (BalancedTensor.tmul x (r • y)) z
          rw [tmul_balanced]
        | add a b ha hb => simp only [smul_add, map_add, ha, hb])
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply balancedTensor_linearMap_ext
    intro x yz
    induction yz using balancedTensor_inductionOn with
    | tmul y z => rfl
    | add a b ha hb => simp only [tmul_add_right, map_add, ha, hb]
  · apply balancedTensor_linearMap_ext
    intro xy z
    induction xy using balancedTensor_inductionOn with
    | tmul x y => rfl
    | add a b ha hb => simp only [tmul_add_left, map_add, ha, hb]

end BalancedTensorAPI

section BimodHomAPI

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Extensionality for `BimodHom`. -/
@[ext]
theorem BimodHom.ext {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    {f g : BimodHom Γ X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- Identity bimodule homomorphism. -/
def BimodHom.id (X : Type u) [AddCommGroup X] [Module Γ X] [Module Γᵐᵒᵖ X] : BimodHom Γ X X where
  toFun := _root_.id
  map_add' _ _ := rfl
  map_smul_left' _ _ := rfl
  map_smul_right' _ _ := rfl

/-- Composition of bimodule homomorphisms. -/
def BimodHom.comp {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    (g : BimodHom Γ Y Z) (f : BimodHom Γ X Y) : BimodHom Γ X Z where
  toFun x := g.toFun (f.toFun x)
  map_add' x₁ x₂ := by rw [f.map_add', g.map_add']
  map_smul_left' r x := by rw [f.map_smul_left', g.map_smul_left']
  map_smul_right' r x := by rw [f.map_smul_right', g.map_smul_right']

/-- Underlying `k`-linear map of a `BimodHom` (using `IsScalarTower k Γ`). -/
def BimodHom.toLinearMap {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [IsScalarTower k Γ X] [IsScalarTower k Γ Y] (f : BimodHom Γ X Y) : X →ₗ[k] Y where
  toFun := f.toFun
  map_add' := f.map_add'
  map_smul' c x := by
    change f.toFun (c • x) = c • f.toFun x
    rw [← algebraMap_smul Γ c x, ← algebraMap_smul Γ c (f.toFun x), f.map_smul_left']

/-- `k`-module structure on `FreeBimod k Γ` via its underlying `Γ ⊗[k] Γ`. -/
instance : Module k (FreeBimod k Γ) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg FreeBimod.mk (one_smul k _)
  mul_smul c₁ c₂ x := by cases x; exact congrArg FreeBimod.mk (mul_smul c₁ c₂ _)
  smul_zero c := congrArg FreeBimod.mk (smul_zero c)
  smul_add c x y := by cases x; cases y; exact congrArg FreeBimod.mk (smul_add c _ _)
  add_smul c₁ c₂ x := by cases x; exact congrArg FreeBimod.mk (add_smul c₁ c₂ _)
  zero_smul x := by cases x; exact congrArg FreeBimod.mk (zero_smul k _)

/-- `k`-linear equivalence `FreeBimod k Γ ≃ₗ[k] (Γ ⊗[k] Γ)`. -/
def freeBimodEquivTensor : FreeBimod k Γ ≃ₗ[k] (Γ ⊗[k] Γ) where
  toFun := FreeBimod.val
  invFun := FreeBimod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite k Γ] : Module.Finite k (FreeBimod k Γ) :=
  Module.Finite.equiv (freeBimodEquivTensor (k := k) (Γ := Γ)).symm

instance : SMulCommClass Γ Γᵐᵒᵖ (FreeBimod k Γ) := by
  refine ⟨fun r s ⟨v⟩ => ?_⟩
  apply congrArg FreeBimod.mk
  induction v using TensorProduct.inductionOn with
  | tmul a c => rfl
  | add v₁ v₂ h₁ h₂ =>
    change TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id
        (TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) (v₁ + v₂)) =
      TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop)
        (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (v₁ + v₂))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

instance : IsScalarTower k Γ (FreeBimod k Γ) := by
  refine ⟨fun c r ⟨v⟩ => ?_⟩
  apply congrArg FreeBimod.mk
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    change ((c • r) * a) ⊗ₜ[k] b = c • ((r * a) ⊗ₜ[k] b)
    rw [smul_mul_assoc, TensorProduct.smul_tmul']
  | add v₁ v₂ h₁ h₂ =>
    change TensorProduct.map (LinearMap.mulLeft k (c • r)) LinearMap.id (v₁ + v₂) =
      c • TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (v₁ + v₂)
    rw [map_add, map_add, smul_add]
    exact congrArg₂ (· + ·) h₁ h₂

instance : IsScalarTower k Γᵐᵒᵖ (FreeBimod k Γ) := by
  refine ⟨fun c s ⟨v⟩ => ?_⟩
  apply congrArg FreeBimod.mk
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[k] (b * (c • s).unop) = c • (a ⊗ₜ[k] (b * s.unop))
    rw [MulOpposite.unop_smul, mul_smul_comm, TensorProduct.tmul_smul]
  | add v₁ v₂ h₁ h₂ =>
    change TensorProduct.map LinearMap.id (LinearMap.mulRight k (c • s).unop) (v₁ + v₂) =
      c • TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) (v₁ + v₂)
    rw [map_add, map_add, smul_add]
    exact congrArg₂ (· + ·) h₁ h₂

/-- `k`-linear equivalence `FreeBimod k Γ ≃ₗ[k] (Γ ⊗[k] Γᵐᵒᵖ)` sending `a ⊗ₜ b ↦ a ⊗ₜ op b`. -/
noncomputable def freeBimodEquivEnv : FreeBimod k Γ ≃ₗ[k] (Γ ⊗[k] Γᵐᵒᵖ) :=
  (freeBimodEquivTensor (k := k) (Γ := Γ)).trans
    (TensorProduct.congr (LinearEquiv.refl k Γ)
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := MulOpposite.unop_op
        right_inv := MulOpposite.op_unop
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

theorem freeBimodEquivEnv_smul_left (r : Γ) (x : FreeBimod k Γ) :
    freeBimodEquivEnv (k := k) (Γ := Γ) (r • x) =
      (r ⊗ₜ[k] (1 : Γᵐᵒᵖ)) * freeBimodEquivEnv (k := k) (Γ := Γ) x := by
  cases x with | mk v =>
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    change (r * a) ⊗ₜ[k] MulOpposite.op b = (r ⊗ₜ[k] (1 : Γᵐᵒᵖ)) * (a ⊗ₜ[k] MulOpposite.op b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add v₁ v₂ h₁ h₂ =>
    change freeBimodEquivEnv (r • (FreeBimod.mk v₁ + FreeBimod.mk v₂)) =
      (r ⊗ₜ[k] (1 : Γᵐᵒᵖ)) * freeBimodEquivEnv (FreeBimod.mk v₁ + FreeBimod.mk v₂)
    rw [smul_add, map_add, map_add, mul_add, h₁, h₂]

theorem freeBimodEquivEnv_smul_right (s : Γᵐᵒᵖ) (x : FreeBimod k Γ) :
    freeBimodEquivEnv (k := k) (Γ := Γ) (s • x) =
      ((1 : Γ) ⊗ₜ[k] s) * freeBimodEquivEnv (k := k) (Γ := Γ) x := by
  cases x with | mk v =>
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[k] MulOpposite.op (b * s.unop) = ((1 : Γ) ⊗ₜ[k] s) * (a ⊗ₜ[k] MulOpposite.op b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MulOpposite.op_mul, MulOpposite.op_unop]
  | add v₁ v₂ h₁ h₂ =>
    change freeBimodEquivEnv (s • (FreeBimod.mk v₁ + FreeBimod.mk v₂)) =
      ((1 : Γ) ⊗ₜ[k] s) * freeBimodEquivEnv (FreeBimod.mk v₁ + FreeBimod.mk v₂)
    rw [smul_add, map_add, map_add, mul_add, h₁, h₂]

/-- Every `Γ`-bimodule homomorphism `FreeBimod k Γ → Y` is determined by the image of `1 ⊗ₜ 1`. -/
noncomputable def freeBimodHomOfElem {Y : Type u} [AddCommGroup Y] [Module k Y]
    [Module Γ Y] [Module Γᵐᵒᵖ Y] [SMulCommClass Γ Γᵐᵒᵖ Y]
    [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] (y : Y) :
    BimodHom Γ (FreeBimod k Γ) Y :=
  let φ : (Γ ⊗[k] Γ) →ₗ[k] Y := TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun c => a • (MulOpposite.op c • y)
          map_add' := fun c₁ c₂ => by rw [MulOpposite.op_add, add_smul, smul_add]
          map_smul' := fun t c => by
            change a • (MulOpposite.op (t • c) • y) = t • (a • (MulOpposite.op c • y))
            rw [MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ t (MulOpposite.op c • y),
              ← algebraMap_smul Γ t (a • (MulOpposite.op c • y)), smul_smul, smul_smul,
              Algebra.commutes] }
      map_add' := fun a₁ a₂ => by ext c; exact add_smul a₁ a₂ _
      map_smul' := fun t a => by ext c; exact smul_assoc t a _ }
  { toFun := fun x => φ x.val
    map_add' := fun x₁ x₂ => map_add φ x₁.val x₂.val
    map_smul_left' := fun r x => by
      cases x with | mk v =>
      induction v using TensorProduct.inductionOn with
      | tmul a c =>
        change φ (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (a ⊗ₜ[k] c)) = r • φ (a ⊗ₜ[k] c)
        rw [TensorProduct.map_tmul]
        simp [φ, mul_smul]
      | add v₁ v₂ hv₁ hv₂ =>
        change φ (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (v₁ + v₂)) =
          r • φ (v₁ + v₂)
        rw [map_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hv₁ hv₂
    map_smul_right' := fun s x => by
      cases x with | mk v =>
      induction v using TensorProduct.inductionOn with
      | tmul a c =>
        change φ (TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) (a ⊗ₜ[k] c)) =
          s • φ (a ⊗ₜ[k] c)
        rw [TensorProduct.map_tmul]
        simp only [LinearMap.id_apply, LinearMap.mulRight_apply, φ, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [MulOpposite.op_mul, mul_smul, smul_comm, MulOpposite.op_unop]
      | add v₁ v₂ hv₁ hv₂ =>
        change φ (TensorProduct.map LinearMap.id (LinearMap.mulRight k s.unop) (v₁ + v₂)) =
          s • φ (v₁ + v₂)
        rw [map_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hv₁ hv₂ }

end BimodHomAPI

section DualBasis

variable {Γ : Type u} [Ring Γ]

/-- A finitely generated projective left `Γ`-module admits a finite dual basis: elements `b i : M`
and left `Γ`-linear functionals `f i : M →ₗ[Γ] Γ` with `∑ i, f i x • b i = x` for all `x : M`. -/
theorem exists_finite_left_dualBasis {M : Type u} [AddCommGroup M] [Module Γ M]
    [Module.Finite Γ M] [Module.Projective Γ M] :
    ∃ (d : ℕ) (b : Fin d → M) (f : Fin d → (M →ₗ[Γ] Γ)),
      ∀ x : M, ∑ i : Fin d, f i x • b i = x := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Γ) (M := M)
  let d := s.card
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let b : Fin d → M := fun i => (e i).1
  let p : (Fin d → Γ) →ₗ[Γ] M :=
    { toFun := fun v => ∑ i, v i • b i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp [Finset.smul_sum, smul_smul] }
  have hp : Function.Surjective p := by
    intro x
    have hx : x ∈ Submodule.span Γ (s : Set M) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => c (e i), ?_⟩
    simp only [p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype c (fun i a => a • (i : M)) (fun _ => zero_smul Γ _)]
    exact Fintype.sum_equiv e (fun i => c (e i) • (e i).1) (fun a => c a • (a : M)) fun _ => rfl
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine ⟨d, b, fun i => (LinearMap.proj i).comp sec, fun x => ?_⟩
  have hx := LinearMap.congr_fun hsec x
  simpa [p] using hx

/-- A finitely generated projective right `Γ`-module (i.e. left `Γᵐᵒᵖ`-module) admits a finite
right dual basis: elements `m i : M` and right `Γ`-linear functionals `g i : M →ₗ[Γᵐᵒᵖ] Γ` with
`∑ i, op (g i x) • m i = x`. -/
theorem exists_finite_right_dualBasis {M : Type u} [AddCommGroup M] [Module Γᵐᵒᵖ M]
    [Module.Finite Γᵐᵒᵖ M] [Module.Projective Γᵐᵒᵖ M] :
    ∃ (d : ℕ) (m : Fin d → M) (g : Fin d → (M →ₗ[Γᵐᵒᵖ] Γᵐᵒᵖ)),
      ∀ x : M, ∑ i : Fin d, g i x • m i = x :=
  exists_finite_left_dualBasis (Γ := Γᵐᵒᵖ) (M := M)

end DualBasis

end ExactCategoriesProjectiveInjective.Bimodule
