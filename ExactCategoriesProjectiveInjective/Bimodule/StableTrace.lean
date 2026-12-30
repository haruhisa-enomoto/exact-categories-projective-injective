module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import ExactCategoriesProjectiveInjective.Bimodule.ProjectiveTrace

/-!
# Stable invariance of the bimodule trace difference

This file proves that for a split finite-dimensional `k`-algebra `Γ` over any field `k`:
1. Every elementary projective bimodule `(Γ p_a) ⊗_k (p_b Γ)` satisfies
   `tr(leftMatrix D B) = dim_k (p_b Γ p_a) = tr(rightMatrix D B)`.
2. Every bimodule direct summand of a finite free bimodule `Fin d → FreeBimod k Γ` has equal
   left and right transition matrix traces (via Krull–Schmidt over the enveloping algebra
   `Γ ⊗_k Γᵐᵒᵖ` using local corners of `e_a ⊗ e_bᵒᵖ`).
3. Any stably invertible bimodule homomorphism `f : B₁ → B₂` satisfies
   `tr(leftMatrix D B₁) - tr(rightMatrix D B₁) = tr(leftMatrix D B₂) - tr(rightMatrix D B₂)`.
-/

@[expose] public section

open scoped TensorProduct Matrix
open scoped ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u

section ElemProjBimod

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

private theorem zero_ne_one' {k : Type*} [Field k] : (0 : k) ≠ 1 :=
  zero_ne_one

private theorem finrank_zero_of_subsingleton' {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] [Subsingleton M] : Module.finrank k M = 0 :=
  Module.finrank_zero_of_subsingleton

/-- Elementary projective `Γ`-bimodule `(Γ e₁) ⊗_k (e₂ Γ)` associated to elements `e₁, e₂ ∈ Γ`. -/
structure ElemProjBimod (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ] (e₁ e₂ : Γ) where
  val : (Ideal.span {e₁} : Ideal Γ) ⊗[k] (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)

namespace ElemProjBimod

variable {e₁ e₂ : Γ}

@[ext] theorem ext {x y : ElemProjBimod k Γ e₁ e₂} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h

instance : AddCommGroup (ElemProjBimod k Γ e₁ e₂) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

instance : Module k (ElemProjBimod k Γ e₁ e₂) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul k x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul k x.val)

/-- `k`-linear equivalence `ElemProjBimod k Γ e₁ e₂ ≃ₗ[k] (Γ e₁) ⊗_k (e₂ Γ)`. -/
def equiv :
    ElemProjBimod k Γ e₁ e₂ ≃ₗ[k]
      ((Ideal.span {e₁} : Ideal Γ) ⊗[k] (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)) where
  toFun := ElemProjBimod.val
  invFun := ElemProjBimod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite k Γ] : Module.Finite k (ElemProjBimod k Γ e₁ e₂) :=
  Module.Finite.equiv (equiv (k := k) (Γ := Γ) (e₁ := e₁) (e₂ := e₂)).symm

/-- Left `Γ`-action on `ElemProjBimod k Γ e₁ e₂` via the left tensor factor. -/
noncomputable instance : Module Γ (ElemProjBimod k Γ e₁ e₂) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul Γ x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul Γ x.val)

/-- Right `Γ`-action (i.e. left `Γᵐᵒᵖ`-action) on `(Γ e₁) ⊗_k (e₂ Γ)` via the right tensor factor. -/
noncomputable def rightActionHom (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (e₁ e₂ : Γ) :
    Γᵐᵒᵖ →+* Module.End k ((Ideal.span {e₁} : Ideal Γ) ⊗[k] (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)) where
  toFun r := TensorProduct.map LinearMap.id
    { toFun := fun y => r • y
      map_add' := fun y₁ y₂ => smul_add r y₁ y₂
      map_smul' := fun c y => (smul_comm c r y).symm }
  map_one' := TensorProduct.ext' fun x y => by simp
  map_mul' r s := TensorProduct.ext' fun x y => by simp [mul_smul]
  map_zero' := TensorProduct.ext' fun x y => by simp
  map_add' r s := TensorProduct.ext' fun x y => by simp [add_smul, TensorProduct.tmul_add]

noncomputable instance : Module Γᵐᵒᵖ (ElemProjBimod k Γ e₁ e₂) where
  smul r x := ⟨rightActionHom k Γ e₁ e₂ r x.val⟩
  one_smul x := ext (by
    change rightActionHom k Γ e₁ e₂ 1 x.val = x.val
    rw [map_one]; rfl)
  mul_smul r s x := ext (by
    change rightActionHom k Γ e₁ e₂ (r * s) x.val =
      rightActionHom k Γ e₁ e₂ r (rightActionHom k Γ e₁ e₂ s x.val)
    rw [map_mul]; rfl)
  smul_zero r := ext (map_zero _)
  smul_add r x y := ext (map_add _ x.val y.val)
  add_smul r s x := ext (by
    change rightActionHom k Γ e₁ e₂ (r + s) x.val =
      rightActionHom k Γ e₁ e₂ r x.val + rightActionHom k Γ e₁ e₂ s x.val
    rw [map_add]; rfl)
  zero_smul x := ext (by
    change rightActionHom k Γ e₁ e₂ 0 x.val = 0
    rw [map_zero]; rfl)

theorem right_smul_tmul (r : Γᵐᵒᵖ)
    (x : (Ideal.span {e₁} : Ideal Γ)) (y : (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)) :
    r • ElemProjBimod.mk (x ⊗ₜ[k] y) = ElemProjBimod.mk (x ⊗ₜ[k] (r • y)) := rfl

theorem left_smul_tmul (r : Γ)
    (x : (Ideal.span {e₁} : Ideal Γ)) (y : (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)) :
    r • ElemProjBimod.mk (x ⊗ₜ[k] y) = ElemProjBimod.mk ((r • x) ⊗ₜ[k] y) := rfl

instance : SMulCommClass Γ Γᵐᵒᵖ (ElemProjBimod k Γ e₁ e₂) := by
  refine ⟨fun r s ⟨z⟩ => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add z₁ z₂ h₁ h₂ =>
    change r • s • (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂) =
      s • r • (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂)
    rw [smul_add, smul_add, smul_add, smul_add, h₁, h₂]

instance : IsScalarTower k Γ (ElemProjBimod k Γ e₁ e₂) :=
  ⟨fun c r ⟨z⟩ => ext (smul_assoc c r z)⟩

instance : IsScalarTower k Γᵐᵒᵖ (ElemProjBimod k Γ e₁ e₂) := by
  refine ⟨fun c s ⟨z⟩ => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    change ElemProjBimod.mk (x ⊗ₜ[k] ((c • s) • y)) =
      ElemProjBimod.mk (c • (x ⊗ₜ[k] (s • y)))
    rw [smul_assoc, TensorProduct.tmul_smul]
  | add z₁ z₂ h₁ h₂ =>
    change (c • s) • (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂) =
      c • s • (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂)
    rw [smul_add, smul_add, smul_add, h₁, h₂]

/-- Swap bimodule isomorphism `BimodOp (ElemProjBimod k Γ e₁ e₂) ≃ ElemProjBimod k Γᵐᵒᵖ (op e₂) (op e₁)`. -/
noncomputable def opEquiv (e₁ e₂ : Γ) :
    BimodEquiv Γᵐᵒᵖ (BimodOp (ElemProjBimod k Γ e₁ e₂))
      (ElemProjBimod k Γᵐᵒᵖ (MulOpposite.op e₂) (MulOpposite.op e₁)) := by
  let eL : (Ideal.span {e₁} : Ideal Γ) ≃ₗ[k] (Ideal.span {MulOpposite.op (MulOpposite.op e₁)} : Ideal (Γᵐᵒᵖ)ᵐᵒᵖ) :=
    { toFun := fun x => ⟨MulOpposite.op (MulOpposite.op x.1), by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
        rw [Ideal.mem_span_singleton']
        refine ⟨MulOpposite.op (MulOpposite.op r), ?_⟩
        change MulOpposite.op (MulOpposite.op r) * MulOpposite.op (MulOpposite.op e₁) =
          MulOpposite.op (MulOpposite.op x.1)
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hr]⟩
      invFun := fun y => ⟨y.1.unop.unop, by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
        rw [Ideal.mem_span_singleton']
        exact ⟨r.unop.unop, by
          have := congrArg (fun z : (Γᵐᵒᵖ)ᵐᵒᵖ => z.unop.unop) hr
          simpa using this⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eK : BimodOp (ElemProjBimod k Γ e₁ e₂) ≃ₗ[k]
      ElemProjBimod k Γᵐᵒᵖ (MulOpposite.op e₂) (MulOpposite.op e₁) :=
    ((BimodOp.equiv (k := k)).trans (ElemProjBimod.equiv (k := k) (Γ := Γ) (e₁ := e₁) (e₂ := e₂))).trans
      (((TensorProduct.comm k (Ideal.span {e₁} : Ideal Γ) (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)).trans
        (TensorProduct.congr (LinearEquiv.refl k (Ideal.span {MulOpposite.op e₂} : Ideal Γᵐᵒᵖ)) eL)).trans
        (ElemProjBimod.equiv (k := k) (Γ := Γᵐᵒᵖ) (e₁ := MulOpposite.op e₂) (e₂ := MulOpposite.op e₁)).symm)
  exact
    { toFun := eK
      invFun := eK.symm
      left_inv := eK.left_inv
      right_inv := eK.right_inv
      map_add' := eK.map_add'
      map_smul_left' := fun r ⟨⟨z⟩⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          change eK (r • (BimodOp.mk (ElemProjBimod.mk z₁) + BimodOp.mk (ElemProjBimod.mk z₂))) =
            r • eK (BimodOp.mk (ElemProjBimod.mk z₁) + BimodOp.mk (ElemProjBimod.mk z₂))
          rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      map_smul_right' := fun r ⟨⟨z⟩⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          change eK (r • (BimodOp.mk (ElemProjBimod.mk z₁) + BimodOp.mk (ElemProjBimod.mk z₂))) =
            r • eK (BimodOp.mk (ElemProjBimod.mk z₁) + BimodOp.mk (ElemProjBimod.mk z₂))
          rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

end ElemProjBimod

/-- Trace of `leftMatrix` on an elementary projective bimodule `ElemProjBimod k Γ (D.p a) (D.p b)`:
it equals `dim_k ((D.p b) Γ (D.p a))`. -/
theorem SplitData.trace_leftMatrix_elemProjBimod [Module.Finite k Γ] (D : SplitData k Γ)
    (a b : Fin D.m) :
    Matrix.trace (D.leftMatrix (ElemProjBimod k Γ (D.p a) (D.p b))) =
      (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
        (M := (Ideal.span {MulOpposite.op (D.p b)} : Ideal Γᵐᵒᵖ)) (D.p a)) : ℤ) := by
  let P₁ := (Ideal.span {D.p a} : Ideal Γ)
  let P₂ := (Ideal.span {MulOpposite.op (D.p b)} : Ideal Γᵐᵒᵖ)
  have hdiag : ∀ i : Fin D.m,
      D.leftMatrix (ElemProjBimod k Γ (D.p a) (D.p b)) i i =
        if i = a then (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i)) : ℤ)
        else 0 := by
    intro i
    let eR := SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p a)
    let bilAux (m : SplitSimpleRight D i) : (P₁ ⊗[k] P₂) →ₗ[k] (eR ⊗[k] P₂) :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun y =>
                (⟨MulOpposite.op x.1 • m, by
                  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
                  exact ⟨MulOpposite.op r • m, by
                    change MulOpposite.op (D.p a) • (MulOpposite.op r • m) = MulOpposite.op x.1 • m
                    rw [smul_smul, ← MulOpposite.op_mul, hr]⟩⟩ : eR) ⊗ₜ[k] y
              map_add' := fun y₁ y₂ => TensorProduct.tmul_add _ y₁ y₂
              map_smul' := fun c y => TensorProduct.tmul_smul c _ y }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change (⟨MulOpposite.op (x₁.1 + x₂.1) • m, _⟩ : eR) ⊗ₜ[k] y =
              (⟨MulOpposite.op x₁.1 • m, _⟩ : eR) ⊗ₜ[k] y + (⟨MulOpposite.op x₂.1 • m, _⟩ : eR) ⊗ₜ[k] y
            rw [← TensorProduct.add_tmul]; congr 1; apply Subtype.ext
            change MulOpposite.op (x₁.1 + x₂.1) • m = MulOpposite.op x₁.1 • m + MulOpposite.op x₂.1 • m
            rw [MulOpposite.op_add, add_smul]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change (⟨MulOpposite.op (c • x.1) • m, _⟩ : eR) ⊗ₜ[k] y =
              c • ((⟨MulOpposite.op x.1 • m, _⟩ : eR) ⊗ₜ[k] y)
            have hsub : (⟨MulOpposite.op (c • x.1) • m, by
                obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (c • x).2
                exact ⟨MulOpposite.op r • m, by
                  change MulOpposite.op (D.p a) • (MulOpposite.op r • m) = MulOpposite.op (c • x.1) • m
                  rw [smul_smul, ← MulOpposite.op_mul, hr]; rfl⟩⟩ : eR) =
                c • (⟨MulOpposite.op x.1 • m, by
                  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
                  exact ⟨MulOpposite.op r • m, by
                    change MulOpposite.op (D.p a) • (MulOpposite.op r • m) = MulOpposite.op x.1 • m
                    rw [smul_smul, ← MulOpposite.op_mul, hr]⟩⟩ : eR) := by
              apply Subtype.ext
              change MulOpposite.op (c • x.1) • m = c • (MulOpposite.op x.1 • m)
              rw [MulOpposite.op_smul, smul_assoc]
            rw [hsub, TensorProduct.smul_tmul'] }
    let bil : SplitSimpleRight D i →ₗ[k] ElemProjBimod k Γ (D.p a) (D.p b) →ₗ[k] (eR ⊗[k] P₂) :=
      { toFun := fun m => (bilAux m).comp (ElemProjBimod.equiv (k := k) (Γ := Γ) (e₁ := D.p a) (e₂ := D.p b)).toLinearMap
        map_add' := fun m₁ m₂ => by
          apply LinearMap.ext; rintro ⟨z⟩
          change bilAux (m₁ + m₂) z = bilAux m₁ z + bilAux m₂ z
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            change (⟨MulOpposite.op x.1 • (m₁ + m₂), _⟩ : eR) ⊗ₜ[k] y =
              (⟨MulOpposite.op x.1 • m₁, _⟩ : eR) ⊗ₜ[k] y + (⟨MulOpposite.op x.1 • m₂, _⟩ : eR) ⊗ₜ[k] y
            rw [← TensorProduct.add_tmul]; congr 1; apply Subtype.ext; exact smul_add _ m₁ m₂
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
        map_smul' := fun c m => by
          apply LinearMap.ext; rintro ⟨z⟩
          change bilAux (c • m) z = c • bilAux m z
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            change (⟨MulOpposite.op x.1 • (c • m), _⟩ : eR) ⊗ₜ[k] y =
              c • ((⟨MulOpposite.op x.1 • m, _⟩ : eR) ⊗ₜ[k] y)
            have hsub : (⟨MulOpposite.op x.1 • (c • m), by
                obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
                exact ⟨MulOpposite.op r • (c • m), by
                  change MulOpposite.op (D.p a) • (MulOpposite.op r • (c • m)) = MulOpposite.op x.1 • (c • m)
                  rw [smul_smul, ← MulOpposite.op_mul, hr]⟩⟩ : eR) =
                c • (⟨MulOpposite.op x.1 • m, by
                  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
                  exact ⟨MulOpposite.op r • m, by
                    change MulOpposite.op (D.p a) • (MulOpposite.op r • m) = MulOpposite.op x.1 • m
                    rw [smul_smul, ← MulOpposite.op_mul, hr]⟩⟩ : eR) := by
              apply Subtype.ext; exact smul_comm _ c m
            rw [hsub, TensorProduct.smul_tmul']
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂] }
    let toF : BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b)) →ₗ[k]
        (eR ⊗[k] P₂) :=
      balancedLift bil fun m r ⟨z⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          change (⟨MulOpposite.op x.1 • (MulOpposite.op r • m), _⟩ : eR) ⊗ₜ[k] y =
            (⟨MulOpposite.op (r * x.1) • m, _⟩ : eR) ⊗ₜ[k] y
          congr 1; apply Subtype.ext
          change MulOpposite.op x.1 • (MulOpposite.op r • m) = MulOpposite.op (r * x.1) • m
          rw [smul_smul, ← MulOpposite.op_mul]
        | add z₁ z₂ h₁ h₂ =>
          change bil (MulOpposite.op r • m) (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂) =
            bil m (r • (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂))
          rw [smul_add, map_add, map_add, h₁, h₂]
    let invF : (eR ⊗[k] P₂) →ₗ[k]
        BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b)) :=
      TensorProduct.lift
        { toFun := fun v =>
            { toFun := fun y => BalancedTensor.tmul v.1
                (ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y))
              map_add' := fun y₁ y₂ => by
                have hadd : ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] (y₁ + y₂)) =
                    ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y₁) +
                    ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y₂) :=
                  ElemProjBimod.ext (TensorProduct.tmul_add _ y₁ y₂)
                rw [hadd, tmul_add_right]
              map_smul' := fun c y => by
                have hsm : ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] (c • y)) =
                    c • ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y) :=
                  ElemProjBimod.ext (TensorProduct.tmul_smul c _ y)
                change BalancedTensor.tmul v.1 (ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] (c • y))) =
                  c • BalancedTensor.tmul v.1 (ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y))
                rw [hsm, tmul_smul_right] }
          map_add' := fun v₁ v₂ => LinearMap.ext fun y => tmul_add_left v₁.1 v₂.1 _
          map_smul' := fun c v => LinearMap.ext fun y => tmul_smul_left c v.1 _ }
    let eTens : BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b)) ≃ₗ[k]
        (eR ⊗[k] P₂) :=
      LinearEquiv.ofLinearMap toF invF
        (by
          apply TensorProduct.ext'; rintro ⟨_, ⟨m, rfl⟩⟩ y
          change (⟨MulOpposite.op (D.p a) • (MulOpposite.op (D.p a) • m), _⟩ : eR) ⊗ₜ[k] y = _
          congr 1; apply Subtype.ext
          change MulOpposite.op (D.p a) • (MulOpposite.op (D.p a) • m) = MulOpposite.op (D.p a) • m
          rw [smul_smul, ← MulOpposite.op_mul, (D.p_idem a).eq])
        (by
          apply balancedTensor_linearMap_ext; intro m ⟨z⟩
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
            change BalancedTensor.tmul (MulOpposite.op x.1 • m)
              (ElemProjBimod.mk ((⟨D.p a, Ideal.subset_span rfl⟩ : P₁) ⊗ₜ[k] y)) =
              BalancedTensor.tmul m (ElemProjBimod.mk (x ⊗ₜ[k] y))
            rw [tmul_balanced]
            congr 1; apply ElemProjBimod.ext
            change (x.1 • (⟨D.p a, Ideal.subset_span rfl⟩ : P₁)) ⊗ₜ[k] y = x ⊗ₜ[k] y
            congr 1; apply Subtype.ext
            change x.1 * D.p a = x.1
            rw [← hr, mul_assoc, (D.p_idem a).eq]
          | add z₁ z₂ h₁ h₂ =>
            change (invF ∘ₗ toF) (BalancedTensor.tmul m (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂)) =
              BalancedTensor.tmul m (ElemProjBimod.mk z₁ + ElemProjBimod.mk z₂)
            rw [tmul_add_right, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
    let act (r : Γᵐᵒᵖ) : (eR ⊗[k] P₂) →ₗ[k] (eR ⊗[k] P₂) :=
      TensorProduct.map LinearMap.id
        { toFun := fun y => r • y
          map_add' := fun y₁ y₂ => smul_add r y₁ y₂
          map_smul' := fun c y => (smul_comm c r y).symm }
    have heTens_act : ∀ (r : Γᵐᵒᵖ)
        (z : BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b))),
        eTens (r • z) = act r (eTens z) := by
      intro r z
      induction z using balancedTensor_inductionOn with
      | tmul m w =>
        obtain ⟨u⟩ := w
        induction u using TensorProduct.inductionOn with
        | tmul x y => rfl
        | add u₁ u₂ h₁ h₂ =>
          change eTens (r • BalancedTensor.tmul m (ElemProjBimod.mk u₁ + ElemProjBimod.mk u₂)) =
            act r (eTens (BalancedTensor.tmul m (ElemProjBimod.mk u₁ + ElemProjBimod.mk u₂)))
          rw [tmul_add_right, smul_add, map_add, h₁, h₂, map_add, map_add]
      | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, map_add]
    let pr : P₂ →ₗ[k] SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i) :=
      { toFun := fun y => ⟨MulOpposite.op (D.p i) • y, ⟨y, rfl⟩⟩
        map_add' := fun y₁ y₂ => Subtype.ext (smul_add _ y₁ y₂)
        map_smul' := fun c y => Subtype.ext (smul_comm _ c y) }
    let inc : SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i) →ₗ[k] P₂ :=
      Submodule.subtype _
    let eP : SplitSimpleRight.rightPeirce (k := k)
        (M := BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b))) (D.p i) ≃ₗ[k]
        (eR ⊗[k] SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i)) :=
      { toFun := fun v => TensorProduct.map LinearMap.id pr (eTens v.1)
        invFun := fun w => ⟨eTens.symm (TensorProduct.map LinearMap.id inc w), by
          refine ⟨eTens.symm (TensorProduct.map LinearMap.id inc w), ?_⟩
          apply eTens.injective
          change eTens (MulOpposite.op (D.p i) • eTens.symm (TensorProduct.map LinearMap.id inc w)) =
            eTens (eTens.symm (TensorProduct.map LinearMap.id inc w))
          rw [heTens_act, eTens.apply_symm_apply]
          induction w using TensorProduct.inductionOn with
          | tmul v u =>
            obtain ⟨y, hy⟩ := u.2
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, act, LinearMap.coe_mk, AddHom.coe_mk,
              inc, Submodule.coe_subtype]
            congr 1
            have hy' : MulOpposite.op (D.p i) • y = u.1 := hy
            rw [← hy', smul_smul, ← MulOpposite.op_mul, (D.p_idem i).eq]
          | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]⟩
        left_inv := fun v => by
          apply Subtype.ext
          obtain ⟨z, hz⟩ := v.2
          apply eTens.injective
          rw [eTens.apply_symm_apply]
          have h1 : eTens v.1 = act (MulOpposite.op (D.p i)) (eTens z) := by
            rw [← heTens_act]; exact congrArg eTens hz.symm
          have hcomp : (TensorProduct.map LinearMap.id inc).comp (TensorProduct.map LinearMap.id pr) =
              act (MulOpposite.op (D.p i)) := TensorProduct.ext' fun _ _ => rfl
          change ((TensorProduct.map LinearMap.id inc).comp (TensorProduct.map LinearMap.id pr)) (eTens v.1) = eTens v.1
          rw [hcomp, h1]
          have hidem : (act (MulOpposite.op (D.p i))).comp (act (MulOpposite.op (D.p i))) =
              act (MulOpposite.op (D.p i)) := by
            apply TensorProduct.ext'; intro u y
            simp only [LinearMap.comp_apply, act, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            congr 1; rw [smul_smul, ← MulOpposite.op_mul, (D.p_idem i).eq]
          exact LinearMap.congr_fun hidem (eTens z)
        right_inv := fun w => by
          dsimp only
          rw [eTens.apply_symm_apply]
          induction w using TensorProduct.inductionOn with
          | tmul v u =>
            obtain ⟨y, hy⟩ := u.2
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, pr, inc, LinearMap.coe_mk,
              AddHom.coe_mk, Submodule.coe_subtype]
            congr 1; apply Subtype.ext
            have hy' : MulOpposite.op (D.p i) • y = u.1 := hy
            change MulOpposite.op (D.p i) • u.1 = u.1
            rw [← hy', smul_smul, ← MulOpposite.op_mul, (D.p_idem i).eq]
          | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        map_add' := fun v₁ v₂ => by simp
        map_smul' := fun c v => by simp }
    change (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
        (M := BalancedTensor k Γ (SplitSimpleRight D i) (ElemProjBimod k Γ (D.p a) (D.p b))) (D.p i)) : ℤ) = _
    rw [eP.finrank_eq]
    by_cases hia : i = a
    · subst hia
      have h1 : Module.finrank k eR = 1 := by
        simpa [eR] using SplitSimpleRight.finrank_rightPeirce_simpleRight D i i
      let eR1 : eR ≃ₗ[k] k :=
        (Module.finBasisOfFinrankEq k eR h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) k k)
      let eTot : (eR ⊗[k] SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i)) ≃ₗ[k]
          SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i) :=
        (TensorProduct.congr eR1 (LinearEquiv.refl k _)).trans (TensorProduct.lid k _)
      rw [eTot.finrank_eq]
      simp only [↓reduceIte]
    · have h0 : Module.finrank k eR = 0 := by
        have := SplitSimpleRight.finrank_rightPeirce_simpleRight D i a
        simpa [eR, hia] using this
      have hsubR : Subsingleton eR := Module.finrank_zero_iff.mp h0
      have hsubT : Subsingleton (eR ⊗[k] SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i)) := by
        have hzero : ∀ w : eR ⊗[k] SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p i), w = 0 := fun w => by
          induction w using TensorProduct.inductionOn with
          | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
          | add w₁ w₂ h₁ h₂ => rw [h₁, h₂, add_zero]
        exact ⟨fun w₁ w₂ => (hzero w₁).trans (hzero w₂).symm⟩
      rw [finrank_zero_of_subsingleton']
      simp only [hia, ↓reduceIte]; rfl
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_ite_eq']
  simp; rfl

/-- Every elementary projective bimodule `ElemProjBimod k Γ (D.p a) (D.p b)` has equal left and
right transition matrix traces. -/
theorem SplitData.trace_leftMatrix_eq_rightMatrix_of_elemProj [Module.Finite k Γ] (D : SplitData k Γ)
    (a b : Fin D.m) :
    Matrix.trace (D.leftMatrix (ElemProjBimod k Γ (D.p a) (D.p b))) =
      Matrix.trace (D.rightMatrix (ElemProjBimod k Γ (D.p a) (D.p b))) := by
  rw [D.trace_leftMatrix_elemProjBimod a b]
  unfold SplitData.rightMatrix
  rw [D.op.leftMatrix_of_bimodEquiv (ElemProjBimod.opEquiv (D.p a) (D.p b))]
  change _ = Matrix.trace (D.op.leftMatrix (ElemProjBimod k Γᵐᵒᵖ (D.op.p b) (D.op.p a)))
  rw [D.op.trace_leftMatrix_elemProjBimod b a]
  let P₂ := (Ideal.span {MulOpposite.op (D.p b)} : Ideal Γᵐᵒᵖ)
  let Q₂ := (Ideal.span {MulOpposite.op (D.op.p a)} : Ideal (Γᵐᵒᵖ)ᵐᵒᵖ)
  let eCorner : SplitSimpleRight.rightPeirce (k := k) (M := P₂) (D.p a) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := Q₂) (D.op.p b) :=
    { toFun := fun v => ⟨⟨MulOpposite.op (MulOpposite.op v.1.1.unop), by
        obtain ⟨y, hy⟩ := v.2
        have hy' : MulOpposite.op (D.p a) * y.1 = v.1.1 := congrArg Subtype.val hy
        rw [Ideal.mem_span_singleton']
        refine ⟨MulOpposite.op (MulOpposite.op y.1.unop), ?_⟩
        change MulOpposite.op (MulOpposite.op y.1.unop) * MulOpposite.op (MulOpposite.op (D.p a)) =
          MulOpposite.op (MulOpposite.op v.1.1.unop)
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
        congr 2
        have := congrArg MulOpposite.unop hy'
        simpa using this⟩, by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp v.1.2
        obtain ⟨y, hy⟩ := v.2
        have hy' : MulOpposite.op (D.p a) * y.1 = v.1.1 := congrArg Subtype.val hy
        refine ⟨⟨MulOpposite.op (MulOpposite.op (r.unop * D.p a)), by
          rw [Ideal.mem_span_singleton']
          exact ⟨MulOpposite.op (MulOpposite.op r.unop), rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change MulOpposite.op (MulOpposite.op (D.p b)) * MulOpposite.op (MulOpposite.op (r.unop * D.p a)) =
          MulOpposite.op (MulOpposite.op v.1.1.unop)
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
        congr 2
        have h1 : v.1.1.unop = D.p b * r.unop := by
          have := congrArg MulOpposite.unop hr; simpa using this.symm
        have h2 : v.1.1.unop * D.p a = v.1.1.unop := by
          have hy'' : v.1.1.unop = y.1.unop * D.p a := by
            have := congrArg MulOpposite.unop hy'; simpa using this.symm
          rw [hy'', mul_assoc, (D.p_idem a).eq]
        rw [← mul_assoc, ← h1, h2]⟩
      invFun := fun w => ⟨⟨MulOpposite.op w.1.1.unop.unop, by
        obtain ⟨y, hy⟩ := w.2
        have hy' : MulOpposite.op (D.op.p b) * y.1 = w.1.1 := congrArg Subtype.val hy
        rw [Ideal.mem_span_singleton']
        refine ⟨MulOpposite.op y.1.unop.unop, ?_⟩
        have hu : w.1.1.unop.unop = D.p b * y.1.unop.unop := by
          have := congrArg (fun z : (Γᵐᵒᵖ)ᵐᵒᵖ => z.unop.unop) hy'
          simpa [SplitData.op] using this.symm
        rw [hu, MulOpposite.op_mul]⟩, by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp w.1.2
        obtain ⟨y, hy⟩ := w.2
        have hy' : MulOpposite.op (D.op.p b) * y.1 = w.1.1 := congrArg Subtype.val hy
        refine ⟨⟨MulOpposite.op (D.p b * r.unop.unop), by
          rw [Ideal.mem_span_singleton']
          exact ⟨MulOpposite.op r.unop.unop, by rw [← MulOpposite.op_mul]⟩⟩, ?_⟩
        apply Subtype.ext
        change MulOpposite.op (D.p a) * MulOpposite.op (D.p b * r.unop.unop) =
          MulOpposite.op w.1.1.unop.unop
        rw [← MulOpposite.op_mul]
        congr 1
        have h1 : w.1.1.unop.unop = r.unop.unop * D.p a := by
          have := congrArg (fun z : (Γᵐᵒᵖ)ᵐᵒᵖ => z.unop.unop) hr
          simpa [SplitData.op] using this.symm
        have h2 : D.p b * w.1.1.unop.unop = w.1.1.unop.unop := by
          have hy'' : w.1.1.unop.unop = D.p b * y.1.unop.unop := by
            have := congrArg (fun z : (Γᵐᵒᵖ)ᵐᵒᵖ => z.unop.unop) hy'
            simpa [SplitData.op] using this.symm
          rw [hy'', ← mul_assoc, (D.p_idem b).eq]
        rw [mul_assoc, ← h1, h2]⟩
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; rfl }
  exact congrArg Nat.cast eCorner.finrank_eq

end ElemProjBimod

/-! ### Projective bimodules and stable invariance -/

section StableInvariance

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Local idempotent decomposition of `1 ∈ Γ` compatible with `SplitData k Γ`. -/
theorem SplitData.exists_local_idempotents [Module.Finite k Γ] (D : SplitData k Γ) :
    ∃ (N : ℕ) (e : Fin N → Γ) (he : CompleteOrthogonalIdempotents e)
      (blk : Fin N → Fin D.m),
      (∀ a, IsLocalRing (he.idem a).Corner) ∧
      (∀ a, Nonempty ((Ideal.span {e a} : Ideal Γ) ≃ₗ[Γ] (Ideal.span {D.p (blk a)} : Ideal Γ))) ∧
      (∀ b, Nonempty ((Ideal.span {MulOpposite.op (e b)} : Ideal Γᵐᵒᵖ) ≃ₗ[Γᵐᵒᵖ]
        (Ideal.span {D.op.p (blk b)} : Ideal Γᵐᵒᵖ))) ∧
      (∀ a (x : Γ), ∃ c : k, e a * x * e a - c • e a ∈ Ring.jacobson Γ) := by
  classical
  have : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  have : IsSemiprimaryRing Γ := inferInstance
  have : TauCeti.IsSemiperfectRing Γ := TauCeti.IsSemiperfectRing.of_finite k Γ
  obtain ⟨N, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := Γ)
  let π := D.wed.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson Γ))
  have hisLocal_of_surj : ∀ {R S : Type u} [Ring R] [Ring S] [IsLocalRing R] [Nontrivial S]
      (f : R →+* S), Function.Surjective f → IsLocalRing S := fun f hf =>
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => by
      obtain ⟨x, rfl⟩ := hf y
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
      · exact Or.inl (hu.map f)
      · exact Or.inr (by simpa [map_sub, map_one] using hu.map f)
  have hblk_data : ∀ a : Fin N, ∃ i : Fin D.m,
      (∀ j, j ≠ i → D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (e a)) j = 0) ∧
      Module.finrank k (LinearMap.range (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (e a)) i).mulVecLin) = 1 ∧
      (∀ x : Γ, ∃ c : k, e a * x * e a - c • e a ∈ Ring.jacobson Γ) := by
    intro a
    have hlocal_a : IsLocalRing (he.idem a).Corner := hloc a
    have hne0 : π (e a) ≠ 0 := by
      intro h0
      have hJ : e a ∈ Ring.jacobson Γ :=
        Ideal.Quotient.eq_zero_iff_mem.mp (D.wed.injective (h0.trans (map_zero D.wed).symm))
      have hunit : IsUnit (1 - e a) := by
        simpa [sub_eq_add_neg] using
          (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (x := e a)).mp hJ (-1)
      have he0 : e a = 0 := hunit.mul_right_eq_zero.mp (by rw [sub_mul, one_mul, (he.idem a).eq, sub_self])
      have htriv : Subsingleton (he.idem a).Corner := ⟨fun x y => by
        apply Subtype.ext
        have hx := (he.idem a).mul_corner_val x; have hy := (he.idem a).mul_corner_val y
        rw [← hx, ← hy]; set xv := x.1; set yv := y.1; rw [he0, zero_mul, zero_mul]⟩
      exact not_subsingleton _ htriv
    have hloc_π : IsLocalRing ((he.idem a).map π.toRingHom).Corner := by
      have : Nontrivial ((he.idem a).map π.toRingHom).Corner :=
        ⟨⟨π (e a), ⟨π (e a), by dsimp; rw [← map_mul, ← map_mul, (he.idem a).eq, (he.idem a).eq]⟩⟩,
          0, fun h => hne0 (congrArg Subtype.val h)⟩
      exact hisLocal_of_surj ((he.idem a).cornerMap π.toNonUnitalRingHom)
        ((he.idem a).cornerMap_surjective π.toNonUnitalRingHom
          (D.wed.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)))
    obtain ⟨i, hi⟩ : ∃ i : Fin D.m, π (e a) i ≠ 0 := by
      by_contra! hall; exact hne0 (funext hall)
    have hproj_idem : ∀ r : Fin D.m, IsIdempotentElem (π (e a) r) := fun r =>
      (he.idem a).map ((Pi.evalRingHom _ r).comp π.toRingHom)
    have hzero : ∀ j, j ≠ i → π (e a) j = 0 := by
      intro j hji
      by_contra hj
      let idI : ((he.idem a).map π.toRingHom).Corner :=
        ⟨Pi.single i (π (e a) i), ⟨Pi.single i (π (e a) i), by
          dsimp; ext r; by_cases hr : r = i
          · subst hr; simp [Pi.single_eq_same, (hproj_idem r).eq]
          · simp [Pi.single_eq_of_ne hr]⟩⟩
      have hidI_ne0 : idI ≠ 0 := fun h => hi (by simpa [idI] using congrFun (congrArg Subtype.val h) i)
      have hidI_ne1 : idI ≠ 1 := fun h => hj (by
        simpa [idI, Pi.single_eq_of_ne hji] using (congrFun (congrArg Subtype.val h) j).symm)
      have hidI_idem : idI * idI = idI := by
        apply Subtype.ext; funext r; change (idI.1 r) * (idI.1 r) = idI.1 r
        by_cases hr : r = i
        · subst hr; simp [idI, (hproj_idem r).eq]
        · simp [idI, Pi.single_eq_of_ne hr]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self idI with hu | hu
      · exact hidI_ne1 (sub_eq_zero.mp (hu.mul_right_eq_zero.mp (by rw [mul_sub, mul_one, hidI_idem, sub_self]))).symm
      · exact hidI_ne0 (hu.mul_right_eq_zero.mp (by rw [sub_mul, one_mul, hidI_idem, sub_self]))
    have hloc_i : IsLocalRing (((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i)).Corner := by
      have : Nontrivial (((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i)).Corner :=
        ⟨⟨π (e a) i, ⟨π (e a) i, by
            change π (e a) i * π (e a) i * π (e a) i = π (e a) i
            rw [(hproj_idem i).eq, (hproj_idem i).eq]⟩⟩, 0,
          fun h => hi (congrArg Subtype.val h)⟩
      exact hisLocal_of_surj
        (((he.idem a).map π.toRingHom).cornerMap (Pi.evalRingHom _ i).toNonUnitalRingHom)
        (((he.idem a).map π.toRingHom).cornerMap_surjective (Pi.evalRingHom _ i).toNonUnitalRingHom
          (fun M => ⟨Pi.single (M := fun r => Matrix (Fin (D.d r)) (Fin (D.d r)) k) i M,
            Pi.single_eq_same (M := fun r => Matrix (Fin (D.d r)) (Fin (D.d r)) k) i M⟩))
    have hrank := (matrix_idempotent_rank_one_of_local_corner (π (e a) i) (hproj_idem i) hloc_i).1
    have hscalar : ∀ x : Γ, ∃ c : k, e a * x * e a - c • e a ∈ Ring.jacobson Γ := by
      intro x
      let M := π (e a) i
      obtain ⟨v, ⟨v₀, hv₀⟩, hv_val_ne⟩ : ∃ v ∈ LinearMap.range M.mulVecLin, v ≠ 0 := by
        by_contra! hall
        have hsub : Subsingleton (LinearMap.range M.mulVecLin) :=
          ⟨fun u w => Subtype.ext (by rw [hall u.1 u.2, hall w.1 w.2])⟩
        have h0 : Module.finrank k (LinearMap.range M.mulVecLin) = 0 :=
          finrank_zero_of_subsingleton'
        have h1 : Module.finrank k (LinearMap.range M.mulVecLin) = 1 := hrank
        omega
      have hMv : M.mulVec v = v := by
        rw [← hv₀]; change M.mulVec (M.mulVec v₀) = M.mulVec v₀
        rw [Matrix.mulVec_mulVec, (hproj_idem i).eq]
      have hspan : Submodule.span k {v} = LinearMap.range M.mulVecLin := by
        clear hloc_i hloc
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v₀, hv₀⟩)
          ((finrank_span_singleton hv_val_ne).trans hrank.symm)
      have hmem : (M * π x i * M).mulVec v ∈ Submodule.span k {v} := by
        rw [hspan]; exact ⟨(π x i * M).mulVec v, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨c, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply D.wed.injective
      rw [map_zero]
      change π (e a * x * e a - c • e a) = 0
      rw [map_sub, map_smul, sub_eq_zero]
      funext j
      by_cases hji : j = i
      · subst hji
        have hEqLin : (M * π x j * M).mulVecLin = (c • M).mulVecLin := by
          apply LinearMap.ext; intro w
          have hMw : M.mulVec w ∈ Submodule.span k {v} := by rw [hspan]; exact ⟨w, rfl⟩
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hMw
          change (M * π x j * M).mulVec w = (c • M).mulVec w
          calc (M * π x j * M).mulVec w
              = (M * π x j).mulVec (M.mulVec w) := by rw [← Matrix.mulVec_mulVec]
            _ = (M * π x j).mulVec (t • v) := by rw [ht]
            _ = t • (M * π x j).mulVec (M.mulVec v) := by rw [Matrix.mulVec_smul, hMv]
            _ = t • (M * π x j * M).mulVec v := by rw [Matrix.mulVec_mulVec]
            _ = t • (c • v) := by rw [hc]
            _ = c • (t • v) := smul_comm t c v
            _ = c • M.mulVec w := by rw [ht]
            _ = (c • M).mulVec w := by rw [Matrix.smul_mulVec]
        have hEqMat : M * π x j * M = c • M := by
          ext r s
          have h1 := congrFun (LinearMap.congr_fun hEqLin (Pi.single s 1)) r
          change (M * π x j * M).mulVec (Pi.single s 1) r = (c • M).mulVec (Pi.single s 1) r at h1
          simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
            Matrix.smul_apply, smul_eq_mul] using h1
        simpa [M, map_mul] using hEqMat
      · simp [map_mul, hzero j hji]
    exact ⟨i, hzero, hrank, hscalar⟩
  choose blk hblk_zero hblk_rank hblk_scalar using hblk_data
  have hL_iso : ∀ a : Fin N,
      Nonempty ((Ideal.span {e a} : Ideal Γ) ≃ₗ[Γ] (Ideal.span {D.p (blk a)} : Ideal Γ)) := fun a =>
    leftIdealEquiv_of_same_block D (e a) (he.idem a) (blk a) (hblk_zero a) (hblk_rank a)
  have hR_iso : ∀ b : Fin N,
      Nonempty ((Ideal.span {MulOpposite.op (e b)} : Ideal Γᵐᵒᵖ) ≃ₗ[Γᵐᵒᵖ]
        (Ideal.span {D.op.p (blk b)} : Ideal Γᵐᵒᵖ)) := fun b => by
    have hwedOp : ∀ (x : Γ) (j : Fin D.m),
        D.op.wed (Ideal.Quotient.mk (Ring.jacobson Γᵐᵒᵖ) (MulOpposite.op x)) j =
          (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x) j)ᵀ := fun x j => by
      unfold SplitData.op
      dsimp only
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk]
      rfl
    have hop_zero : ∀ j, j ≠ blk b →
        D.op.wed (Ideal.Quotient.mk (Ring.jacobson Γᵐᵒᵖ) (MulOpposite.op (e b))) j = 0 := fun j hjb => by
      rw [hwedOp, hblk_zero b j hjb, Matrix.transpose_zero]; rfl
    have hop_rank : Module.finrank k (LinearMap.range
        (D.op.wed (Ideal.Quotient.mk (Ring.jacobson Γᵐᵒᵖ) (MulOpposite.op (e b))) (blk b)).mulVecLin) = 1 := by
      rw [hwedOp]
      let M := D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (e b)) (blk b)
      have hM_idem : M * M = M := by
        have := congrFun (congrArg π (he.idem b).eq) (blk b)
        simpa [M, π, map_mul] using this
      obtain ⟨v, ⟨v₀, hv₀⟩, hv_val_ne⟩ : ∃ v ∈ LinearMap.range M.mulVecLin, v ≠ 0 := by
        by_contra! hall
        have hsub : Subsingleton (LinearMap.range M.mulVecLin) :=
          ⟨fun u w => Subtype.ext (by rw [hall u.1 u.2, hall w.1 w.2])⟩
        have h0 : Module.finrank k (LinearMap.range M.mulVecLin) = 0 :=
          finrank_zero_of_subsingleton'
        have h1 : Module.finrank k (LinearMap.range M.mulVecLin) = 1 := hblk_rank b
        omega
      have hMv : M.mulVec v = v := by
        rw [← hv₀]; change M.mulVec (M.mulVec v₀) = M.mulVec v₀
        rw [Matrix.mulVec_mulVec, hM_idem]
      have hspan : Submodule.span k {v} = LinearMap.range M.mulVecLin := by
        clear hloc
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v₀, hv₀⟩)
          ((finrank_span_singleton hv_val_ne).trans (hblk_rank b).symm)
      have hcol : ∀ j, ∃ c : k, M.mulVec (Pi.single j 1) = c • v := fun j => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; exact ⟨Pi.single j 1, rfl⟩)
        exact ⟨c, hc.symm⟩
      choose u hu using hcol
      have hM_eq : M = Matrix.vecMulVec v u := by
        ext r s
        have := congrFun (hu s) r
        simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, mul_comm] using this
      have huv : dotProduct u v = 1 := by
        have h1 : (Matrix.vecMulVec v u).mulVec v = (dotProduct u v) • v := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            mul_assoc, ← Finset.mul_sum]
          rw [mul_comm]
        rw [← hM_eq, hMv] at h1
        have h2 : (1 - dotProduct u v) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        rcases smul_eq_zero.mp h2 with h0 | h0
        · exact (sub_eq_zero.mp h0).symm
        · exact absurd h0 hv_val_ne
      have hu_ne : u ≠ 0 := fun h => by
        rw [h, zero_dotProduct] at huv
        exact zero_ne_one' huv
      have hMT : Mᵀ = Matrix.vecMulVec u v := by
        rw [hM_eq]; ext r s; simp [Matrix.vecMulVec_apply, mul_comm]
      have hMT_range : LinearMap.range Mᵀ.mulVecLin = Submodule.span k {u} := by
        apply le_antisymm
        · rintro _ ⟨w, rfl⟩
          change Mᵀ.mulVec w ∈ Submodule.span k {u}
          rw [hMT]
          refine Submodule.mem_span_singleton.mpr ⟨dotProduct v w, ?_⟩
          ext r
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            mul_assoc, ← Finset.mul_sum]
          rw [mul_comm]
        · rw [Submodule.span_singleton_le_iff_mem]
          refine ⟨u, ?_⟩
          change Mᵀ.mulVec u = u
          rw [hMT]
          ext r
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
          have hvu : ∑ i, v i * u i = 1 := by
            simpa only [dotProduct, mul_comm] using huv
          rw [hvu, mul_one]
      change Module.finrank k (LinearMap.range Mᵀ.mulVecLin) = 1
      rw [hMT_range, finrank_span_singleton hu_ne]
    exact leftIdealEquiv_of_same_block D.op (MulOpposite.op (e b)) ((he.idem b).op) (blk b) hop_zero hop_rank
  exact ⟨N, e, he, blk, hloc, hL_iso, hR_iso, hblk_scalar⟩

/-- Locality of corners `(e₁ ⊗ op e₂) (Γ ⊗_k Γᵐᵒᵖ) (e₁ ⊗ op e₂)` for nonzero idempotents whose
corners in `Γ` are scalar multiples of the idempotent modulo `J(Γ)`. -/
theorem envCorner_isLocalRing [Module.Finite k Γ]
    (e₁ e₂ : Γ) (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (he₁_ne : e₁ ≠ 0) (he₂_ne : e₂ ≠ 0)
    (hsc₁ : ∀ x : Γ, ∃ c : k, e₁ * x * e₁ - c • e₁ ∈ Ring.jacobson Γ)
    (hsc₂ : ∀ x : Γ, ∃ c : k, e₂ * x * e₂ - c • e₂ ∈ Ring.jacobson Γ) :
    let f : Γ ⊗[k] Γᵐᵒᵖ := e₁ ⊗ₜ[k] MulOpposite.op e₂
    have hf : IsIdempotentElem f := by
      change (e₁ ⊗ₜ[k] MulOpposite.op e₂) * (e₁ ⊗ₜ[k] MulOpposite.op e₂) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, he₁.eq, ← MulOpposite.op_mul, he₂.eq]
    IsLocalRing hf.Corner := by
  intro f hf
  have : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  have : IsSemiprimaryRing Γ := inferInstance
  obtain ⟨K, hK⟩ := IsSemiprimaryRing.isNilpotent (R := Γ)
  let E := Γ ⊗[k] Γᵐᵒᵖ
  let L₁ : Submodule k E := Submodule.span k { z : E | ∃ x ∈ Ring.jacobson Γ, ∃ y : Γᵐᵒᵖ, z = x ⊗ₜ[k] y }
  let L₂ : Submodule k E := Submodule.span k { z : E | ∃ x : Γ, ∃ y ∈ Ring.jacobson Γ, z = x ⊗ₜ[k] MulOpposite.op y }
  have hsup_nil : ∀ w ∈ L₁ ⊔ L₂, IsNilpotent w := by
    intro w hw
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
    clear hw
    let S₁ (t : ℕ) : Submodule k E :=
      Submodule.span k { z : E | ∃ x ∈ Ring.jacobson Γ ^ t, ∃ y : Γᵐᵒᵖ, z = x ⊗ₜ[k] y }
    let S₂ (t : ℕ) : Submodule k E :=
      Submodule.span k { z : E | ∃ x : Γ, ∃ y ∈ Ring.jacobson Γ ^ t, z = x ⊗ₜ[k] MulOpposite.op y }
    have hS₁_mul₁ : ∀ t z, z ∈ S₁ t → w₁ * z ∈ S₁ (t + 1) := by
      intro t z hz
      induction hw₁ using Submodule.span_induction with
      | mem _ h₁ =>
        rcases h₁ with ⟨x₁, hx₁, y₁, rfl⟩
        induction hz using Submodule.span_induction with
        | mem _ h₂ =>
          rcases h₂ with ⟨x₂, hx₂, y₂, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          refine Submodule.subset_span ⟨x₁ * x₂, ?_, y₁ * y₂, rfl⟩
          rw [Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul hx₁ hx₂
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    have hS₁_mul₂ : ∀ t z, z ∈ S₁ t → w₂ * z ∈ S₁ t := by
      clear hS₁_mul₁
      intro t z hz
      induction hw₂ using Submodule.span_induction with
      | mem _ h₁ =>
        rcases h₁ with ⟨x₁, y₁, _, rfl⟩
        induction hz using Submodule.span_induction with
        | mem _ h₂ =>
          rcases h₂ with ⟨x₂, hx₂, y₂, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact Submodule.subset_span ⟨x₁ * x₂, Ideal.mul_mem_left _ x₁ hx₂, MulOpposite.op y₁ * y₂, rfl⟩
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    have hS₂_mul₁ : ∀ t z, z ∈ S₂ t → w₁ * z ∈ S₂ t := by
      clear hS₁_mul₁ hS₁_mul₂
      intro t z hz
      induction hw₁ using Submodule.span_induction with
      | mem _ h₁ =>
        rcases h₁ with ⟨x₁, _, y₁, rfl⟩
        induction hz using Submodule.span_induction with
        | mem _ h₂ =>
          rcases h₂ with ⟨x₂, y₂, hy₂, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          refine Submodule.subset_span ⟨x₁ * x₂, y₂ * y₁.unop, (Ring.jacobson Γ ^ t).mul_mem_right y₁.unop hy₂, ?_⟩
          rw [MulOpposite.op_mul, MulOpposite.op_unop]
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    have hS₂_mul₂ : ∀ t z, z ∈ S₂ t → w₂ * z ∈ S₂ (t + 1) := by
      clear hS₁_mul₁ hS₁_mul₂ hS₂_mul₁
      intro t z hz
      induction hw₂ using Submodule.span_induction with
      | mem _ h₁ =>
        rcases h₁ with ⟨x₁, y₁, hy₁, rfl⟩
        induction hz using Submodule.span_induction with
        | mem _ h₂ =>
          rcases h₂ with ⟨x₂, y₂, hy₂, rfl⟩
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
          refine Submodule.subset_span ⟨x₁ * x₂, y₂ * y₁, ?_, rfl⟩
          rw [Submodule.pow_succ]
          exact Ideal.mul_mem_mul hy₂ hy₁
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    have hpow_mem : ∀ m : ℕ, (w₁ + w₂) ^ m ∈ ⨆ (a : ℕ) (_ : a ≤ m), S₁ a ⊓ S₂ (m - a) := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero]
        refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (le_refl 0) ?_)
        have h1 : (1 : Γ) ∈ (Ring.jacobson Γ : Ideal Γ) ^ 0 := by
          change (1 : Γ) ∈ (1 : Ideal Γ)
          exact (Ideal.one_eq_top (R := Γ)).symm ▸ Submodule.mem_top
        exact ⟨Submodule.subset_span ⟨1, h1, 1, rfl⟩, Submodule.subset_span ⟨1, 1, h1, rfl⟩⟩
      | succ m ih =>
        rw [pow_succ']
        let T : Submodule k E := ⨆ (a : ℕ) (_ : a ≤ m + 1), S₁ a ⊓ S₂ (m + 1 - a)
        have hle : (⨆ (a : ℕ) (_ : a ≤ m), S₁ a ⊓ S₂ (m - a)) ≤
            T.comap (LinearMap.mulLeft k (w₁ + w₂)) := by
          refine iSup_le fun a => iSup_le fun ha => ?_
          intro u ⟨hu₁, hu₂⟩
          change (w₁ + w₂) * u ∈ T
          rw [add_mul]
          refine T.add_mem ?_ ?_
          · refine Submodule.mem_iSup_of_mem (a + 1) (Submodule.mem_iSup_of_mem (Nat.add_le_add_right ha 1) ?_)
            rw [Nat.add_sub_add_right]
            exact ⟨hS₁_mul₁ a u hu₁, hS₂_mul₁ (m - a) u hu₂⟩
          · refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Nat.le_succ_of_le ha) ?_)
            rw [Nat.succ_sub ha]
            exact ⟨hS₁_mul₂ a u hu₁, hS₂_mul₂ (m - a) u hu₂⟩
        exact hle ih
    refine ⟨2 * K, ?_⟩
    have hm := hpow_mem (2 * K)
    have hbot : (⨆ (a : ℕ) (_ : a ≤ 2 * K), S₁ a ⊓ S₂ (2 * K - a)) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup_le fun a => iSup_le fun ha => ?_
      by_cases haK : K ≤ a
      · refine le_trans inf_le_left ?_
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, y, rfl⟩
        have hx0 : x = 0 := by
          have := (Ideal.pow_le_pow_right haK) hx; rw [hK] at this; exact this
        simp [hx0]
      · refine le_trans inf_le_right ?_
        rw [Submodule.span_le]
        rintro _ ⟨x, y, hy, rfl⟩
        have hy0 : y = 0 := by
          have := (Ideal.pow_le_pow_right (by omega : K ≤ 2 * K - a)) hy; rw [hK] at this; exact this
        simp [hy0]
    rw [hbot] at hm
    exact hm
  have hnt : Nontrivial hf.Corner := by
    refine ⟨1, 0, fun h => ?_⟩
    have hf0 : e₁ ⊗ₜ[k] MulOpposite.op e₂ = 0 := congrArg Subtype.val h
    have he₂_op : MulOpposite.op e₂ ≠ 0 := fun h0 => he₂_ne (MulOpposite.op_injective h0)
    -- Construct dual linear functionals via `Module.Basis.ofVectorSpace`.
    let b₁ := Module.Basis.ofVectorSpace k Γ
    let b₂ := Module.Basis.ofVectorSpace k Γᵐᵒᵖ
    obtain ⟨i₁, hi₁⟩ : ∃ i, b₁.repr e₁ i ≠ 0 := by
      by_contra! hall; exact he₁_ne (b₁.repr.injective (by ext i; simp [hall i]))
    obtain ⟨i₂, hi₂⟩ : ∃ i, b₂.repr (MulOpposite.op e₂) i ≠ 0 := by
      by_contra! hall; exact he₂_op (b₂.repr.injective (by ext i; simp [hall i]))
    let φ₁ : Γ →ₗ[k] k := b₁.coord i₁
    let φ₂ : Γᵐᵒᵖ →ₗ[k] k := b₂.coord i₂
    let ψ : E →ₗ[k] k := TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun y => φ₁ x * φ₂ y
            map_add' := fun _ _ => by rw [map_add, mul_add]
            map_smul' := fun c _ => by simp [mul_left_comm] }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul]
        map_smul' := fun c _ => LinearMap.ext fun _ => by simp [mul_assoc] }
    have h1 : φ₁ e₁ * φ₂ (MulOpposite.op e₂) = 0 := by
      have h0 : ψ (e₁ ⊗ₜ[k] MulOpposite.op e₂) = 0 := by rw [hf0, map_zero]
      exact h0
    exact mul_ne_zero hi₁ hi₂ h1
  have hunit_or : ∀ z : hf.Corner, IsUnit z ∨ IsUnit (1 - z) := by
    intro z
    have hdecomp : ∀ u : E, ∃ c : k, f * u * f - c • f ∈ L₁ ⊔ L₂ := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        obtain ⟨c₁, hc₁⟩ := hsc₁ x
        obtain ⟨c₂, hc₂⟩ := hsc₂ y.unop
        refine ⟨c₁ * c₂, ?_⟩
        have hval : f * (x ⊗ₜ[k] y) * f =
            (e₁ * x * e₁) ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) := by
          simp only [f, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
          congr 1
          exact MulOpposite.unop_injective (by simp [mul_assoc])
        rw [hval]
        let j₁ := e₁ * x * e₁ - c₁ • e₁
        let j₂ := e₂ * y.unop * e₂ - c₂ • e₂
        have heq : (e₁ * x * e₁) ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) -
            (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) =
            j₁ ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) +
            (c₁ • e₁) ⊗ₜ[k] MulOpposite.op j₂ := by
          have h1 : e₁ * x * e₁ = j₁ + c₁ • e₁ := by simp [j₁]
          have h2 : e₂ * y.unop * e₂ = j₂ + c₂ • e₂ := by simp [j₂]
          calc (e₁ * x * e₁) ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) -
                (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂)
              = (j₁ + c₁ • e₁) ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) -
                (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) := by rw [h1]
            _ = j₁ ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) +
                (c₁ • e₁) ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) -
                (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) := by rw [TensorProduct.add_tmul]
            _ = j₁ ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) +
                (c₁ • e₁) ⊗ₜ[k] MulOpposite.op (j₂ + c₂ • e₂) -
                (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) := by
                congr 2; congr 1; rw [h2]
            _ = j₁ ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) +
                ((c₁ • e₁) ⊗ₜ[k] MulOpposite.op j₂ +
                  (c₁ • e₁) ⊗ₜ[k] (c₂ • MulOpposite.op e₂)) -
                (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) := by
                rw [MulOpposite.op_add, TensorProduct.tmul_add, MulOpposite.op_smul]
            _ = j₁ ⊗ₜ[k] MulOpposite.op (e₂ * y.unop * e₂) +
                (c₁ • e₁) ⊗ₜ[k] MulOpposite.op j₂ := by
                have hterm : (c₁ • e₁) ⊗ₜ[k] (c₂ • MulOpposite.op e₂) =
                    (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) :=
                  calc (c₁ • e₁) ⊗ₜ[k] (c₂ • MulOpposite.op e₂)
                      = c₂ • ((c₁ • e₁) ⊗ₜ[k] MulOpposite.op e₂) := TensorProduct.tmul_smul c₂ _ _
                    _ = c₂ • (c₁ • (e₁ ⊗ₜ[k] MulOpposite.op e₂)) :=
                        congrArg (c₂ • ·) (TensorProduct.smul_tmul' c₁ _ _)
                    _ = (c₁ * c₂) • (e₁ ⊗ₜ[k] MulOpposite.op e₂) := by rw [smul_smul, mul_comm]
                rw [hterm]; abel
        rw [heq]
        exact Submodule.add_mem_sup (Submodule.subset_span ⟨j₁, hc₁, _, rfl⟩)
          (Submodule.subset_span ⟨c₁ • e₁, j₂, hc₂, rfl⟩)
      | add u₁ u₂ h₁ h₂ =>
        obtain ⟨c₁, hc₁⟩ := h₁
        obtain ⟨c₂, hc₂⟩ := h₂
        refine ⟨c₁ + c₂, ?_⟩
        have : f * (u₁ + u₂) * f - (c₁ + c₂) • f =
            (f * u₁ * f - c₁ • f) + (f * u₂ * f - c₂ • f) := by
          rw [mul_add, add_mul, add_smul]; abel
        rw [this]
        exact (L₁ ⊔ L₂).add_mem hc₁ hc₂
    obtain ⟨c, hc⟩ := hdecomp z.1
    have hzf : f * z.1 * f = z.1 := by rw [hf.mul_corner_val, hf.corner_val_mul]
    rw [hzf] at hc
    let cOne : hf.Corner := ⟨c • f, ⟨c • f, by
      dsimp; rw [mul_smul_comm, smul_mul_assoc, hf.eq, hf.eq]⟩⟩
    let w : hf.Corner := z - cOne
    have hw_nil : IsNilpotent w := by
      obtain ⟨t, ht⟩ := hsup_nil w.1 hc
      refine ⟨t, ?_⟩
      apply Subtype.ext
      have hval_pow : ∀ m : ℕ, (w ^ (m + 1)).1 = w.1 ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ]; exact congrArg (· * w.1) ih
      cases t with
      | zero =>
        rw [pow_zero] at ht
        have hf0 : f = 0 := by rw [← mul_one f, ht, mul_zero]
        obtain ⟨x, y, hxy⟩ := hnt
        have hx : x.1 = 0 :=
          calc x.1 = f * x.1 := (hf.mul_corner_val x).symm
            _ = 0 * x.1 := congrArg (· * x.1) hf0
            _ = 0 := zero_mul x.1
        have hy : y.1 = 0 :=
          calc y.1 = f * y.1 := (hf.mul_corner_val y).symm
            _ = 0 * y.1 := congrArg (· * y.1) hf0
            _ = 0 := zero_mul y.1
        exact absurd (Subtype.ext (hx.trans hy.symm)) hxy
      | succ t => rw [hval_pow t, ht]; rfl
    by_cases hc0 : c = 0
    · right
      have hzw : z = w := by apply Subtype.ext; change z.1 = z.1 - c • f; simp [hc0]
      rw [hzw]
      exact hw_nil.isUnit_one_sub
    · left
      let cInv : hf.Corner := ⟨c⁻¹ • f, ⟨c⁻¹ • f, by
        dsimp; rw [mul_smul_comm, smul_mul_assoc, hf.eq, hf.eq]⟩⟩
      have hc_mul : cInv * cOne = 1 := by
        apply Subtype.ext; change (c⁻¹ • f) * (c • f) = f
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_smul, hf.eq]
      have hc_mul' : cOne * cInv = 1 := by
        apply Subtype.ext; change (c • f) * (c⁻¹ • f) = f
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, hf.eq]
      have hcUnit : IsUnit cOne := ⟨⟨cOne, cInv, hc_mul', hc_mul⟩, rfl⟩
      have hcomm : Commute cInv w := by
        apply Subtype.ext; change (c⁻¹ • f) * w.1 = w.1 * (c⁻¹ • f)
        rw [smul_mul_assoc, mul_smul_comm, hf.mul_corner_val, hf.corner_val_mul]
      have hnil' : IsNilpotent (-(cInv * w)) := (hcomm.isNilpotent_mul_left hw_nil).neg
      have h1u : IsUnit (1 + cInv * w) := by
        have : 1 + cInv * w = 1 - (-(cInv * w)) := by abel
        rw [this]; exact hnil'.isUnit_one_sub
      have hz_eq : z = cOne * (1 + cInv * w) := by
        apply Subtype.ext
        change z.1 = (c • f) * (f + (c⁻¹ • f) * (z.1 - c • f))
        rw [mul_add, smul_mul_assoc, hf.eq, ← mul_assoc,
          smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, hf.eq,
          mul_sub, hf.mul_corner_val, mul_smul_comm, hf.eq]
        abel
      rw [hz_eq]
      exact hcUnit.mul h1u
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
  obtain ⟨u, hu⟩ := hab
  have hu_eq : (u⁻¹ : hf.Cornerˣ).1 * a + (u⁻¹ : hf.Cornerˣ).1 * b = 1 := by
    apply Subtype.ext
    have hu_val : u.1.1 = a.1 + b.1 := congrArg Subtype.val hu
    have hinv_val : (u⁻¹ : hf.Cornerˣ).1.1 * u.1.1 = f := congrArg Subtype.val u.inv_val
    change (u⁻¹ : hf.Cornerˣ).1.1 * a.1 + (u⁻¹ : hf.Cornerˣ).1.1 * b.1 = f
    rw [← mul_add, ← hu_val, hinv_val]
  rcases hunit_or ((u⁻¹ : hf.Cornerˣ).1 * a) with h | h
  · left
    have ha : a = u.1 * ((u⁻¹ : hf.Cornerˣ).1 * a) := by
      apply Subtype.ext
      have hval_inv : u.1.1 * (u⁻¹ : hf.Cornerˣ).1.1 = f := congrArg Subtype.val u.val_inv
      change a.1 = u.1.1 * ((u⁻¹ : hf.Cornerˣ).1.1 * a.1)
      rw [← mul_assoc, hval_inv, hf.mul_corner_val]
    rw [ha]; exact u.isUnit.mul h
  · right
    have hb1 : 1 - (u⁻¹ : hf.Cornerˣ).1 * a = (u⁻¹ : hf.Cornerˣ).1 * b := by
      apply Subtype.ext
      have hval : (u⁻¹ : hf.Cornerˣ).1.1 * a.1 + (u⁻¹ : hf.Cornerˣ).1.1 * b.1 = f :=
        congrArg Subtype.val hu_eq
      change f - (u⁻¹ : hf.Cornerˣ).1.1 * a.1 = (u⁻¹ : hf.Cornerˣ).1.1 * b.1
      exact (eq_sub_of_add_eq' hval).symm
    rw [hb1] at h
    have hb : b = u.1 * ((u⁻¹ : hf.Cornerˣ).1 * b) := by
      apply Subtype.ext
      have hval_inv : u.1.1 * (u⁻¹ : hf.Cornerˣ).1.1 = f := congrArg Subtype.val u.val_inv
      change b.1 = u.1.1 * ((u⁻¹ : hf.Cornerˣ).1.1 * b.1)
      rw [← mul_assoc, hval_inv, hf.mul_corner_val]
    rw [hb]; exact u.isUnit.mul h

/-- Endow any `k`-central `Γ`-bimodule with its left `(Γ ⊗_k Γᵐᵒᵖ)`-module structure. -/
@[instance_reducible]
noncomputable def mkEnvModule (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (X : Type u) [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    Module (Γ ⊗[k] Γᵐᵒᵖ) X :=
  let actHom : (Γ ⊗[k] Γᵐᵒᵖ) →ₐ[k] Module.End k X :=
    Algebra.TensorProduct.lift
      { toFun := fun g =>
          { toFun := fun x => g • x
            map_add' := fun _ _ => smul_add g _ _
            map_smul' := fun c x => (smul_comm c g x).symm }
        map_one' := LinearMap.ext fun x => one_smul Γ x
        map_mul' := fun g₁ g₂ => LinearMap.ext fun x => mul_smul g₁ g₂ x
        map_zero' := LinearMap.ext fun x => zero_smul Γ x
        map_add' := fun g₁ g₂ => LinearMap.ext fun x => add_smul g₁ g₂ x
        commutes' := fun c => LinearMap.ext fun x => algebraMap_smul Γ c x }
      { toFun := fun g =>
          { toFun := fun x => g • x
            map_add' := fun _ _ => smul_add g _ _
            map_smul' := fun c x => (smul_comm c g x).symm }
        map_one' := LinearMap.ext fun x => one_smul Γᵐᵒᵖ x
        map_mul' := fun g₁ g₂ => LinearMap.ext fun x => mul_smul g₁ g₂ x
        map_zero' := LinearMap.ext fun x => zero_smul Γᵐᵒᵖ x
        map_add' := fun g₁ g₂ => LinearMap.ext fun x => add_smul g₁ g₂ x
        commutes' := fun c => LinearMap.ext fun x => algebraMap_smul Γᵐᵒᵖ c x }
      (fun g₁ g₂ => LinearMap.ext fun x => smul_comm g₁ g₂ x)
  Module.compHom X actHom.toRingHom

/-- Every bimodule direct summand of a finite free bimodule `Fin d → FreeBimod k Γ` has equal
left and right transition matrix traces. -/
theorem SplitData.trace_leftMatrix_eq_rightMatrix_of_summand_freeBimod [Module.Finite k Γ]
    (D : SplitData k Γ) {P : Type u} [AddCommGroup P] [Module k P] [Module Γ P] [Module Γᵐᵒᵖ P]
    [SMulCommClass Γ Γᵐᵒᵖ P] [IsScalarTower k Γ P] [IsScalarTower k Γᵐᵒᵖ P]
    [Module.Finite k P]
    {d : ℕ} (s : BimodHom Γ P (Fin d → FreeBimod k Γ))
    (r : BimodHom Γ (Fin d → FreeBimod k Γ) P)
    (hrs : ∀ x : P, r.toFun (s.toFun x) = x) :
    Matrix.trace (D.leftMatrix P) = Matrix.trace (D.rightMatrix P) := by
  classical
  let E := Γ ⊗[k] Γᵐᵒᵖ
  have : Module.Finite k E := inferInstance
  have : IsNoetherianRing E := IsNoetherianRing.of_finite k E
  have : IsArtinianRing E := IsArtinianRing.of_finite k E
  obtain ⟨N, e, he, blk, hloc, hL_iso, hR_iso, hblk_scalar⟩ := D.exists_local_idempotents
  let f : Fin N × Fin N → E := fun ab => e ab.1 ⊗ₜ[k] MulOpposite.op (e ab.2)
  have hf_idem : ∀ ab, IsIdempotentElem (f ab) := fun ab => by
    change (e ab.1 ⊗ₜ[k] MulOpposite.op (e ab.2)) * (e ab.1 ⊗ₜ[k] MulOpposite.op (e ab.2)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, (he.idem ab.1).eq, ← MulOpposite.op_mul, (he.idem ab.2).eq]
  have hf_ortho : ∀ {ab₁ ab₂}, ab₁ ≠ ab₂ → f ab₁ * f ab₂ = 0 := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
    change (e a₁ ⊗ₜ[k] MulOpposite.op (e b₁)) * (e a₂ ⊗ₜ[k] MulOpposite.op (e b₂)) = 0
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    by_cases ha : a₁ = a₂
    · have hb : b₂ ≠ b₁ := fun h => hne (Prod.ext ha h.symm)
      rw [he.ortho hb, MulOpposite.op_zero, TensorProduct.tmul_zero]
    · rw [he.ortho ha, TensorProduct.zero_tmul]
  have hf_sum : ∑ ab : Fin N × Fin N, f ab = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin N, ∑ b : Fin N, e a ⊗ₜ[k] MulOpposite.op (e b) = e a ⊗ₜ[k] (1 : Γᵐᵒᵖ) := fun a => by
      rw [← TensorProduct.tmul_sum, ← Finset.op_sum, he.complete]; rfl
    simp_rw [f, h1]
    rw [← TensorProduct.sum_tmul, he.complete]
    rfl
  have he_ne : ∀ a : Fin N, e a ≠ 0 := fun a h0 => by
    have : IsLocalRing (he.idem a).Corner := hloc a
    have htriv : Subsingleton (he.idem a).Corner := ⟨fun x y => Subtype.ext (by
      have hx := (he.idem a).mul_corner_val x; have hy := (he.idem a).mul_corner_val y
      rw [← hx, ← hy]; set xv := x.1; set yv := y.1; rw [h0, zero_mul, zero_mul])⟩
    exact not_subsingleton _ htriv
  have hf_local : ∀ ab : Fin N × Fin N, IsLocalRing (hf_idem ab).Corner := fun ⟨a, b⟩ =>
    envCorner_isLocalRing (e a) (e b) (he.idem a) (he.idem b) (he_ne a) (he_ne b)
      (hblk_scalar a) (hblk_scalar b)
  let _ : Module E P := mkEnvModule k Γ P
  let eF := freeBimodEquivEnv (k := k) (Γ := Γ)
  let sE : P →ₗ[E] (Fin d → E) :=
    { toFun := fun x c => eF (s.toFun x c)
      map_add' := fun x₁ x₂ => by funext c; rw [s.map_add', Pi.add_apply, map_add]; rfl
      map_smul' := fun u x => by
        induction u using TensorProduct.inductionOn with
        | tmul g₁ g₂ =>
          funext c
          change eF (s.toFun (g₁ • (g₂ • x)) c) = (g₁ ⊗ₜ[k] g₂) * eF (s.toFun x c)
          rw [s.map_smul_left', s.map_smul_right', Pi.smul_apply, Pi.smul_apply,
            freeBimodEquivEnv_smul_left, freeBimodEquivEnv_smul_right, ← mul_assoc,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add u₁ u₂ h₁ h₂ =>
          funext c
          change eF (s.toFun ((u₁ + u₂) • x) c) = (u₁ + u₂) * eF (s.toFun x c)
          rw [add_smul, s.map_add', Pi.add_apply, map_add, add_mul]
          exact congrArg₂ (· + ·) (congrFun h₁ c) (congrFun h₂ c) }
  let rE : (Fin d → E) →ₗ[E] P :=
    { toFun := fun v => r.toFun (fun c => eF.symm (v c))
      map_add' := fun v₁ v₂ => by
        have h : (fun c => eF.symm ((v₁ + v₂) c)) =
            (fun c => eF.symm (v₁ c)) + (fun c => eF.symm (v₂ c)) := by
          funext c; exact map_add eF.symm (v₁ c) (v₂ c)
        rw [h, r.map_add']
      map_smul' := fun u v => by
        induction u using TensorProduct.inductionOn with
        | tmul g₁ g₂ =>
          have hv : (fun c => eF.symm ((g₁ ⊗ₜ[k] g₂) * v c)) =
              g₁ • (g₂ • (fun c => eF.symm (v c))) := by
            funext c
            apply eF.injective
            rw [eF.apply_symm_apply, Pi.smul_apply, Pi.smul_apply,
              freeBimodEquivEnv_smul_left, freeBimodEquivEnv_smul_right, eF.apply_symm_apply,
              ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          change r.toFun (fun c => eF.symm ((g₁ ⊗ₜ[k] g₂) * v c)) = g₁ • (g₂ • r.toFun (fun c => eF.symm (v c)))
          rw [hv, r.map_smul_left', r.map_smul_right']
        | add u₁ u₂ h₁ h₂ =>
          have h : (fun c => eF.symm (((u₁ + u₂) • v) c)) =
              (fun c => eF.symm ((u₁ • v) c)) + (fun c => eF.symm ((u₂ • v) c)) := by
            funext c; simp [add_mul, map_add]
          change r.toFun (fun c => eF.symm (((u₁ + u₂) • v) c)) = (u₁ + u₂) • r.toFun _
          rw [h, r.map_add', add_smul]
          exact congrArg₂ (· + ·) h₁ h₂ }
  have hrsE : rE.comp sE = LinearMap.id := by
    apply LinearMap.ext; intro x
    change r.toFun (fun c => eF.symm (eF (s.toFun x c))) = x
    simp_rw [eF.symm_apply_apply]
    exact hrs x
  let Q : (Fin d × (Fin N × Fin N)) → Submodule E (Fin d → E) :=
    fun cab => Submodule.map (LinearMap.single E (fun _ : Fin d => E) cab.1) (Ideal.span {f cab.2})
  have hQ_iso : ∀ cab, Nonempty (Q cab ≃ₗ[E] (Ideal.span {f cab.2} : Ideal E)) := fun cab =>
    ⟨(Submodule.equivMapOfInjective (LinearMap.single E (fun _ : Fin d => E) cab.1)
      (Pi.single_injective (M := fun _ : Fin d => E) cab.1) (Ideal.span {f cab.2})).symm⟩
  have hQ_ind : ∀ cab, TauCeti.IsIndecomposableModule E (Q cab) := fun cab => by
    have hloc_c : IsLocalRing (hf_idem cab.2).Corner := hf_local cab.2
    have hloc_op_or : ∀ a b : (hf_idem cab.2).Cornerᵐᵒᵖ,
        IsUnit (a + b) → IsUnit a ∨ IsUnit b := by
      have hop_unit : ∀ {y : (hf_idem cab.2).Corner}, IsUnit y → IsUnit (MulOpposite.op y) := by
        rintro y ⟨u, rfl⟩
        exact ⟨⟨MulOpposite.op u.1, MulOpposite.op u.2,
          by rw [← MulOpposite.op_mul, u.inv_val]; rfl,
          by rw [← MulOpposite.op_mul, u.val_inv]; rfl⟩, rfl⟩
      intro a b hab
      have hab' : IsUnit (a.unop + b.unop) := by
        obtain ⟨u, hu⟩ := hab
        refine ⟨⟨u.1.unop, u.2.unop, ?_, ?_⟩, congrArg MulOpposite.unop hu⟩
        · rw [← MulOpposite.unop_mul]; exact congrArg MulOpposite.unop u.inv_val
        · rw [← MulOpposite.unop_mul]; exact congrArg MulOpposite.unop u.val_inv
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab' with ha | hb
      · exact Or.inl (by simpa using hop_unit ha)
      · exact Or.inr (by simpa using hop_unit hb)
    let eEnd : Module.End E (Ideal.span {f cab.2} : Ideal E) ≃+* (hf_idem cab.2).Cornerᵐᵒᵖ :=
      { toFun := fun φ => MulOpposite.op ⟨(φ ⟨f cab.2, Ideal.subset_span rfl⟩).1, by
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (φ ⟨f cab.2, Ideal.subset_span rfl⟩).2
          refine ⟨(φ ⟨f cab.2, Ideal.subset_span rfl⟩).1, ?_⟩
          have hleft : f cab.2 * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 =
              (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (φ.map_smul (f cab.2) ⟨f cab.2, Ideal.subset_span rfl⟩)
            have hsmul : (f cab.2 • (⟨f cab.2, Ideal.subset_span rfl⟩ : (Ideal.span {f cab.2} : Ideal E))) =
                ⟨f cab.2, Ideal.subset_span rfl⟩ := Subtype.ext (hf_idem cab.2).eq
            rw [hsmul] at this; exact this.symm
          dsimp only; rw [hleft, ← hu, mul_assoc, (hf_idem cab.2).eq]⟩
        invFun := fun c =>
          { toFun := fun x => ⟨x.1 * c.unop.1, by
              rw [Ideal.mem_span_singleton']
              exact ⟨x.1 * c.unop.1, by rw [mul_assoc, (hf_idem cab.2).corner_val_mul]⟩⟩
            map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 c.unop.1)
            map_smul' := fun u x => Subtype.ext (mul_assoc u x.1 c.unop.1) }
        left_inv := fun φ => by
          apply LinearMap.ext; intro x
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp x.2
          have hx : x = u • (⟨f cab.2, Ideal.subset_span rfl⟩ : (Ideal.span {f cab.2} : Ideal E)) :=
            Subtype.ext hu.symm
          rw [hx, map_smul, map_smul]; apply Subtype.ext
          change u * (f cab.2 * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1) =
            u * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1
          have hleft : f cab.2 * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 =
              (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (φ.map_smul (f cab.2) ⟨f cab.2, Ideal.subset_span rfl⟩)
            have hsmul : (f cab.2 • (⟨f cab.2, Ideal.subset_span rfl⟩ : (Ideal.span {f cab.2} : Ideal E))) =
                ⟨f cab.2, Ideal.subset_span rfl⟩ := Subtype.ext (hf_idem cab.2).eq
            rw [hsmul] at this; exact this.symm
          rw [hleft]
        right_inv := fun c => MulOpposite.unop_injective (Subtype.ext ((hf_idem cab.2).mul_corner_val c.unop))
        map_mul' := fun φ ψ => by
          apply MulOpposite.unop_injective; apply Subtype.ext
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (ψ ⟨f cab.2, Ideal.subset_span rfl⟩).2
          have hψ : ψ ⟨f cab.2, Ideal.subset_span rfl⟩ =
              u • (⟨f cab.2, Ideal.subset_span rfl⟩ : (Ideal.span {f cab.2} : Ideal E)) := Subtype.ext hu.symm
          change (φ (ψ ⟨f cab.2, Ideal.subset_span rfl⟩)).1 =
            (ψ ⟨f cab.2, Ideal.subset_span rfl⟩).1 * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1
          rw [hψ, map_smul]
          change u * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 =
            (u * f cab.2) * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1
          rw [mul_assoc]
          have hleft : f cab.2 * (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 =
              (φ ⟨f cab.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (φ.map_smul (f cab.2) ⟨f cab.2, Ideal.subset_span rfl⟩)
            have hsmul : (f cab.2 • (⟨f cab.2, Ideal.subset_span rfl⟩ : (Ideal.span {f cab.2} : Ideal E))) =
                ⟨f cab.2, Ideal.subset_span rfl⟩ := Subtype.ext (hf_idem cab.2).eq
            rw [hsmul] at this; exact this.symm
          rw [hleft]
        map_add' := fun _ _ => MulOpposite.unop_injective (Subtype.ext rfl) }
    have hloc_end : IsLocalRing (Module.End E (Ideal.span {f cab.2} : Ideal E)) := by
      have : Nontrivial (Module.End E (Ideal.span {f cab.2} : Ideal E)) := eEnd.toEquiv.nontrivial
      refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
      have hmap_unit : ∀ {x : Module.End E (Ideal.span {f cab.2} : Ideal E)},
          IsUnit x → IsUnit (eEnd x) := by
        rintro x ⟨u, rfl⟩
        exact ⟨⟨eEnd u.1, eEnd u.2, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, rfl⟩
      have hsymm_unit : ∀ {y : (hf_idem cab.2).Cornerᵐᵒᵖ},
          IsUnit y → IsUnit (eEnd.symm y) := by
        rintro y ⟨u, rfl⟩
        exact ⟨⟨eEnd.symm u.1, eEnd.symm u.2, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩, rfl⟩
      have hab' : IsUnit (eEnd a + eEnd b) := by
        rw [← map_add]; exact hmap_unit hab
      rcases hloc_op_or (eEnd a) (eEnd b) hab' with ha | hb
      · exact Or.inl (by simpa using hsymm_unit ha)
      · exact Or.inr (by simpa using hsymm_unit hb)
    have hloc_Q : IsLocalRing (Module.End E (Q cab)) := ((hQ_iso cab).some.conjRingEquiv).symm.isLocalRing
    exact @TauCeti.isIndecomposableModule_of_isLocalRing_end E (Q cab) _ _ _ hloc_Q
  have hQ_top : ⨆ cab, Q cab = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ c : Fin d, ∑ ab : Fin N × Fin N, Pi.single c (v c * f ab) := by
      funext c
      rw [Finset.sum_apply, Finset.sum_eq_single c]
      · rw [Finset.sum_apply]; simp_rw [Pi.single_eq_same]; rw [← Finset.mul_sum, hf_sum, mul_one]
      · intro c' _ hcc'; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro ab _; simp [Pi.single_eq_of_ne hcc'.symm]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hv]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun ab _ =>
      Submodule.mem_iSup_of_mem (c, ab) ⟨v c * f ab, Ideal.mem_span_singleton'.mpr ⟨v c, rfl⟩, rfl⟩
  have hQ_indep : iSupIndep Q := by
    rw [iSupIndep_def]; rintro ⟨c, ab⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro v ⟨hv1, hv2⟩
    obtain ⟨x, hx, rfl⟩ := hv1
    have hxf : x * f ab = x := by
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx; rw [mul_assoc, (hf_idem ab).eq]
    let S : Submodule E (Fin d → E) :=
      { carrier := {w | w c * f ab = 0}
        add_mem' := fun {w₁ w₂} h₁ h₂ => by change (w₁ c + w₂ c) * f ab = 0; rw [add_mul, h₁, h₂, add_zero]
        zero_mem' := by change (0 : E) * f ab = 0; rw [zero_mul]
        smul_mem' := fun u {w} hw => by change (u * w c) * f ab = 0; rw [mul_assoc, hw, mul_zero] }
    have hle : (⨆ (cab' : Fin d × (Fin N × Fin N)) (_ : cab' ≠ (c, ab)), Q cab') ≤ S := by
      refine iSup_le fun cab' => iSup_le fun hne => ?_
      rintro _ ⟨y, hy, rfl⟩
      change (LinearMap.single E (fun _ : Fin d => E) cab'.1 y) c * f ab = 0
      by_cases hcc : cab'.1 = c
      · subst hcc
        have hab : cab'.2 ≠ ab := fun h => hne (Prod.ext rfl h)
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        simp [Pi.single_eq_same, mul_assoc, hf_ortho hab]
      · simp [Pi.single_eq_of_ne (Ne.symm hcc)]
    have h0 : (LinearMap.single E (fun _ : Fin d => E) c x) c * f ab = 0 := hle hv2
    simp only [LinearMap.single_apply, Pi.single_eq_same, hxf] at h0
    rw [h0, map_zero]
  have : IsNoetherian E (Fin d → E) := inferInstance
  have : IsArtinian E (Fin d → E) := inferInstance
  obtain ⟨n, g, ⟨eP⟩⟩ := exists_iso_pi_of_direct_summand_of_iSupIndep hQ_indep hQ_top hQ_ind sE rE hrsE
  let F (j : Fin n) := ElemProjBimod k Γ (D.p (blk (g j).2.1)) (D.p (blk (g j).2.2))
  let _ (j : Fin n) : Module E (F j) := mkEnvModule k Γ (F j)
  let eCoord (j : Fin n) : Q (g j) ≃ₗ[E] F j := by
    let a := (g j).2.1; let b := (g j).2.2
    let P₁ := (Ideal.span {e a} : Ideal Γ)
    let P₂ := (Ideal.span {MulOpposite.op (e b)} : Ideal Γᵐᵒᵖ)
    let p₁ : Γ →ₗ[k] P₁ :=
      { toFun := fun x => ⟨x * e a, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩⟩
        map_add' := fun x₁ x₂ => Subtype.ext (add_mul x₁ x₂ (e a))
        map_smul' := fun c x => Subtype.ext (smul_mul_assoc c x (e a)) }
    let p₂ : Γᵐᵒᵖ →ₗ[k] P₂ :=
      { toFun := fun y => ⟨y * MulOpposite.op (e b), Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩⟩
        map_add' := fun y₁ y₂ => Subtype.ext (add_mul y₁ y₂ _)
        map_smul' := fun c y => Subtype.ext (smul_mul_assoc c y _) }
    let eL := (hL_iso a).some
    let eR := (hR_iso b).some
    let eLk : P₁ ≃ₗ[k] (Ideal.span {D.p (blk a)} : Ideal Γ) :=
      { toFun := eL, invFun := eL.symm, left_inv := eL.left_inv, right_inv := eL.right_inv,
        map_add' := eL.map_add', map_smul' := fun c x => by
          change eL (c • x) = c • eL x
          rw [← algebraMap_smul Γ c x, ← algebraMap_smul Γ c (eL x)]; exact eL.map_smul _ x }
    let eRk : P₂ ≃ₗ[k] (Ideal.span {MulOpposite.op (D.p (blk b))} : Ideal Γᵐᵒᵖ) :=
      { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
        map_add' := eR.map_add', map_smul' := fun c y => by
          change eR (c • y) = c • eR y
          rw [← algebraMap_smul Γᵐᵒᵖ c y, ← algebraMap_smul Γᵐᵒᵖ c (eR y)]; exact eR.map_smul _ y }
    let inclE : (P₁ ⊗[k] P₂) →ₗ[k] (Ideal.span {f (a, b)} : Ideal E) :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun y => ⟨x.1 ⊗ₜ[k] y.1, by
                obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp x.2
                obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp y.2
                rw [Ideal.mem_span_singleton']
                exact ⟨r₁ ⊗ₜ[k] r₂, by
                  change (r₁ ⊗ₜ[k] r₂) * (e a ⊗ₜ[k] MulOpposite.op (e b)) = x.1 ⊗ₜ[k] y.1
                  rw [Algebra.TensorProduct.tmul_mul_tmul, hr₁, hr₂]⟩⟩
              map_add' := fun y₁ y₂ => Subtype.ext (TensorProduct.tmul_add x.1 y₁.1 y₂.1)
              map_smul' := fun c y => Subtype.ext (TensorProduct.tmul_smul c x.1 y.1) }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => Subtype.ext (TensorProduct.add_tmul x₁.1 x₂.1 y.1)
          map_smul' := fun c x => LinearMap.ext fun y => Subtype.ext (TensorProduct.smul_tmul' c x.1 y.1) }
    let eSpan : (Ideal.span {f (a, b)} : Ideal E) ≃ₗ[E] F j :=
      { toFun := fun z => ElemProjBimod.mk (TensorProduct.congr eLk eRk (TensorProduct.map p₁ p₂ z.1))
        invFun := fun w => inclE ((TensorProduct.congr eLk eRk).symm w.val)
        left_inv := fun z => by
          dsimp only
          rw [LinearEquiv.symm_apply_apply]
          apply Subtype.ext
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp z.2
          rw [← hu]
          suffices hmain : ∀ u : E, (inclE (TensorProduct.map p₁ p₂ (u * f (a, b)))).1 = u * f (a, b) from
            hmain u
          intro u
          induction u using TensorProduct.inductionOn with
          | tmul r₁ r₂ =>
            dsimp only [f]
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change ((r₁ * e a) * e a) ⊗ₜ[k] ((r₂ * MulOpposite.op (e b)) * MulOpposite.op (e b)) =
              (r₁ * e a) ⊗ₜ[k] (r₂ * MulOpposite.op (e b))
            rw [mul_assoc, (he.idem a).eq, mul_assoc, ← MulOpposite.op_mul, (he.idem b).eq]
          | add u₁ u₂ h₁ h₂ =>
            rw [add_mul, map_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂
        right_inv := fun w => by
          apply ElemProjBimod.ext
          dsimp only
          suffices h : ∀ z : P₁ ⊗[k] P₂, TensorProduct.map p₁ p₂ (inclE z).1 = z by
            rw [h, LinearEquiv.apply_symm_apply]
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp x.2
            obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp y.2
            change (⟨x.1 * e a, _⟩ : P₁) ⊗ₜ[k] (⟨y.1 * MulOpposite.op (e b), _⟩ : P₂) = x ⊗ₜ[k] y
            congr 1
            · apply Subtype.ext; change x.1 * e a = x.1; rw [← hr₁, mul_assoc, (he.idem a).eq]
            · apply Subtype.ext; change y.1 * MulOpposite.op (e b) = y.1
              rw [← hr₂, mul_assoc, ← MulOpposite.op_mul, (he.idem b).eq]
          | add z₁ z₂ h₁ h₂ => rw [map_add, Submodule.coe_add, map_add, h₁, h₂]
        map_add' := fun z₁ z₂ => ElemProjBimod.ext (by rw [Submodule.coe_add, map_add, map_add]; rfl)
        map_smul' := fun u z => by
          have hmain : ∀ (u v : E),
              ElemProjBimod.mk (TensorProduct.congr eLk eRk (TensorProduct.map p₁ p₂ (u * v))) =
                u • ElemProjBimod.mk (TensorProduct.congr eLk eRk (TensorProduct.map p₁ p₂ v)) := by
            intro u v
            induction u using TensorProduct.inductionOn with
            | tmul g₁ g₂ =>
              induction v using TensorProduct.inductionOn with
              | tmul x y =>
                rw [Algebra.TensorProduct.tmul_mul_tmul]
                have hsmul_tmul : ∀ w : F j, (g₁ ⊗ₜ[k] g₂ : E) • w = g₁ • (g₂ • w) := fun _ => rfl
                rw [hsmul_tmul]
                simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul]
                have h1 : eLk (p₁ (g₁ * x)) = g₁ • eLk (p₁ x) := by
                  change eL ⟨g₁ * x * e a, _⟩ = g₁ • eL ⟨x * e a, _⟩
                  rw [← eL.map_smul]; congr 1; apply Subtype.ext; exact mul_assoc g₁ x (e a)
                have h2 : eRk (p₂ (g₂ * y)) = g₂ • eRk (p₂ y) := by
                  change eR ⟨g₂ * y * MulOpposite.op (e b), _⟩ = g₂ • eR ⟨y * MulOpposite.op (e b), _⟩
                  rw [← eR.map_smul]; congr 1; apply Subtype.ext; exact mul_assoc g₂ y _
                rw [h1, h2]; rfl
              | add v₁ v₂ h₁ h₂ =>
                rw [mul_add, map_add, map_add, map_add, map_add]
                change ElemProjBimod.mk _ + ElemProjBimod.mk _ =
                  (g₁ ⊗ₜ[k] g₂ : E) • (ElemProjBimod.mk _ + ElemProjBimod.mk _)
                rw [smul_add, h₁, h₂]
            | add u₁ u₂ h₁ h₂ =>
              rw [add_mul, map_add, map_add, add_smul]
              exact congrArg₂ (· + ·) h₁ h₂
          exact hmain u z.1 }
    exact (hQ_iso (g j)).some.trans eSpan
  let eTot : P ≃ₗ[E] (∀ j : Fin n, F j) := eP.trans (LinearEquiv.piCongrRight eCoord)
  let eB : BimodEquiv Γ P (∀ j : Fin n, F j) :=
    { toFun := eTot
      invFun := eTot.symm
      left_inv := eTot.left_inv
      right_inv := eTot.right_inv
      map_add' := eTot.map_add'
      map_smul_left' := fun r x => by
        have h := eTot.map_smul (r ⊗ₜ[k] (1 : Γᵐᵒᵖ)) x
        have h1 : (r ⊗ₜ[k] (1 : Γᵐᵒᵖ) : E) • x = r • x := by
          change r • ((1 : Γᵐᵒᵖ) • x) = r • x; rw [one_smul]
        have h2 : (r ⊗ₜ[k] (1 : Γᵐᵒᵖ) : E) • eTot x = r • eTot x := by
          funext j; change r • ((1 : Γᵐᵒᵖ) • eTot x j) = r • eTot x j; rw [one_smul]
        rw [h1, h2] at h; exact h
      map_smul_right' := fun r x => by
        have h := eTot.map_smul ((1 : Γ) ⊗ₜ[k] r) x
        have h1 : ((1 : Γ) ⊗ₜ[k] r : E) • x = r • x := by
          change (1 : Γ) • (r • x) = r • x; rw [one_smul]
        have h2 : ((1 : Γ) ⊗ₜ[k] r : E) • eTot x = r • eTot x := by
          funext j; change (1 : Γ) • (r • eTot x j) = r • eTot x j; rw [one_smul]
        rw [h1, h2] at h; exact h }
  rw [D.leftMatrix_of_bimodEquiv eB, D.rightMatrix_of_bimodEquiv eB,
    D.leftMatrix_pi F, D.rightMatrix_pi F, Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ =>
    D.trace_leftMatrix_eq_rightMatrix_of_elemProj (blk (g j).2.1) (blk (g j).2.2)

/-- Stable invariance of `tr(leftMatrix) - tr(rightMatrix)`: if `f : B₁ → B₂` is stably
invertible modulo projective bimodules, then
`tr(leftMatrix D B₁) - tr(rightMatrix D B₁) = tr(leftMatrix D B₂) - tr(rightMatrix D B₂)`. -/
theorem SplitData.trace_sub_eq_of_isStablyIso [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₁] [Module.Finite k B₂]
    (f : BimodHom Γ B₁ B₂) (hf : IsStablyIso k Γ f) :
    Matrix.trace (D.leftMatrix B₁) - Matrix.trace (D.rightMatrix B₁) =
      Matrix.trace (D.leftMatrix B₂) - Matrix.trace (D.rightMatrix B₂) := by
  obtain ⟨g, ⟨d₁, a₁, b₁, h₁⟩, ⟨d₂, a₂, b₂, h₂⟩⟩ := hf
  let F₁ := Fin d₁ → FreeBimod k Γ
  let F₂ := Fin d₂ → FreeBimod k Γ
  let φ : BimodHom Γ (B₁ × F₂) B₂ :=
    { toFun := fun p => f.toFun p.1 - b₂.toFun p.2
      map_add' := fun p₁ p₂ => by
        rw [Prod.fst_add, Prod.snd_add, f.map_add', b₂.map_add']; abel
      map_smul_left' := fun r p => by
        rw [Prod.smul_fst, Prod.smul_snd, f.map_smul_left', b₂.map_smul_left', smul_sub]
      map_smul_right' := fun r p => by
        rw [Prod.smul_fst, Prod.smul_snd, f.map_smul_right', b₂.map_smul_right', smul_sub] }
  let σ : BimodHom Γ B₂ (B₁ × F₂) :=
    { toFun := fun z => (g.toFun z, a₂.toFun z)
      map_add' := fun z₁ z₂ => Prod.ext (g.map_add' z₁ z₂) (a₂.map_add' z₁ z₂)
      map_smul_left' := fun r z => Prod.ext (g.map_smul_left' r z) (a₂.map_smul_left' r z)
      map_smul_right' := fun r z => Prod.ext (g.map_smul_right' r z) (a₂.map_smul_right' r z) }
  have hφσ : ∀ z : B₂, φ.toFun (σ.toFun z) = z := fun z => by
    change f.toFun (g.toFun z) - b₂.toFun (a₂.toFun z) = z
    have := h₂ z
    change f.toFun (g.toFun z) - z = b₂.toFun (a₂.toFun z) at this
    rw [← this, sub_sub_cancel]
  have h0_φ : φ.toFun 0 = 0 := by
    have := φ.map_add' 0 0; rw [add_zero] at this
    exact add_left_cancel (this.symm.trans (add_zero _).symm)
  let Ksub : Submodule k (B₁ × F₂) :=
    { carrier := { p | φ.toFun p = 0 }
      add_mem' := fun {p₁ p₂} hp₁ hp₂ => by
        change φ.toFun (p₁ + p₂) = 0; rw [φ.map_add', hp₁, hp₂, add_zero]
      zero_mem' := h0_φ
      smul_mem' := fun c {p} hp => by
        change φ.toFun (c • p) = 0
        rw [← algebraMap_smul Γ c p, φ.map_smul_left', hp, smul_zero] }
  let _ : Module Γ Ksub :=
    { smul := fun r p => ⟨r • p.1, by change φ.toFun (r • p.1) = 0; rw [φ.map_smul_left', p.2, smul_zero]⟩
      one_smul := fun p => Subtype.ext (one_smul Γ p.1)
      mul_smul := fun r s p => Subtype.ext (mul_smul r s p.1)
      smul_zero := fun r => Subtype.ext (smul_zero r)
      smul_add := fun r p₁ p₂ => Subtype.ext (smul_add r p₁.1 p₂.1)
      add_smul := fun r s p => Subtype.ext (add_smul r s p.1)
      zero_smul := fun p => Subtype.ext (zero_smul Γ p.1) }
  let _ : Module Γᵐᵒᵖ Ksub :=
    { smul := fun r p => ⟨r • p.1, by change φ.toFun (r • p.1) = 0; rw [φ.map_smul_right', p.2, smul_zero]⟩
      one_smul := fun p => Subtype.ext (one_smul Γᵐᵒᵖ p.1)
      mul_smul := fun r s p => Subtype.ext (mul_smul r s p.1)
      smul_zero := fun r => Subtype.ext (smul_zero r)
      smul_add := fun r p₁ p₂ => Subtype.ext (smul_add r p₁.1 p₂.1)
      add_smul := fun r s p => Subtype.ext (add_smul r s p.1)
      zero_smul := fun p => Subtype.ext (zero_smul Γᵐᵒᵖ p.1) }
  have : SMulCommClass Γ Γᵐᵒᵖ Ksub := ⟨fun r s p => Subtype.ext (smul_comm r s p.1)⟩
  have : IsScalarTower k Γ Ksub := ⟨fun c r p => Subtype.ext (smul_assoc c r p.1)⟩
  have : IsScalarTower k Γᵐᵒᵖ Ksub := ⟨fun c r p => Subtype.ext (smul_assoc c r p.1)⟩
  let eSplit : BimodEquiv Γ (B₁ × F₂) (B₂ × Ksub) :=
    { toFun := fun p => (φ.toFun p, ⟨p - σ.toFun (φ.toFun p), by
        change φ.toFun (p - σ.toFun (φ.toFun p)) = 0
        have hsub : ∀ u v, φ.toFun (u - v) = φ.toFun u - φ.toFun v := fun u v => by
          have := φ.map_add' (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
        rw [hsub, hφσ, sub_self]⟩)
      invFun := fun q => σ.toFun q.1 + q.2.1
      left_inv := fun p => by simp
      right_inv := fun ⟨z, ⟨k, hk⟩⟩ => by
        apply Prod.ext
        · change φ.toFun (σ.toFun z + k) = z
          rw [φ.map_add', hφσ, hk, add_zero]
        · apply Subtype.ext
          change σ.toFun z + k - σ.toFun (φ.toFun (σ.toFun z + k)) = k
          rw [φ.map_add', hφσ, hk, add_zero, add_sub_cancel_left]
      map_add' := fun p₁ p₂ => Prod.ext (φ.map_add' p₁ p₂) (Subtype.ext (by
        change p₁ + p₂ - σ.toFun (φ.toFun (p₁ + p₂)) = (p₁ - σ.toFun (φ.toFun p₁)) + (p₂ - σ.toFun (φ.toFun p₂))
        rw [φ.map_add', σ.map_add']; abel))
      map_smul_left' := fun r p => Prod.ext (φ.map_smul_left' r p) (Subtype.ext (by
        change r • p - σ.toFun (φ.toFun (r • p)) = r • (p - σ.toFun (φ.toFun p))
        rw [φ.map_smul_left', σ.map_smul_left', smul_sub]))
      map_smul_right' := fun r p => Prod.ext (φ.map_smul_right' r p) (Subtype.ext (by
        change r • p - σ.toFun (φ.toFun (r • p)) = r • (p - σ.toFun (φ.toFun p))
        rw [φ.map_smul_right', σ.map_smul_right', smul_sub])) }
  let sK : BimodHom Γ Ksub (Fin (d₁ + d₂) → FreeBimod k Γ) :=
    { toFun := fun p => Fin.append (a₁.toFun p.1.1) p.1.2
      map_add' := fun p₁ p₂ => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change Fin.append (a₁.toFun (p₁.1.1 + p₂.1.1)) _ (Fin.castAdd d₂ j) = _
          simp [a₁.map_add']
        · change Fin.append _ (p₁.1.2 + p₂.1.2) (Fin.natAdd d₁ j) = _
          simp; rfl
      map_smul_left' := fun r p => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change Fin.append (a₁.toFun (r • p.1.1)) _ (Fin.castAdd d₂ j) = r • _
          simp [a₁.map_smul_left']
        · change Fin.append _ (r • p.1.2) (Fin.natAdd d₁ j) = r • _
          simp; rfl
      map_smul_right' := fun r p => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change Fin.append (a₁.toFun (r • p.1.1)) _ (Fin.castAdd d₂ j) = r • _
          simp [a₁.map_smul_right']
        · change Fin.append _ (r • p.1.2) (Fin.natAdd d₁ j) = r • _
          simp; rfl }
  let projK (q : B₁ × F₂) : Ksub :=
    ⟨q - σ.toFun (φ.toFun q), by
      change φ.toFun (q - σ.toFun (φ.toFun q)) = 0
      have hsub : ∀ u v, φ.toFun (u - v) = φ.toFun u - φ.toFun v := fun u v => by
        have := φ.map_add' (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [hsub, hφσ, sub_self]⟩
  let v₀ : BimodHom Γ (Fin (d₁ + d₂) → FreeBimod k Γ) (B₁ × F₂) :=
    { toFun := fun w =>
        (g.toFun (b₂.toFun (fun j => w (Fin.natAdd d₁ j))) - b₁.toFun (fun j => w (Fin.castAdd d₂ j)),
         fun j => w (Fin.natAdd d₁ j))
      map_add' := fun w₁ w₂ => Prod.ext (by
        have h1 : (fun j : Fin d₁ => (w₁ + w₂) (Fin.castAdd d₂ j)) =
            (fun j => w₁ (Fin.castAdd d₂ j)) + (fun j => w₂ (Fin.castAdd d₂ j)) := rfl
        have h2 : (fun j : Fin d₂ => (w₁ + w₂) (Fin.natAdd d₁ j)) =
            (fun j => w₁ (Fin.natAdd d₁ j)) + (fun j => w₂ (Fin.natAdd d₁ j)) := rfl
        dsimp only [Prod.fst_add]
        rw [h1, h2, b₂.map_add', g.map_add', b₁.map_add']; abel) rfl
      map_smul_left' := fun r w => Prod.ext (by
        have h1 : (fun j : Fin d₁ => (r • w) (Fin.castAdd d₂ j)) = r • (fun j => w (Fin.castAdd d₂ j)) := rfl
        have h2 : (fun j : Fin d₂ => (r • w) (Fin.natAdd d₁ j)) = r • (fun j => w (Fin.natAdd d₁ j)) := rfl
        dsimp only [Prod.smul_fst]
        rw [h1, h2, b₂.map_smul_left', g.map_smul_left', b₁.map_smul_left', smul_sub]) rfl
      map_smul_right' := fun r w => Prod.ext (by
        have h1 : (fun j : Fin d₁ => (r • w) (Fin.castAdd d₂ j)) = r • (fun j => w (Fin.castAdd d₂ j)) := rfl
        have h2 : (fun j : Fin d₂ => (r • w) (Fin.natAdd d₁ j)) = r • (fun j => w (Fin.natAdd d₁ j)) := rfl
        dsimp only [Prod.smul_fst]
        rw [h1, h2, b₂.map_smul_right', g.map_smul_right', b₁.map_smul_right', smul_sub]) rfl }
  let rK : BimodHom Γ (Fin (d₁ + d₂) → FreeBimod k Γ) Ksub :=
    { toFun := fun w => projK (v₀.toFun w)
      map_add' := fun w₁ w₂ => Subtype.ext (by
        change v₀.toFun (w₁ + w₂) - σ.toFun (φ.toFun (v₀.toFun (w₁ + w₂))) =
          (v₀.toFun w₁ - σ.toFun (φ.toFun (v₀.toFun w₁))) + (v₀.toFun w₂ - σ.toFun (φ.toFun (v₀.toFun w₂)))
        rw [v₀.map_add', φ.map_add', σ.map_add']; abel)
      map_smul_left' := fun r w => Subtype.ext (by
        change v₀.toFun (r • w) - σ.toFun (φ.toFun (v₀.toFun (r • w))) =
          r • (v₀.toFun w - σ.toFun (φ.toFun (v₀.toFun w)))
        rw [v₀.map_smul_left', φ.map_smul_left', σ.map_smul_left', smul_sub])
      map_smul_right' := fun r w => Subtype.ext (by
        change v₀.toFun (r • w) - σ.toFun (φ.toFun (v₀.toFun (r • w))) =
          r • (v₀.toFun w - σ.toFun (φ.toFun (v₀.toFun w)))
        rw [v₀.map_smul_right', φ.map_smul_right', σ.map_smul_right', smul_sub]) }
  have hrKsK : ∀ p : Ksub, rK.toFun (sK.toFun p) = p := by
    rintro ⟨⟨x, y⟩, hxy⟩
    have hv₀ : v₀.toFun (sK.toFun ⟨(x, y), hxy⟩) = (x, y) := by
      have hw₁ : (fun j : Fin d₁ => Fin.append (a₁.toFun x) y (Fin.castAdd d₂ j)) = a₁.toFun x := by
        funext j; simp
      have hw₂ : (fun j : Fin d₂ => Fin.append (a₁.toFun x) y (Fin.natAdd d₁ j)) = y := by
        funext j; simp
      apply Prod.ext
      · change g.toFun (b₂.toFun (fun j => Fin.append (a₁.toFun x) y (Fin.natAdd d₁ j))) -
          b₁.toFun (fun j => Fin.append (a₁.toFun x) y (Fin.castAdd d₂ j)) = x
        rw [hw₁, hw₂]
        have hfxy : f.toFun x = b₂.toFun y := sub_eq_zero.mp hxy
        rw [← hfxy]
        have hx := h₁ x
        change g.toFun (f.toFun x) - x = b₁.toFun (a₁.toFun x) at hx
        rw [← hx, sub_sub_cancel]
      · exact hw₂
    apply Subtype.ext
    change v₀.toFun (sK.toFun ⟨(x, y), hxy⟩) - σ.toFun (φ.toFun (v₀.toFun (sK.toFun ⟨(x, y), hxy⟩))) = (x, y)
    rw [hv₀, hxy]
    have hσ0 : σ.toFun 0 = 0 := by
      have := σ.map_add' 0 0; rw [add_zero] at this
      exact add_left_cancel (this.symm.trans (add_zero _).symm)
    rw [hσ0, sub_zero]
  have htrK : Matrix.trace (D.leftMatrix Ksub) = Matrix.trace (D.rightMatrix Ksub) :=
    D.trace_leftMatrix_eq_rightMatrix_of_summand_freeBimod sK rK hrKsK
  have htrF2 : Matrix.trace (D.leftMatrix F₂) = Matrix.trace (D.rightMatrix F₂) :=
    D.trace_leftMatrix_eq_rightMatrix_of_summand_freeBimod
      ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      (fun _ => rfl)
  have hL := congrArg Matrix.trace ((D.leftMatrix_of_bimodEquiv eSplit).symm.trans
    (D.leftMatrix_prod (B₁ := B₁) (B₂ := F₂)))
  have hL2 := congrArg Matrix.trace (D.leftMatrix_prod (B₁ := B₂) (B₂ := Ksub))
  have hR := congrArg Matrix.trace ((D.rightMatrix_of_bimodEquiv eSplit).symm.trans
    (D.rightMatrix_prod (B₁ := B₁) (B₂ := F₂)))
  have hR2 := congrArg Matrix.trace (D.rightMatrix_prod (B₁ := B₂) (B₂ := Ksub))
  rw [Matrix.trace_add] at hL hL2 hR hR2
  linarith

end StableInvariance

end ExactCategoriesProjectiveInjective.Bimodule
