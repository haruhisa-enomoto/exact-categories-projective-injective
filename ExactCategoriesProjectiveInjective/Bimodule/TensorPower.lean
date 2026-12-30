/-
Copyright (c) 2026 Resolving subcategory counting formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExactCategoriesProjectiveInjective.Bimodule.CharacterSpace
public import ExactCategoriesProjectiveInjective.Bimodule.StableTrace
public import ExactCategoriesProjectiveInjective.Bimodule.WittLift

/-!
# Iterated bimodule tensor powers, cyclic rotations, and block composition

This file develops the bimodule infrastructure for the all-characteristic powered closing lemma:

1. Quotient reductions `PrimePowerReduction.quotient` modulo `p^{u+1}` (`u ≤ r`) and the base case
   `r = 0` identifying `poweredTrace` with the ordinary `k`-linear trace.
2. Left-associated iterated tensor powers `BimodPow k Γ B n` (`B^0 = Γ`, `B^{n+1} = B^n ⊗_Γ B`),
   associativity/multiplication equivalences, `SplitData.leftMatrix_bimodPow`,
   `SplitData.rightMatrix_bimodPow`, and stable trace invariance `tr(V^n) - tr(U^n) = tr(V) - tr(U)`.
3. The `n`-fold cyclic rotation operator `rotPowOp n f` on `CyclicForms k Γ (B^n ⊗ X)`, the pure
   cyclic rotation `cyclicRot` on `CyclicForms k Γ (B^{n+1})` with `(cyclicRot)^{n+1} = id`, and
   block composition `blockComp` satisfying `transferOp (blockComp g) = T_{g_0} ∘ ⋯ ∘ T_{g_{d-1}}`
   and `rotPowOp q (blockComp g) ≈ rotPowOp (d * q) g_0 ∘ ⋯ ∘ rotPowOp (d * q) g_{d-1}`.
-/

@[expose] public section

open scoped TensorProduct Matrix ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod
open MulOpposite

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u w

/-! ### 1. Quotient reductions and base case `r = 0` -/

section QuotientReduction

variable {p r : ℕ} [Fact p.Prime] {O k : Type u} [CommRing O] [Field k]

omit [Fact p.Prime] in
theorem PrimePowerReduction.map_p_eq_zero (red : PrimePowerReduction p r O k) :
    red.toRingHom (p : O) = 0 :=
  (red.ker_eq_p (p : O)).mpr ⟨1, (mul_one (p : O)).symm⟩

/-- Quotient of a `PrimePowerReduction p r O k` to a `PrimePowerReduction p u (O ⧸ (p^{u+1})) k`
for any `u ≤ r`. -/
noncomputable def PrimePowerReduction.quotient (red : PrimePowerReduction p r O k)
    (u : ℕ) (_hu : u ≤ r) :
    PrimePowerReduction p u (O ⧸ Ideal.span {(p : O) ^ (u + 1)}) k where
  toRingHom := Ideal.Quotient.lift (Ideal.span {(p : O) ^ (u + 1)}) red.toRingHom fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, red.map_p_eq_zero, zero_pow (Nat.succ_ne_zero u), zero_mul]
  surjective := fun a => by
    obtain ⟨x, rfl⟩ := red.surjective a
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  ker_eq_p := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change red.toRingHom x = 0 ↔ ∃ y, Ideal.Quotient.mk _ x = (p : _) * y
    rw [red.ker_eq_p]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, map_natCast]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)}) (x - (p : O) * y) = 0 := by
        rw [map_sub, map_mul, map_natCast, hy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
      obtain ⟨z, hz⟩ := hsub
      refine ⟨y + (p : O) ^ u * z, ?_⟩
      have : x = (p : O) * y + (p : O) ^ (u + 1) * z := eq_add_of_sub_eq' hz
      rw [this, pow_succ', mul_assoc, ← mul_add]
  p_pow_eq_zero := by
    have h : (p : O ⧸ Ideal.span {(p : O) ^ (u + 1)}) ^ (u + 1) =
        Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)}) ((p : O) ^ (u + 1)) := by
      rw [map_pow, map_natCast]
    rw [h, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl

omit [Fact p.Prime] in
/-- If `a ≡ b (mod p^{u+1})` in `O`, then `p^{r - u} * a = p^{r - u} * b` in `O`. -/
theorem PrimePowerReduction.mul_pow_eq_of_quotient_eq (red : PrimePowerReduction p r O k)
    {u : ℕ} (hu : u ≤ r) {a b : O}
    (h : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)}) a =
      Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)}) b) :
    (p : O) ^ (r - u) * a = (p : O) ^ (r - u) * b := by
  have hsub : a - b ∈ Ideal.span {(p : O) ^ (u + 1)} :=
    Ideal.Quotient.eq.mp h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hsub
  rw [← sub_eq_zero, ← mul_sub, hz, ← mul_assoc, ← pow_add]
  have hexp : r - u + (u + 1) = r + 1 := by omega
  rw [hexp, red.p_pow_eq_zero, zero_mul]

/-- The quotient of `tr(A^(p^u))` modulo `p^{u+1}` equals `poweredTrace (red.quotient u hu) f`
whenever `A` reduces to the matrix of `f`. -/
theorem PrimePowerReduction.mk_trace_pow_eq_poweredTrace (red : PrimePowerReduction p r O k)
    {u : ℕ} (hu : u ≤ r) {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V) (f : V →ₗ[k] V)
    (A : Matrix (Fin d) (Fin d) O)
    (hA : A.map red.toRingHom = LinearMap.toMatrix b b f) :
    Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)}) (Matrix.trace (A ^ (p ^ u))) =
      poweredTrace (red.quotient u hu) f := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : O) ^ (u + 1)})
  have hmap : (A.map q).map (red.quotient u hu).toRingHom = LinearMap.toMatrix b b f := by
    rw [← hA]
    ext i j
    simp only [Matrix.map_apply]
    rfl
  rw [poweredTrace_eq_trace_pow (red.quotient u hu) b f (A.map q) hmap]
  have hpow : (A.map q) ^ (p ^ u) = (A ^ (p ^ u)).map q := by
    exact (map_pow (q.mapMatrix) A (p ^ u)).symm
  rw [hpow]
  unfold Matrix.trace Matrix.diag
  rw [map_sum]
  rfl

omit [Fact p.Prime] in
/-- At `r = 0`, `red.toRingHom : O →+* k` is injective and maps `poweredTrace red f` to
`LinearMap.trace k V f`. -/
theorem PrimePowerReduction.injective_of_r_zero (red : PrimePowerReduction p 0 O k) :
    Function.Injective red.toRingHom := by
  intro a b hab
  have h0 : red.toRingHom (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨y, hy⟩ := (red.ker_eq_p (a - b)).mp h0
  have hp0 : (p : O) = 0 := by simpa using red.p_pow_eq_zero
  rw [hp0, zero_mul] at hy
  exact sub_eq_zero.mp hy

theorem PrimePowerReduction.map_poweredTrace_r_zero (red : PrimePowerReduction p 0 O k)
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] V) :
    red.toRingHom (poweredTrace red f) = LinearMap.trace k V f := by
  let b := Module.finBasis k V
  let A := liftMatrix red (LinearMap.toMatrix b b f)
  rw [poweredTrace_eq_trace_pow red b f A (map_liftMatrix red _), pow_zero, pow_one,
    LinearMap.trace_eq_matrix_trace k b f]
  unfold Matrix.trace Matrix.diag
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun (map_liftMatrix red (LinearMap.toMatrix b b f)) i) i
  exact this

end QuotientReduction

/-! ### 2. Left-associated iterated bimodule tensor powers `BimodPow` -/

section BimodEquivAPI

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Composition of `BimodEquiv`s. -/
def BimodEquiv.trans {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    (e₁ : BimodEquiv Γ X Y) (e₂ : BimodEquiv Γ Y Z) : BimodEquiv Γ X Z where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  left_inv x := (congrArg e₁.invFun (e₂.left_inv (e₁.toFun x))).trans (e₁.left_inv x)
  right_inv z := (congrArg e₂.toFun (e₁.right_inv (e₂.invFun z))).trans (e₂.right_inv z)
  map_add' x₁ x₂ := (congrArg e₂.toFun (e₁.map_add' x₁ x₂)).trans (e₂.map_add' _ _)
  map_smul_left' r x := (congrArg e₂.toFun (e₁.map_smul_left' r x)).trans (e₂.map_smul_left' r _)
  map_smul_right' r x := (congrArg e₂.toFun (e₁.map_smul_right' r x)).trans (e₂.map_smul_right' r _)

/-- Reflexive `BimodEquiv`. -/
def BimodEquiv.refl (X : Type u)
    [AddCommGroup X] [Module Γ X] [Module Γᵐᵒᵖ X] : BimodEquiv Γ X X where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul_left' _ _ := rfl
  map_smul_right' _ _ := rfl

/-- Tensor product of two `BimodEquiv`s. -/
noncomputable def bimodTensorEquiv {X₁ X₂ Y₁ Y₂ : Type u}
    [AddCommGroup X₁] [Module k X₁] [Module Γ X₁] [Module Γᵐᵒᵖ X₁]
    [SMulCommClass Γ Γᵐᵒᵖ X₁] [IsScalarTower k Γ X₁] [IsScalarTower k Γᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module k X₂] [Module Γ X₂] [Module Γᵐᵒᵖ X₂]
    [SMulCommClass Γ Γᵐᵒᵖ X₂] [IsScalarTower k Γ X₂] [IsScalarTower k Γᵐᵒᵖ X₂]
    [AddCommGroup Y₁] [Module k Y₁] [Module Γ Y₁] [Module Γᵐᵒᵖ Y₁]
    [SMulCommClass Γ Γᵐᵒᵖ Y₁] [IsScalarTower k Γ Y₁] [IsScalarTower k Γᵐᵒᵖ Y₁]
    [AddCommGroup Y₂] [Module k Y₂] [Module Γ Y₂] [Module Γᵐᵒᵖ Y₂]
    [SMulCommClass Γ Γᵐᵒᵖ Y₂] [IsScalarTower k Γ Y₂] [IsScalarTower k Γᵐᵒᵖ Y₂]
    (e₁ : BimodEquiv Γ X₁ Y₁) (e₂ : BimodEquiv Γ X₂ Y₂) :
    BimodEquiv Γ (BalancedTensor k Γ X₁ X₂) (BalancedTensor k Γ Y₁ Y₂) :=
  let toF := bimodTensorMap (k := k) e₁.toBimodHom e₂.toBimodHom
  let invF := bimodTensorMap (k := k) e₁.symm.toBimodHom e₂.symm.toBimodHom
  { toFun := toF.toFun
    invFun := invF.toFun
    left_inv := fun z => by
      induction z using balancedTensor_inductionOn with
      | tmul x₁ x₂ =>
        change BalancedTensor.tmul (e₁.invFun (e₁.toFun x₁)) (e₂.invFun (e₂.toFun x₂)) =
          BalancedTensor.tmul x₁ x₂
        rw [e₁.left_inv, e₂.left_inv]
      | add z₁ z₂ h₁ h₂ => rw [toF.map_add', invF.map_add', h₁, h₂]
    right_inv := fun w => by
      induction w using balancedTensor_inductionOn with
      | tmul y₁ y₂ =>
        change BalancedTensor.tmul (e₁.toFun (e₁.invFun y₁)) (e₂.toFun (e₂.invFun y₂)) =
          BalancedTensor.tmul y₁ y₂
        rw [e₁.right_inv, e₂.right_inv]
      | add w₁ w₂ h₁ h₂ => rw [invF.map_add', toF.map_add', h₁, h₂]
    map_add' := toF.map_add'
    map_smul_left' := toF.map_smul_left'
    map_smul_right' := toF.map_smul_right' }

/-- `BimodOp (X ⊗_Γ Y) ≃ BimodOp Y ⊗_{Γᵐᵒᵖ} BimodOp X` as a `Γᵐᵒᵖ`-bimodule isomorphism. -/
noncomputable def BimodOp.balancedTensorBimodEquiv {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] :
    BimodEquiv Γᵐᵒᵖ (BimodOp (BalancedTensor k Γ X Y))
      (BalancedTensor k Γᵐᵒᵖ (BimodOp Y) (BimodOp X)) :=
  let eOp := (BimodOp.balancedTensorEquiv (k := k) (Γ := Γ) (X := X) (Y := Y)).symm
  { toFun := eOp
    invFun := eOp.symm
    left_inv := eOp.symm_apply_apply
    right_inv := eOp.apply_symm_apply
    map_add' := eOp.map_add
    map_smul_left' := fun r ⟨z⟩ => by
      induction z using balancedTensor_inductionOn with
      | tmul x y => rfl
      | add z₁ z₂ h₁ h₂ =>
        change eOp (r • (BimodOp.mk z₁ + BimodOp.mk z₂)) =
          r • eOp (BimodOp.mk z₁ + BimodOp.mk z₂)
        rw [smul_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂
    map_smul_right' := fun r ⟨z⟩ => by
      induction z using balancedTensor_inductionOn with
      | tmul x y => rfl
      | add z₁ z₂ h₁ h₂ =>
        change eOp (r • (BimodOp.mk z₁ + BimodOp.mk z₂)) =
          r • eOp (BimodOp.mk z₁ + BimodOp.mk z₂)
        rw [smul_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂ }

/-- `BalancedTensor k Γ B₁ B₂` is left-projective when both `B₁` and `B₂` are left-projective
and finite-dimensional over `k`. -/
instance instBalancedTensorProjectiveLeft [Module.Finite k Γ] {B₁ B₂ : Type u}
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [Module.Finite k B₁] [Module.Projective Γ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₂] [Module.Projective Γ B₂] :
    Module.Projective Γ (BalancedTensor k Γ B₁ B₂) := by
  have : Module.Finite Γ B₂ := Module.Finite.of_restrictScalars_finite k Γ B₂
  exact balancedTensor_leftProjective (k := k) (Γ := Γ) (B := B₁) (Q := B₂)

end BimodEquivAPI

section BimodPow

variable (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
variable (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
  [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]

/-- Bundled `Γ`-bimodule over `k`, used to build iterated balanced tensor powers by recursion
while carrying all bimodule typeclass instances simultaneously. -/
structure BimodBundle (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ] where
  carrier : Type u
  instAddCommGroup : AddCommGroup carrier
  instModuleK : Module k carrier
  instModuleLeft : Module Γ carrier
  instModuleRight : Module Γᵐᵒᵖ carrier
  instSMulCommClass : SMulCommClass Γ Γᵐᵒᵖ carrier
  instIsScalarTowerLeft : IsScalarTower k Γ carrier
  instIsScalarTowerRight : IsScalarTower k Γᵐᵒᵖ carrier

/-- Recursive bundled construction of the left-associated iterated tensor power `B^n`. -/
@[reducible] noncomputable def bimodPowBundle (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ℕ → BimodBundle k Γ
  | 0 => ⟨Γ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance⟩
  | n + 1 =>
    let prev := bimodPowBundle k Γ B n
    letI := prev.instAddCommGroup
    letI := prev.instModuleK
    letI := prev.instModuleLeft
    letI := prev.instModuleRight
    letI := prev.instSMulCommClass
    letI := prev.instIsScalarTowerLeft
    letI := prev.instIsScalarTowerRight
    ⟨BalancedTensor k Γ prev.carrier B, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Left-associated iterated balanced tensor power of a `Γ`-bimodule `B`:
`BimodPow k Γ B 0 = Γ`, `BimodPow k Γ B (n + 1) = (BimodPow k Γ B n) ⊗_Γ B`. -/
abbrev BimodPow (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (n : ℕ) : Type u :=
  (bimodPowBundle k Γ B n).carrier

namespace BimodPow

noncomputable instance instAddCommGroup (n : ℕ) : AddCommGroup (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instAddCommGroup

noncomputable instance instModuleK (n : ℕ) : Module k (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instModuleK

noncomputable instance instModuleLeft (n : ℕ) : Module Γ (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instModuleLeft

noncomputable instance instModuleRight' (n : ℕ) : Module Γᵐᵒᵖ (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instModuleRight

noncomputable instance instSMulCommClass' (n : ℕ) : SMulCommClass Γ Γᵐᵒᵖ (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instSMulCommClass

noncomputable instance instIsScalarTowerLeft' (n : ℕ) : IsScalarTower k Γ (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instIsScalarTowerLeft

noncomputable instance instIsScalarTowerRight' (n : ℕ) : IsScalarTower k Γᵐᵒᵖ (BimodPow k Γ B n) :=
  (bimodPowBundle k Γ B n).instIsScalarTowerRight

instance instModuleFinite [Module.Finite k Γ] [Module.Finite k B] :
    ∀ n : ℕ, Module.Finite k (BimodPow k Γ B n)
  | 0 => inferInstanceAs (Module.Finite k Γ)
  | n + 1 =>
    letI := instModuleFinite n
    inferInstanceAs (Module.Finite k (BalancedTensor k Γ (BimodPow k Γ B n) B))

instance instProjectiveLeft [Module.Finite k Γ] [Module.Finite k B] [Module.Projective Γ B] :
    ∀ n : ℕ, Module.Projective Γ (BimodPow k Γ B n)
  | 0 => inferInstanceAs (Module.Projective Γ Γ)
  | n + 1 =>
    letI := instProjectiveLeft n
    letI : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
    balancedTensor_leftProjective (k := k) (Γ := Γ) (B := BimodPow k Γ B n) (Q := B)

/-- Right projectivity of `B₁ ⊗_Γ B₂` when both `B₁, B₂` are right projective. -/
theorem balancedTensor_rightProjective [Module.Finite k Γ]
    (B₁ B₂ : Type u) [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [Module.Finite k B₁] [Module.Projective Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₂] [Module.Projective Γᵐᵒᵖ B₂] :
    Module.Projective Γᵐᵒᵖ (BalancedTensor k Γ B₁ B₂) := by
  have : Module.Finite Γᵐᵒᵖ (BimodOp B₁) := Module.Finite.of_restrictScalars_finite k Γᵐᵒᵖ (BimodOp B₁)
  have hleft : Module.Projective Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B₂) (BimodOp B₁)) :=
    balancedTensor_leftProjective (k := k) (Γ := Γᵐᵒᵖ) (B := BimodOp B₂) (Q := BimodOp B₁)
  let eOp := BimodOp.balancedTensorBimodEquiv (k := k) (Γ := Γ) (X := B₁) (Y := B₂)
  let eMod : BalancedTensor k Γᵐᵒᵖ (BimodOp B₂) (BimodOp B₁) ≃ₗ[Γᵐᵒᵖ] BalancedTensor k Γ B₁ B₂ :=
    { toFun := fun w => (eOp.symm.toFun w).val
      invFun := fun z => eOp.toFun ⟨z⟩
      left_inv := fun w => by
        change eOp.toFun (eOp.symm.toFun w) = w
        exact eOp.right_inv w
      right_inv := fun z => by
        change (eOp.symm.toFun (eOp.toFun ⟨z⟩)).val = z
        exact congrArg BimodOp.val (eOp.left_inv ⟨z⟩)
      map_add' := fun w₁ w₂ => congrArg BimodOp.val (eOp.symm.map_add' w₁ w₂)
      map_smul' := fun r w => congrArg BimodOp.val (eOp.symm.map_smul_left' r w) }
  exact Module.Projective.of_equiv eMod

instance instProjectiveRight [Module.Finite k Γ] [Module.Finite k B] [Module.Projective Γᵐᵒᵖ B] :
    ∀ n : ℕ, Module.Projective Γᵐᵒᵖ (BimodPow k Γ B n)
  | 0 => by
    let e : Γᵐᵒᵖ ≃ₗ[Γᵐᵒᵖ] Γ :=
      { toFun := MulOpposite.unop
        invFun := MulOpposite.op
        left_inv := MulOpposite.op_unop
        right_inv := MulOpposite.unop_op
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          change (r * x).unop = r • x.unop
          rw [MulOpposite.unop_mul]; rfl }
    exact Module.Projective.of_equiv e
  | n + 1 =>
    letI := instProjectiveRight n
    balancedTensor_rightProjective k Γ (BimodPow k Γ B n) B

/-- `BimodPow k Γ B 1 = Γ ⊗_Γ B ≃ B`. -/
noncomputable def powOneEquiv : BimodEquiv Γ (BimodPow k Γ B 1) B :=
  bimodLid (k := k) (Γ := Γ) (X := B)

/-- `B^m ⊗_Γ B^n ≃ B^{m + n}` by induction on `n`. -/
noncomputable def powAddEquiv (m : ℕ) :
    ∀ n : ℕ, BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ B m) (BimodPow k Γ B n))
      (BimodPow k Γ B (m + n))
  | 0 => bimodRid (k := k) (Γ := Γ) (X := BimodPow k Γ B m)
  | n + 1 =>
    (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := BimodPow k Γ B n) (Z := B)).symm.trans
      (bimodTensorEquiv (powAddEquiv m n) (BimodEquiv.refl B))

/-- `B ⊗_Γ B^n ≃ B^{n + 1}` by direct induction on `n` (without `Nat.add_comm` casts). -/
noncomputable def succLeftEquiv :
    ∀ n : ℕ, BimodEquiv Γ (BalancedTensor k Γ B (BimodPow k Γ B n)) (BimodPow k Γ B (n + 1))
  | 0 => (bimodRid (k := k) (Γ := Γ) (X := B)).trans (bimodLid (k := k) (Γ := Γ) (X := B)).symm
  | n + 1 =>
    (bimodAssoc (k := k) (Γ := Γ) (X := B) (Y := BimodPow k Γ B n) (Z := B)).symm.trans
      (bimodTensorEquiv (succLeftEquiv n) (BimodEquiv.refl B))

theorem succLeftEquiv_zero_tmul (b : B) (r : Γ) :
    (succLeftEquiv k Γ B 0).toFun (BalancedTensor.tmul b r) =
      BalancedTensor.tmul (1 : Γ) (MulOpposite.op r • b) := rfl

theorem succLeftEquiv_succ_tmul (n : ℕ) (b : B) (w : BimodPow k Γ B n) (b' : B) :
    (succLeftEquiv k Γ B (n + 1)).toFun (BalancedTensor.tmul b (BalancedTensor.tmul w b')) =
      BalancedTensor.tmul ((succLeftEquiv k Γ B n).toFun (BalancedTensor.tmul b w)) b' := rfl

theorem succLeftEquiv_symm_zero_tmul (r : Γ) (b : B) :
    (succLeftEquiv k Γ B 0).symm.toFun (BalancedTensor.tmul r b) =
      BalancedTensor.tmul (r • b) (1 : Γ) := rfl

theorem succLeftEquiv_symm_succ_tmul (n : ℕ) (w : BimodPow k Γ B (n + 1)) (b' : B) :
    (succLeftEquiv k Γ B (n + 1)).symm.toFun (BalancedTensor.tmul w b') =
      (bimodAssoc (k := k) (Γ := Γ)).toFun
        (BalancedTensor.tmul ((succLeftEquiv k Γ B n).symm.toFun w) b') := rfl

/-- `(B^d)^q ≃ B^{d * q}` by induction on `q` (`d * (q + 1) = d * q + d` is definitional). -/
noncomputable def powMulEquiv (d : ℕ) :
    ∀ q : ℕ, BimodEquiv Γ (BimodPow k Γ (BimodPow k Γ B d) q) (BimodPow k Γ B (d * q))
  | 0 => BimodEquiv.refl Γ
  | q + 1 =>
    (bimodTensorEquiv (powMulEquiv d q) (BimodEquiv.refl (BimodPow k Γ B d))).trans
      (powAddEquiv k Γ B (d * q) d)

/-- `BimodOp (BimodPow k Γ B n) ≃ BimodPow k Γᵐᵒᵖ (BimodOp B) n` reversing tensor order. -/
noncomputable def opEquiv :
    ∀ n : ℕ, BimodEquiv Γᵐᵒᵖ (BimodOp (BimodPow k Γ B n)) (BimodPow k Γᵐᵒᵖ (BimodOp B) n)
  | 0 =>
    { toFun := fun ⟨r⟩ => MulOpposite.op r
      invFun := fun r => ⟨r.unop⟩
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun ⟨_⟩ ⟨_⟩ => MulOpposite.op_add _ _
      map_smul_left' := fun r ⟨x⟩ => by
        change MulOpposite.op (x * r.unop) = r * MulOpposite.op x
        rw [MulOpposite.op_mul, MulOpposite.op_unop]
      map_smul_right' := fun r ⟨x⟩ => by
        change MulOpposite.op (r.unop.unop * x) = MulOpposite.op x * r.unop
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  | n + 1 =>
    (BimodOp.balancedTensorBimodEquiv (k := k) (Γ := Γ) (X := BimodPow k Γ B n) (Y := B)).trans
      ((bimodTensorEquiv (BimodEquiv.refl (BimodOp B)) (opEquiv n)).trans
        (succLeftEquiv k Γᵐᵒᵖ (BimodOp B) n))

/-- `D.leftMatrix (BimodPow k Γ B n) = (D.leftMatrix B) ^ n`. -/
theorem leftMatrix_bimodPow [Module.Finite k Γ] [Module.Finite k B] [Module.Projective Γ B]
    (D : SplitData k Γ) :
    ∀ n : ℕ, D.leftMatrix (BimodPow k Γ B n) = (D.leftMatrix B) ^ n
  | 0 => by
    rw [pow_zero]
    ext i j
    change (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
        (M := BalancedTensor k Γ (SplitSimpleRight D i) Γ) (D.p j)) : ℤ) =
      (1 : Matrix (Fin D.m) (Fin D.m) ℤ) i j
    let eRid : BalancedTensor k Γ (SplitSimpleRight D i) Γ ≃ₗ[k] SplitSimpleRight D i :=
      balancedRid (k := k) (Γ := Γ) (M := SplitSimpleRight D i)
    have hact : ∀ z, eRid (MulOpposite.op (D.p j) • z) = MulOpposite.op (D.p j) • eRid z := fun z => by
      induction z using balancedTensor_inductionOn with
      | tmul v r =>
        change MulOpposite.op (r * D.p j) • v = MulOpposite.op (D.p j) • (MulOpposite.op r • v)
        rw [MulOpposite.op_mul, mul_smul]
      | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    let eP : SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ (SplitSimpleRight D i) Γ) (D.p j) ≃ₗ[k]
        SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j) :=
      { toFun := fun v => ⟨eRid v.1, by obtain ⟨z, hz⟩ := v.2; exact ⟨eRid z, (hact z).symm.trans (congrArg eRid hz)⟩⟩
        invFun := fun w => ⟨eRid.symm w.1, by
          obtain ⟨z, hz⟩ := w.2
          refine ⟨eRid.symm z, ?_⟩
          apply eRid.injective
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hz ⊢
          rw [hact, eRid.apply_symm_apply, eRid.apply_symm_apply]; exact hz⟩
        left_inv := fun v => Subtype.ext (eRid.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (eRid.apply_symm_apply w.1)
        map_add' := fun v₁ v₂ => Subtype.ext (eRid.map_add v₁.1 v₂.1)
        map_smul' := fun c v => Subtype.ext (eRid.map_smul c v.1) }
    rw [eP.finrank_eq, SplitSimpleRight.finrank_rightPeirce_simpleRight D i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | n + 1 => by
    rw [pow_succ, ← leftMatrix_bimodPow D n]
    exact D.leftMatrix_balancedTensor

/-- `D.rightMatrix (BimodPow k Γ B n) = (D.rightMatrix B) ^ n`. -/
theorem rightMatrix_bimodPow [Module.Finite k Γ] [Module.Finite k B] [Module.Projective Γᵐᵒᵖ B]
    (D : SplitData k Γ) (n : ℕ) :
    D.rightMatrix (BimodPow k Γ B n) = (D.rightMatrix B) ^ n := by
  unfold SplitData.rightMatrix
  rw [D.op.leftMatrix_of_bimodEquiv (opEquiv k Γ B n)]
  exact leftMatrix_bimodPow k Γᵐᵒᵖ (BimodOp B) D.op n

/-- If `εL : B ⊗_Γ B → B` is stably invertible, then for every `n ≥ 1`, `B^n` is stably
isomorphic to `B`. -/
theorem exists_isStablyIso_bimodPow [Module.Finite k Γ] [Module.Finite k B]
    [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (εL : BimodHom Γ (BalancedTensor k Γ B B) B) (hIsoL : IsStablyIso k Γ εL) :
    ∀ n : ℕ, ∃ f : BimodHom Γ (BimodPow k Γ B (n + 1)) B, IsStablyIso k Γ f
  | 0 =>
    let e := powOneEquiv k Γ B
    ⟨e.toBimodHom, e.symm.toBimodHom, by
      change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub (e.symm.toBimodHom.comp e.toBimodHom) (BimodHom.id _))
      have h0 : BimodHom.sub (e.symm.toBimodHom.comp e.toBimodHom) (BimodHom.id _) = BimodHom.zero := by
        ext z; exact sub_eq_zero.mpr (e.left_inv z)
      rw [h0]; exact factorsThroughProj_zero, by
      change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub (e.toBimodHom.comp e.symm.toBimodHom) (BimodHom.id _))
      have h0 : BimodHom.sub (e.toBimodHom.comp e.symm.toBimodHom) (BimodHom.id _) = BimodHom.zero := by
        ext z; exact sub_eq_zero.mpr (e.right_inv z)
      rw [h0]; exact factorsThroughProj_zero⟩
  | n + 1 => by
    obtain ⟨fn, gn, hgn_l, hgn_r⟩ := exists_isStablyIso_bimodPow εL hIsoL n
    obtain ⟨gL, hgL_l, hgL_r⟩ := hIsoL
    let f1 : BimodHom Γ (BalancedTensor k Γ (BimodPow k Γ B (n + 1)) B) (BalancedTensor k Γ B B) :=
      bimodTensorMap (k := k) fn (BimodHom.id B)
    let g1 : BimodHom Γ (BalancedTensor k Γ B B) (BalancedTensor k Γ (BimodPow k Γ B (n + 1)) B) :=
      bimodTensorMap (k := k) gn (BimodHom.id B)
    have hf1g1 : StablyEq k Γ (f1.comp g1) (BimodHom.id (BalancedTensor k Γ B B)) := by
      have hcomp : f1.comp g1 = bimodTensorMap (k := k) (fn.comp gn) (BimodHom.id B) := by
        ext z; induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ => rw [(f1.comp g1).map_add', (bimodTensorMap _ _).map_add', h₁, h₂]
      have hid : BimodHom.id (BalancedTensor k Γ B B) =
          bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id B) := by
        ext z; induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          change z₁ + z₂ = (bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id B)).toFun (z₁ + z₂)
          rw [(bimodTensorMap _ _).map_add', ← h₁, ← h₂]; rfl
      rw [hcomp, hid]
      exact stablyEq_tensor_right (k := k) hgn_r
    have hg1f1 : StablyEq k Γ (g1.comp f1) (BimodHom.id (BalancedTensor k Γ (BimodPow k Γ B (n + 1)) B)) := by
      have hcomp : g1.comp f1 = bimodTensorMap (k := k) (gn.comp fn) (BimodHom.id B) := by
        ext z; induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ => rw [(g1.comp f1).map_add', (bimodTensorMap _ _).map_add', h₁, h₂]
      have hid : BimodHom.id (BalancedTensor k Γ (BimodPow k Γ B (n + 1)) B) =
          bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (n + 1))) (BimodHom.id B) := by
        ext z; induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          change z₁ + z₂ = (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (n + 1))) (BimodHom.id B)).toFun (z₁ + z₂)
          rw [(bimodTensorMap _ _).map_add', ← h₁, ← h₂]; rfl
      rw [hcomp, hid]
      exact stablyEq_tensor_right (k := k) hgn_l
    refine ⟨εL.comp f1, g1.comp gL, ?_, ?_⟩
    · change StablyEq k Γ ((g1.comp gL).comp (εL.comp f1)) (BimodHom.id _)
      have ha : (g1.comp gL).comp (εL.comp f1) = g1.comp ((gL.comp εL).comp f1) := rfl
      rw [ha]
      exact stablyEq_trans
        (stablyEq_comp_left g1 (stablyEq_comp_right hgL_l f1))
        hg1f1
    · change StablyEq k Γ ((εL.comp f1).comp (g1.comp gL)) (BimodHom.id _)
      have ha : (εL.comp f1).comp (g1.comp gL) = εL.comp ((f1.comp g1).comp gL) := rfl
      rw [ha]
      exact stablyEq_trans
        (stablyEq_comp_left εL (stablyEq_comp_right hf1g1 gL))
        hgL_r

/-- For any `n ≥ 1`, `tr((D.leftMatrix B)^n) - tr((D.rightMatrix B)^n) = tr(D.leftMatrix B) - tr(D.rightMatrix B)`. -/
theorem trace_pow_sub_eq [Module.Finite k Γ] [Module.Finite k B]
    [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (D : SplitData k Γ)
    (εL : BimodHom Γ (BalancedTensor k Γ B B) B) (hIsoL : IsStablyIso k Γ εL)
    {n : ℕ} (hn : 1 ≤ n) :
    Matrix.trace ((D.leftMatrix B) ^ n) - Matrix.trace ((D.rightMatrix B) ^ n) =
      Matrix.trace (D.leftMatrix B) - Matrix.trace (D.rightMatrix B) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨f, hf⟩ := exists_isStablyIso_bimodPow k Γ B εL hIsoL m
  rw [← leftMatrix_bimodPow k Γ B D (m + 1), ← rightMatrix_bimodPow k Γ B D (m + 1)]
  exact D.trace_sub_eq_of_isStablyIso f hf

end BimodPow

end BimodPow

/-! ### 3. Powered rotation `rotPowOp`, pure cyclic rotation `cyclicRot`, and block composition -/

section RotPowOp

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- The step bimodule map `B^{m+1} ⊗ X → (B^m ⊗ Y) ⊗ B` applying `f : B ⊗ X → Y ⊗ B` to the
final `B ⊗ X`. -/
noncomputable def rotPowStep {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    BimodHom Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X)
      (BalancedTensor k Γ (BalancedTensor k Γ (BimodPow k Γ B m) Y) B) :=
  ((bimodAssoc (k := k) (Γ := Γ)).symm.toBimodHom.comp
    (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B m)) f)).comp
    (bimodAssoc (k := k) (Γ := Γ)).toBimodHom

theorem rotPowStep_tmul {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (w : BimodPow k Γ B m) (b : B) (x : X) :
    (rotPowStep m f).toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) x) =
      (bimodAssoc (k := k) (Γ := Γ)).symm.toFun
        (BalancedTensor.tmul w (f.toFun (BalancedTensor.tmul b x))) := rfl

/-- The repacking bimodule equivalence `B ⊗ (B^m ⊗ Y) ≃ B^{m+1} ⊗ Y`. -/
noncomputable def rotPowRepack {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) :
    BimodEquiv Γ (BalancedTensor k Γ B (BalancedTensor k Γ (BimodPow k Γ B m) Y))
      (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y) :=
  (bimodAssoc (k := k) (Γ := Γ)).symm.trans
    (bimodTensorEquiv (BimodPow.succLeftEquiv k Γ B m) (BimodEquiv.refl Y))

theorem rotPowRepack_tmul {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (b : B) (w : BimodPow k Γ B m) (y : Y) :
    (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y) m).toFun
        (BalancedTensor.tmul b (BalancedTensor.tmul w y)) =
      BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul b w)) y := rfl

/-- The `(m + 1)`-fold rotation operator
`rotPowOp m f : CyclicForms k Γ (B^{m+1} ⊗ Y) →ₗ[k] CyclicForms k Γ (B^{m+1} ⊗ X)`
for `f : B ⊗ X → Y ⊗ B` (parameterized by `m`, representing `n = m + 1 ≥ 1`). -/
noncomputable def rotPowOp {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y) →ₗ[k]
      CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) :=
  (CyclicForms.pullback (rotPowStep m f)).comp
    ((CyclicForms.rotate (k := k) (Γ := Γ)).toLinearMap.comp
      (CyclicForms.pullback (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y) m).toBimodHom))

theorem rotPowOp_add {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    rotPowOp m (f.add g) = rotPowOp m f + rotPowOp m g := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wb x
  induction wb using balancedTensor_inductionOn with
  | tmul w b =>
    change (CyclicForms.rotate _).1 ((rotPowStep m (f.add g)).toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) x)) =
      (CyclicForms.rotate _).1 ((rotPowStep m f).toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) x)) +
      (CyclicForms.rotate _).1 ((rotPowStep m g).toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) x))
    rw [rotPowStep_tmul, rotPowStep_tmul, rotPowStep_tmul]
    change (CyclicForms.rotate _).1 ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
        (BalancedTensor.tmul w (f.toFun (BalancedTensor.tmul b x) + g.toFun (BalancedTensor.tmul b x)))) = _
    rw [tmul_add_right, (bimodAssoc (k := k) (Γ := Γ)).symm.map_add', map_add]
  | add a₁ a₂ h₁ h₂ =>
    change (rotPowOp m (f.add g) φ).1 (BalancedTensor.tmul (a₁ + a₂) x) =
      (rotPowOp m f φ).1 (BalancedTensor.tmul (a₁ + a₂) x) + (rotPowOp m g φ).1 (BalancedTensor.tmul (a₁ + a₂) x)
    have h₁' : (rotPowOp m (f.add g) φ).1 (BalancedTensor.tmul a₁ x) =
        (rotPowOp m f φ).1 (BalancedTensor.tmul a₁ x) + (rotPowOp m g φ).1 (BalancedTensor.tmul a₁ x) := h₁
    have h₂' : (rotPowOp m (f.add g) φ).1 (BalancedTensor.tmul a₂ x) =
        (rotPowOp m f φ).1 (BalancedTensor.tmul a₂ x) + (rotPowOp m g φ).1 (BalancedTensor.tmul a₂ x) := h₂
    rw [tmul_add_left, map_add, map_add, map_add, h₁', h₂']; abel

theorem rotPowOp_mem_chSubCyclic [Module.Finite k Γ] {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    {φ : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y)}
    (hφ : φ ∈ chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y)) :
    rotPowOp m f φ ∈ chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) :=
  pullback_mem_chSubCyclic _ (rotate_mem_chSubCyclic (pullback_mem_chSubCyclic _ hφ))

/-- If `f : B ⊗ X → Y ⊗ B` factors through a projective bimodule, then `rotPowOp m f` maps ALL
of `CyclicForms` into `chSubCyclic`. -/
theorem rotPowOp_factorsThroughProj_mem_chSubCyclic [Module.Finite k Γ] {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (m : ℕ) {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f)
    (φ : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y)) :
    rotPowOp m f φ ∈ chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) := by
  have hstep : FactorsThroughProjectiveBimodule k Γ (rotPowStep m f) :=
    factorsThroughProj_comp_right _
      (factorsThroughProj_comp_left
        (factorsThroughProj_tensor_left (B := BimodPow k Γ B m) hf) _)
  obtain ⟨n, α, β, hαβ⟩ := hstep
  have hfree : ∀ ψ : CyclicForms k Γ (FreeBimod k Γ), ψ ∈ chSubCyclic k Γ (FreeBimod k Γ) := by
    intro ψ
    let eLid := bimodLid (k := k) (Γ := Γ) (X := FreeBimod k Γ)
    have h1 : CyclicForms.pullback eLid.toBimodHom ψ ∈
        chSubCyclic k Γ (BalancedTensor k Γ Γ (FreeBimod k Γ)) := by
      rw [chSubCyclic_free_eq_top]; trivial
    have h2 := pullback_mem_chSubCyclic eLid.symm.toBimodHom h1
    have heq : CyclicForms.pullback eLid.symm.toBimodHom (CyclicForms.pullback eLid.toBimodHom ψ) = ψ := by
      ext u; exact congrArg ψ.1 (eLid.right_inv u)
    rwa [heq] at h2
  let ψ0 := CyclicForms.rotate (CyclicForms.pullback (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y) m).toBimodHom φ)
  let αj (j : Fin n) : BimodHom Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) (FreeBimod k Γ) :=
    { toFun := fun z => α.toFun z j
      map_add' := fun z₁ z₂ => congrFun (α.map_add' z₁ z₂) j
      map_smul_left' := fun r z => congrFun (α.map_smul_left' r z) j
      map_smul_right' := fun r z => congrFun (α.map_smul_right' r z) j }
  let βj (j : Fin n) : BimodHom Γ (FreeBimod k Γ)
      (BalancedTensor k Γ (BalancedTensor k Γ (BimodPow k Γ B m) Y) B) :=
    { toFun := fun v => β.toFun (Pi.single j v)
      map_add' := fun v₁ v₂ => by
        rw [← β.map_add']; congr 1
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
      map_smul_left' := fun r v => by
        rw [← β.map_smul_left']; congr 1
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
      map_smul_right' := fun r v => by
        rw [← β.map_smul_right']; congr 1
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj] }
  have heq : rotPowOp m f φ =
      ∑ j : Fin n, CyclicForms.pullback (αj j) (CyclicForms.pullback (βj j) ψ0) := by
    apply Subtype.ext; apply LinearMap.ext; intro z
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    change ψ0.1 ((rotPowStep m f).toFun z) =
      ∑ j : Fin n, ψ0.1 ((βj j).toFun ((αj j).toFun z))
    rw [← map_sum, hαβ]
    congr 1
    have hvec : α.toFun z = ∑ j : Fin n, Pi.single j (α.toFun z j) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · exact (Pi.single_eq_same (M := fun _ : Fin n => FreeBimod k Γ) j _).symm
      · intro j' _ hj'; exact Pi.single_eq_of_ne (M := fun _ : Fin n => FreeBimod k Γ) (Ne.symm hj') _
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hvec]
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := β.map_add' 0 0; rw [add_zero] at h0
      exact add_left_cancel (h0.symm.trans (add_zero _).symm)
    | insert j₀ S hj₀ ih =>
      rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, β.map_add', ih]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ => pullback_mem_chSubCyclic (αj j) (hfree _)

/-- Naturality of `rotPowOp m`:
`rotPowOp m ((a ⊗ 1_B) ∘ f ∘ (1_B ⊗ g)) = (1_{B^{m+1}} ⊗ g)^* ∘ rotPowOp m f ∘ (1_{B^{m+1}} ⊗ a)^*`. -/
theorem rotPowOp_natural {B X X' Y Y' : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup X'] [Module k X'] [Module Γ X'] [Module Γᵐᵒᵖ X']
    [SMulCommClass Γ Γᵐᵒᵖ X'] [IsScalarTower k Γ X'] [IsScalarTower k Γᵐᵒᵖ X']
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [AddCommGroup Y'] [Module k Y'] [Module Γ Y'] [Module Γᵐᵒᵖ Y']
    [SMulCommClass Γ Γᵐᵒᵖ Y'] [IsScalarTower k Γ Y'] [IsScalarTower k Γᵐᵒᵖ Y']
    (m : ℕ) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (g : BimodHom Γ X' X) (a : BimodHom Γ Y Y') :
    rotPowOp m ((bimodTensorMap (k := k) a (BimodHom.id B)).comp
        (f.comp (bimodTensorMap (k := k) (BimodHom.id B) g))) =
      (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) g)).comp
        ((rotPowOp m f).comp
          (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) a))) := by
  let F := (bimodTensorMap (k := k) a (BimodHom.id B)).comp
    (f.comp (bimodTensorMap (k := k) (BimodHom.id B) g))
  change rotPowOp m F = _
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wb x'
  induction wb using balancedTensor_inductionOn with
  | tmul w b =>
    let rY := rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y) m
    let rY' := rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y') m
    change (CyclicForms.rotate (CyclicForms.pullback rY'.toBimodHom φ)).1
        ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
          (BalancedTensor.tmul w ((bimodTensorMap (k := k) a (BimodHom.id B)).toFun
            (f.toFun (BalancedTensor.tmul b (g.toFun x')))))) =
      (CyclicForms.rotate (CyclicForms.pullback rY.toBimodHom
        (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) a) φ))).1
        ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
          (BalancedTensor.tmul w (f.toFun (BalancedTensor.tmul b (g.toFun x')))))
    have hstep : ∀ z : BalancedTensor k Γ Y B,
        (CyclicForms.rotate (CyclicForms.pullback rY'.toBimodHom φ)).1
            ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
              (BalancedTensor.tmul w ((bimodTensorMap (k := k) a (BimodHom.id B)).toFun z))) =
          (CyclicForms.rotate (CyclicForms.pullback rY.toBimodHom
            (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) a) φ))).1
            ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w z)) := fun z => by
      induction z using balancedTensor_inductionOn with
      | tmul y b' => rfl
      | add z₁ z₂ h₁ h₂ =>
        rw [(bimodTensorMap (k := k) a (BimodHom.id B)).map_add', tmul_add_right, tmul_add_right,
          (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := Y') (Z := B)).symm.map_add',
          (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := Y) (Z := B)).symm.map_add',
          map_add, map_add, h₁, h₂]
    exact hstep _
  | add a₁ a₂ h₁ h₂ =>
    let G := (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) g)).comp
      ((rotPowOp m f).comp
        (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) a)))
    change (rotPowOp m F φ).1 (BalancedTensor.tmul (a₁ + a₂) x') =
      (G φ).1 (BalancedTensor.tmul (a₁ + a₂) x')
    rw [tmul_add_left, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

/-- At `m = 0` (`n = 1`), `rotPowOp 0 f` is conjugate via `bimodPowOne ⊗ 1` to `rotOp f`. -/
theorem rotPowOp_zero_conj_rotOp {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    let eX : BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ B 1) X) (BalancedTensor k Γ B X) :=
      bimodTensorEquiv (BimodPow.powOneEquiv k Γ B) (BimodEquiv.refl X)
    let eY : BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ B 1) Y) (BalancedTensor k Γ B Y) :=
      bimodTensorEquiv (BimodPow.powOneEquiv k Γ B) (BimodEquiv.refl Y)
    (rotPowOp 0 f).comp (CyclicForms.pullback eY.toBimodHom) =
      (CyclicForms.pullback eX.toBimodHom).comp (rotOp f) := by
  intro eX eY
  let rY := rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := Y) 0
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro gb x
  induction gb using balancedTensor_inductionOn with
  | tmul r b =>
    change (CyclicForms.rotate (CyclicForms.pullback rY.toBimodHom
        (CyclicForms.pullback eY.toBimodHom φ))).1
        ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul r (f.toFun (BalancedTensor.tmul b x)))) =
      (CyclicForms.rotate φ).1 (f.toFun (BalancedTensor.tmul (r • b) x))
    have hleft : f.toFun (BalancedTensor.tmul (r • b) x) = r • f.toFun (BalancedTensor.tmul b x) :=
      f.map_smul_left' r (BalancedTensor.tmul b x)
    rw [hleft]
    have hstep : ∀ z : BalancedTensor k Γ Y B,
        (CyclicForms.rotate (CyclicForms.pullback rY.toBimodHom
            (CyclicForms.pullback eY.toBimodHom φ))).1
            ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul r z)) =
          (CyclicForms.rotate φ).1 (r • z) := fun z => by
      induction z using balancedTensor_inductionOn with
      | tmul y b' =>
        change φ.1 (BalancedTensor.tmul ((1 : Γ) • (MulOpposite.op r • b')) y) =
          φ.1 (BalancedTensor.tmul b' (r • y))
        rw [one_smul, tmul_balanced]
      | add z₁ z₂ h₁ h₂ =>
        rw [tmul_add_right, (bimodAssoc (k := k) (Γ := Γ)).symm.map_add', smul_add, map_add, map_add, h₁, h₂]
    exact hstep _
  | add a₁ a₂ h₁ h₂ =>
    have h₁' : (rotPowOp 0 f (CyclicForms.pullback eY.toBimodHom φ)).1 (BalancedTensor.tmul a₁ x) =
      (CyclicForms.pullback eX.toBimodHom (rotOp f φ)).1 (BalancedTensor.tmul a₁ x) := h₁
    have h₂' : (rotPowOp 0 f (CyclicForms.pullback eY.toBimodHom φ)).1 (BalancedTensor.tmul a₂ x) =
      (CyclicForms.pullback eX.toBimodHom (rotOp f φ)).1 (BalancedTensor.tmul a₂ x) := h₂
    change (rotPowOp 0 f (CyclicForms.pullback eY.toBimodHom φ)).1 (BalancedTensor.tmul (a₁ + a₂) x) =
      (CyclicForms.pullback eX.toBimodHom (rotOp f φ)).1 (BalancedTensor.tmul (a₁ + a₂) x)
    rw [tmul_add_left, map_add, map_add, h₁', h₂']

/-- Pure cyclic rotation `ρ_{m+1}` on `CyclicForms k Γ (BimodPow k Γ B (m + 1))`, moving the
rightmost factor `B` to the front via `succLeftEquiv m` and `CyclicForms.rotate`. -/
noncomputable def cyclicRot {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) :
    CyclicForms k Γ (BimodPow k Γ B (m + 1)) ≃ₗ[k]
      CyclicForms k Γ (BimodPow k Γ B (m + 1)) :=
  let ePull : CyclicForms k Γ (BimodPow k Γ B (m + 1)) ≃ₗ[k]
      CyclicForms k Γ (BalancedTensor k Γ B (BimodPow k Γ B m)) :=
    LinearEquiv.ofLinearMap
      (CyclicForms.pullback (BimodPow.succLeftEquiv k Γ B m).toBimodHom)
      (CyclicForms.pullback (BimodPow.succLeftEquiv k Γ B m).symm.toBimodHom)
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun z =>
        congrArg φ.1 ((BimodPow.succLeftEquiv k Γ B m).left_inv z)))
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w =>
        congrArg φ.1 ((BimodPow.succLeftEquiv k Γ B m).right_inv w)))
  ePull.trans (CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := BimodPow k Γ B m))

theorem cyclicRot_tmul {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) (φ : CyclicForms k Γ (BimodPow k Γ B (m + 1)))
    (w : BimodPow k Γ B m) (b : B) :
    (cyclicRot m φ).1 (BalancedTensor.tmul w b) =
      φ.1 ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul b w)) := rfl

theorem cyclicRot_mem_chSubCyclic [Module.Finite k Γ] {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] (m : ℕ)
    {φ : CyclicForms k Γ (BimodPow k Γ B (m + 1))}
    (hφ : φ ∈ chSubCyclic k Γ (BimodPow k Γ B (m + 1))) :
    cyclicRot m φ ∈ chSubCyclic k Γ (BimodPow k Γ B (m + 1)) :=
  rotate_mem_chSubCyclic (pullback_mem_chSubCyclic _ hφ)

theorem cyclicRot_symm_mem_chSubCyclic [Module.Finite k Γ] {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] (m : ℕ)
    {φ : CyclicForms k Γ (BimodPow k Γ B (m + 1))}
    (hφ : φ ∈ chSubCyclic k Γ (BimodPow k Γ B (m + 1))) :
    (cyclicRot m).symm φ ∈ chSubCyclic k Γ (BimodPow k Γ B (m + 1)) := by
  have hrot : (CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := BimodPow k Γ B m)).symm φ =
      CyclicForms.rotate (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := B) φ := rfl
  change CyclicForms.pullback (BimodPow.succLeftEquiv k Γ B m).symm.toBimodHom
    ((CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := BimodPow k Γ B m)).symm φ) ∈ _
  rw [hrot]
  exact pullback_mem_chSubCyclic _ (rotate_mem_chSubCyclic hφ)

/-- Helper: `r`-fold pure tensor constructor `Fin n → B → BimodPow k Γ B n`. -/
noncomputable def bimodPowPure {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ∀ n : ℕ, (Fin n → B) → BimodPow k Γ B n
  | 0, _ => (1 : Γ)
  | n + 1, v => BalancedTensor.tmul (bimodPowPure n (fun i => v i.castSucc)) (v (Fin.last n))

/-- `succLeftEquiv` shifts a pure tensor `(b, v)` to `Fin.cons b v`. -/
theorem succLeftEquiv_bimodPowPure {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ∀ (n : ℕ) (b : B) (v : Fin n → B),
      (BimodPow.succLeftEquiv k Γ B n).toFun (BalancedTensor.tmul b (bimodPowPure n v)) =
        bimodPowPure (n + 1) (Fin.cons b v)
  | 0, b, v => by
    rw [bimodPowPure, BimodPow.succLeftEquiv_zero_tmul, MulOpposite.op_one, one_smul]
    rfl
  | n + 1, b, v => by
    let v' : Fin (n + 2) → B := Fin.cons b v
    change (BimodPow.succLeftEquiv k Γ B (n + 1)).toFun
        (BalancedTensor.tmul b (BalancedTensor.tmul (bimodPowPure n (fun i => v i.castSucc)) (v (Fin.last n)))) =
      BalancedTensor.tmul (k := k) (Γ := Γ) (bimodPowPure (k := k) (Γ := Γ) (B := B) (n + 1) (fun i => v' i.castSucc))
        (v' (Fin.last (n + 1)))
    rw [BimodPow.succLeftEquiv_succ_tmul, succLeftEquiv_bimodPowPure n b (fun i => v i.castSucc)]
    congr 1
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [v']
    · intro j; simp [v']

/-- `BimodPow k Γ B n` is spanned as a `k`-vector space by pure tensors `r • bimodPowPure n v`. -/
theorem bimodPow_linearMap_ext {B W : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup W] [Module k W] :
    ∀ (n : ℕ) (f g : BimodPow k Γ B n →ₗ[k] W),
      (∀ (r : Γ) (v : Fin n → B), f (r • bimodPowPure n v) = g (r • bimodPowPure n v)) → f = g
  | 0, f, g, h => LinearMap.ext fun r => by
    have := h r Fin.elim0
    simpa [bimodPowPure] using this
  | n + 1, f, g, h => balancedTensor_linearMap_ext fun w b => by
    let f' : BimodPow k Γ B n →ₗ[k] W :=
      { toFun := fun x => f (BalancedTensor.tmul x b)
        map_add' := fun x₁ x₂ => by rw [tmul_add_left, map_add]
        map_smul' := fun c x => by rw [tmul_smul_left, map_smul]; rfl }
    let g' : BimodPow k Γ B n →ₗ[k] W :=
      { toFun := fun x => g (BalancedTensor.tmul x b)
        map_add' := fun x₁ x₂ => by rw [tmul_add_left, map_add]
        map_smul' := fun c x => by rw [tmul_smul_left, map_smul]; rfl }
    have hfg : f' = g' := bimodPow_linearMap_ext n f' g' fun r v => by
      let v' : Fin (n + 1) → B := Fin.snoc v b
      have hv1 : (fun i : Fin n => v' i.castSucc) = v := by funext i; simp [v']
      have hv2 : v' (Fin.last n) = b := by simp [v']
      have h' := h r v'
      have hsmul : r • BalancedTensor.tmul (k := k) (Γ := Γ) (bimodPowPure (k := k) (Γ := Γ) (B := B) n v) b =
          BalancedTensor.tmul (k := k) (Γ := Γ) (r • bimodPowPure (k := k) (Γ := Γ) (B := B) n v) b :=
        balancedTensor_left_smul_tmul (k := k) (Γ := Γ) r (bimodPowPure (k := k) (Γ := Γ) (B := B) n v) b
      rw [bimodPowPure, hv1, hv2, hsmul] at h'
      exact h'
    exact LinearMap.congr_fun hfg w

/-- Left scalar multiplication on `bimodPowPure (m + 1) v` is absorbed into entry `0`. -/
theorem smul_bimodPowPure_succ {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ∀ (m : ℕ) (r : Γ) (v : Fin (m + 1) → B),
      r • bimodPowPure (k := k) (Γ := Γ) (m + 1) v =
        bimodPowPure (k := k) (Γ := Γ) (m + 1) (Function.update v 0 (r • v 0))
  | 0, r, v => by
    change BalancedTensor.tmul (r * (1 : Γ)) (v 0) =
      BalancedTensor.tmul (1 : Γ) (Function.update v 0 (r • v 0) 0)
    rw [Function.update_self, mul_one]
    have hbal := tmul_balanced (k := k) (Γ := Γ) (1 : Γ) r (v 0)
    simpa using hbal
  | m + 1, r, v => by
    change BalancedTensor.tmul (r • bimodPowPure (m + 1) (fun i => v i.castSucc)) (v (Fin.last (m + 1))) =
      BalancedTensor.tmul (bimodPowPure (m + 1) (fun i => Function.update v 0 (r • v 0) i.castSucc))
        (Function.update v 0 (r • v 0) (Fin.last (m + 1)))
    rw [smul_bimodPowPure_succ m r (fun i => v i.castSucc)]
    have hlast : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
    rw [Function.update_of_ne hlast]
    congr 1; congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp
    · have hi' : i.castSucc ≠ (0 : Fin (m + 2)) := fun h =>
        hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [Function.update_of_ne hi, Function.update_of_ne hi']

/-- For `m + 1 ≥ 1`, `BimodPow k Γ B (m + 1)` is spanned by pure tensors `bimodPowPure (m + 1) v`. -/
theorem bimodPow_succ_linearMap_ext {B W : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup W] [Module k W]
    (m : ℕ) (f g : BimodPow k Γ B (m + 1) →ₗ[k] W)
    (h : ∀ v : Fin (m + 1) → B, f (bimodPowPure (m + 1) v) = g (bimodPowPure (m + 1) v)) :
    f = g :=
  bimodPow_linearMap_ext (m + 1) f g fun r v => by
    rw [smul_bimodPowPure_succ]
    exact h _

/-- The cyclic shift permutation `σ : Fin (m + 1) ≃ Fin (m + 1)` sending `0 ↦ last m` and
`i + 1 ↦ i`. -/
def cyclicShift (m : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := fun i => Fin.cases (Fin.last m) Fin.castSucc i
  invFun := fun i => Fin.lastCases 0 Fin.succ i
  left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
  right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp

theorem cyclicShift_val (m : ℕ) (i : Fin (m + 1)) :
    (cyclicShift m i).val = (i.val + m) % (m + 1) := by
  refine Fin.cases ?_ ?_ i
  · simp [cyclicShift, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  · intro j
    simp only [cyclicShift, Equiv.coe_fn_mk, Fin.cases_succ, Fin.val_castSucc, Fin.val_succ]
    have h1 : j.val + 1 + m = j.val + (m + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.isLt)]

theorem cyclicShift_iterate_val (m : ℕ) :
    ∀ (t : ℕ) (i : Fin (m + 1)), ((cyclicShift m)^[t] i).val = (i.val + t * m) % (m + 1)
  | 0, i => by simp [Nat.mod_eq_of_lt i.isLt]
  | t + 1, i => by
    rw [Function.iterate_succ_apply', cyclicShift_val, cyclicShift_iterate_val m t i, Nat.mod_add_mod]
    congr 1; ring

theorem cyclicShift_pow_self (m : ℕ) (i : Fin (m + 1)) :
    (cyclicShift m)^[m + 1] i = i := by
  apply Fin.ext
  rw [cyclicShift_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem cyclicRot_pure {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) (φ : CyclicForms k Γ (BimodPow k Γ B (m + 1))) (v : Fin (m + 1) → B) :
    (cyclicRot m φ).1 (bimodPowPure (m + 1) v) =
      φ.1 (bimodPowPure (m + 1) (v ∘ cyclicShift m)) := by
  change (cyclicRot m φ).1 (BalancedTensor.tmul (bimodPowPure m (fun i => v i.castSucc)) (v (Fin.last m))) = _
  rw [cyclicRot_tmul, succLeftEquiv_bimodPowPure]
  congr 2
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [cyclicShift]

/-- `(cyclicRot m) ^ (m + 1) = 1` on `CyclicForms k Γ (BimodPow k Γ B (m + 1))`. -/
theorem cyclicRot_pow_eq_one {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) :
    ((cyclicRot (k := k) (Γ := Γ) (B := B) m).toLinearMap) ^ (m + 1) = 1 := by
  let rot := (cyclicRot (k := k) (Γ := Γ) (B := B) m).toLinearMap
  have hpow : ∀ (t : ℕ) (φ : CyclicForms k Γ (BimodPow k Γ B (m + 1))) (v : Fin (m + 1) → B),
      ((rot ^ t) φ).1 (bimodPowPure (m + 1) v) =
        φ.1 (bimodPowPure (m + 1) (v ∘ (cyclicShift m)^[t])) := by
    intro t
    induction t with
    | zero => intro φ v; rfl
    | succ t ih =>
      intro φ v
      rw [pow_succ', mul_apply_eq_comp]
      change (cyclicRot m ((rot ^ t) φ)).1 (bimodPowPure (m + 1) v) = _
      rw [cyclicRot_pure, ih]
      congr 2
      funext i
      exact congrArg v (Function.iterate_succ_apply' (cyclicShift m) t i).symm
  apply LinearMap.ext; intro φ; apply Subtype.ext
  apply bimodPow_succ_linearMap_ext m
  intro v
  rw [hpow (m + 1) φ v]
  congr 2
  funext i
  exact congrArg v (cyclicShift_pow_self m i)

/-- Reversing pure tensors under `BimodPow.opEquiv`:
`opEquiv n (BimodOp.mk (bimodPowPure n v)) = bimodPowPure n (fun i => BimodOp.mk (v i.rev))`. -/
theorem opEquiv_bimodPowPure {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ∀ (n : ℕ) (v : Fin n → B),
      (BimodPow.opEquiv k Γ B n).toFun (BimodOp.mk (bimodPowPure n v)) =
        bimodPowPure (k := k) (Γ := Γᵐᵒᵖ) (B := BimodOp B) n (fun i => BimodOp.mk (v i.rev))
  | 0, _ => rfl
  | n + 1, v => by
    change (BimodPow.succLeftEquiv k Γᵐᵒᵖ (BimodOp B) n).toFun
        (BalancedTensor.tmul (BimodOp.mk (v (Fin.last n)))
          ((BimodPow.opEquiv k Γ B n).toFun (BimodOp.mk (bimodPowPure n (fun i => v i.castSucc))))) = _
    rw [opEquiv_bimodPowPure n, succLeftEquiv_bimodPowPure]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp only [Fin.cons_succ]
      congr 1; congr 1
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
      omega

/-- Generic helper lifting a `LinearEquiv` on `CyclicForms` that preserves `chSubCyclic` to a
`LinearEquiv` on `chSubCyclic`, keeping elaboration free of `BimodPow` unfolding. -/
private noncomputable def chSubCyclicEquivOf [Module.Finite k Γ] {Γ' X Y : Type u}
    [Ring Γ'] [Algebra k Γ'] [Module.Finite k Γ']
    [AddCommGroup X] [Module k X] [Module Γ' X] [Module Γ'ᵐᵒᵖ X]
    [SMulCommClass Γ' Γ'ᵐᵒᵖ X] [IsScalarTower k Γ' X] [IsScalarTower k Γ'ᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (eH : CyclicForms k Γ' X ≃ₗ[k] CyclicForms k Γ Y)
    (h1 : ∀ φ, φ ∈ chSubCyclic k Γ' X → eH φ ∈ chSubCyclic k Γ Y)
    (h2 : ∀ φ, φ ∈ chSubCyclic k Γ Y → eH.symm φ ∈ chSubCyclic k Γ' X) :
    chSubCyclic k Γ' X ≃ₗ[k] chSubCyclic k Γ Y where
  toFun φ := ⟨eH φ.1, h1 φ.1 φ.2⟩
  invFun φ := ⟨eH.symm φ.1, h2 φ.1 φ.2⟩
  left_inv φ := Subtype.ext (eH.symm_apply_apply φ.1)
  right_inv φ := Subtype.ext (eH.apply_symm_apply φ.1)
  map_add' φ₁ φ₂ := Subtype.ext (eH.map_add φ₁.1 φ₂.1)
  map_smul' c φ := Subtype.ext (eH.map_smul c φ.1)

private noncomputable def opCyclicFormsEquiv {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) :
    CyclicForms k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1)) ≃ₗ[k]
      CyclicForms k Γ (BimodPow k Γ B (m + 1)) :=
  let eOp := BimodPow.opEquiv k Γ B (m + 1)
  let ePull : CyclicForms k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1)) ≃ₗ[k]
      CyclicForms k Γᵐᵒᵖ (BimodOp (BimodPow k Γ B (m + 1))) :=
    LinearEquiv.ofLinearMap
      (CyclicForms.pullback eOp.toBimodHom)
      (CyclicForms.pullback eOp.symm.toBimodHom)
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun z => congrArg φ.1 (eOp.left_inv z)))
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => congrArg φ.1 (eOp.right_inv w)))
  ePull.trans CyclicForms.opEquiv

private theorem opCyclicFormsEquiv_mem_chSubCyclic [Module.Finite k Γ] {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] (m : ℕ)
    {φ : CyclicForms k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1))}
    (hφ : φ ∈ chSubCyclic k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1))) :
    opCyclicFormsEquiv (k := k) (Γ := Γ) (B := B) m φ ∈
      chSubCyclic k Γ (BimodPow k Γ B (m + 1)) :=
  opEquiv_mem_chSubCyclic (pullback_mem_chSubCyclic _ hφ)

private theorem opCyclicFormsEquiv_symm_mem_chSubCyclic [Module.Finite k Γ] {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] (m : ℕ)
    {φ : CyclicForms k Γ (BimodPow k Γ B (m + 1))}
    (hφ : φ ∈ chSubCyclic k Γ (BimodPow k Γ B (m + 1))) :
    (opCyclicFormsEquiv (k := k) (Γ := Γ) (B := B) m).symm φ ∈
      chSubCyclic k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1)) :=
  pullback_mem_chSubCyclic _ (opEquiv_symm_mem_chSubCyclic hφ)

set_option maxHeartbeats 800000 in
/-- Passage to the opposite algebra conjugates `cyclicRot m` on `(Bᵒᵖ)^{m+1}` to
`(cyclicRot m).symm` on `B^{m+1}`, and preserves `chSubCyclic`. -/
theorem op_cyclicRot_equiv [Module.Finite k Γ] {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] (m : ℕ) :
    ∃ e : chSubCyclic k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1)) ≃ₗ[k]
        chSubCyclic k Γ (BimodPow k Γ B (m + 1)),
      ∀ φ : chSubCyclic k Γᵐᵒᵖ (BimodPow k Γᵐᵒᵖ (BimodOp B) (m + 1)),
        e (((cyclicRot m).toLinearMap.restrict (fun _ h => cyclicRot_mem_chSubCyclic m h)) φ) =
          (((cyclicRot m).symm.toLinearMap.restrict (fun _ h => cyclicRot_symm_mem_chSubCyclic m h)) (e φ)) := by
  let eH := opCyclicFormsEquiv (k := k) (Γ := Γ) (B := B) m
  let eCh := chSubCyclicEquivOf eH
    (fun _ hφ => opCyclicFormsEquiv_mem_chSubCyclic m hφ)
    (fun _ hφ => opCyclicFormsEquiv_symm_mem_chSubCyclic m hφ)
  refine ⟨eCh, fun ⟨φ, hφ⟩ => Subtype.ext ?_⟩
  change eH (cyclicRot m φ) = (cyclicRot m).symm (eH φ)
  have hrel : cyclicRot m (eH (cyclicRot m φ)) = eH φ := by
    apply Subtype.ext; apply bimodPow_succ_linearMap_ext m; intro v
    rw [cyclicRot_pure]
    change (cyclicRot m φ).1 ((BimodPow.opEquiv k Γ B (m + 1)).toFun (BimodOp.mk (bimodPowPure (m + 1) (v ∘ cyclicShift m)))) =
      φ.1 ((BimodPow.opEquiv k Γ B (m + 1)).toFun (BimodOp.mk (bimodPowPure (m + 1) v)))
    rw [opEquiv_bimodPowPure, opEquiv_bimodPowPure, cyclicRot_pure]
    congr 2
    funext i
    simp only [Function.comp_apply]
    congr 1; congr 1
    refine Fin.cases ?_ ?_ i
    · apply Fin.ext; simp [cyclicShift]
    · intro j
      apply Fin.ext
      simp only [cyclicShift, Equiv.coe_fn_mk, Fin.cases_succ, Fin.val_rev, Fin.val_succ]
      have hpos : (Fin.rev j.castSucc : Fin (m + 1)) = (Fin.rev j).succ := by
        apply Fin.ext; simp [Fin.val_rev]; omega
      rw [hpos]
      simp [Fin.val_rev]
  exact ((cyclicRot m).symm_apply_apply (eH (cyclicRot m φ))).symm.trans
    (congrArg (cyclicRot m).symm hrel)

/-- `rotPowOp m (bimodUnitSwap B)` on `CyclicForms (B^{m+1} ⊗ Γ)` is conjugated via `bimodRid`
to `cyclicRot m` on `CyclicForms (B^{m+1})`. -/
theorem rotPowOp_unitSwap_conj {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) :
    let eRid := bimodRid (k := k) (Γ := Γ) (X := BimodPow k Γ B (m + 1))
    (rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B)).comp (CyclicForms.pullback eRid.toBimodHom) =
      (CyclicForms.pullback eRid.toBimodHom).comp (cyclicRot m).toLinearMap := by
  intro eRid
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wb r
  induction wb using balancedTensor_inductionOn with
  | tmul w b =>
    change φ.1 (eRid.toFun (BalancedTensor.tmul
        ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r • b) w)) (1 : Γ))) =
      (cyclicRot m φ).1 (eRid.toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) r))
    have h1 : eRid.toFun (BalancedTensor.tmul
          ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r • b) w)) (1 : Γ)) =
        (BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r • b) w) := by
      change MulOpposite.op (1 : Γ) •
          ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r • b) w)) = _
      simp
    have h2 : eRid.toFun (BalancedTensor.tmul (BalancedTensor.tmul w b) r) =
        BalancedTensor.tmul w (MulOpposite.op r • b) := rfl
    rw [h1, h2, cyclicRot_tmul]
  | add a₁ a₂ h₁ h₂ =>
    have h₁' : (rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B) (CyclicForms.pullback eRid.toBimodHom φ)).1
        (BalancedTensor.tmul a₁ r) =
      (CyclicForms.pullback eRid.toBimodHom (cyclicRot m φ)).1 (BalancedTensor.tmul a₁ r) := h₁
    have h₂' : (rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B) (CyclicForms.pullback eRid.toBimodHom φ)).1
        (BalancedTensor.tmul a₂ r) =
      (CyclicForms.pullback eRid.toBimodHom (cyclicRot m φ)).1 (BalancedTensor.tmul a₂ r) := h₂
    change (rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B) (CyclicForms.pullback eRid.toBimodHom φ)).1
        (BalancedTensor.tmul (a₁ + a₂) r) =
      (CyclicForms.pullback eRid.toBimodHom (cyclicRot m φ)).1 (BalancedTensor.tmul (a₁ + a₂) r)
    rw [tmul_add_left, map_add, map_add, h₁', h₂']

/-- `rotPowOp m (BimodHom.id (B ⊗ B))` on `CyclicForms (B^{m+1} ⊗ B)` IS `cyclicRot (m + 1)`. -/
theorem rotPowOp_id_BB {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (m : ℕ) :
    rotPowOp m (BimodHom.id (BalancedTensor k Γ B B)) =
      (cyclicRot (k := k) (Γ := Γ) (B := B) (m + 1)).toLinearMap := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wb b'
  induction wb using balancedTensor_inductionOn with
  | tmul w b => rfl
  | add a₁ a₂ h₁ h₂ =>
    have h₁' : (rotPowOp m (BimodHom.id (BalancedTensor k Γ B B)) φ).1 (BalancedTensor.tmul a₁ b') =
      (cyclicRot (m + 1) φ).1 (BalancedTensor.tmul a₁ b') := h₁
    have h₂' : (rotPowOp m (BimodHom.id (BalancedTensor k Γ B B)) φ).1 (BalancedTensor.tmul a₂ b') =
      (cyclicRot (m + 1) φ).1 (BalancedTensor.tmul a₂ b') := h₂
    change (rotPowOp m (BimodHom.id (BalancedTensor k Γ B B)) φ).1 (BalancedTensor.tmul (a₁ + a₂) b') =
      (cyclicRot (m + 1) φ).1 (BalancedTensor.tmul (a₁ + a₂) b')
    rw [tmul_add_left, map_add, map_add, h₁', h₂']

/-! ### 4. Block composition for `d`-letter words in `End(B ⊗ X → X ⊗ B)` -/

/-- Block composition `blockComp d g : BimodHom Γ (B^d ⊗ X) (X ⊗ B^d)` for a word
`g : Fin d → BimodHom Γ (B ⊗ X) (X ⊗ B)`, passing the `d` factors of `B` across `X` from right
to left: `g (Fin.last _)` acts on the rightmost `B` first, and `g 0` acts on the leftmost `B` last.
(So `transferOp (blockComp d g) = transferOp (g (Fin.last _)) ∘ ⋯ ∘ transferOp (g 0)`.) -/
noncomputable def blockComp {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    ∀ (d : ℕ), (Fin d → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) →
      BimodHom Γ (BalancedTensor k Γ (BimodPow k Γ B d) X)
        (BalancedTensor k Γ X (BimodPow k Γ B d))
  | 0, _ =>
    (bimodRid (k := k) (Γ := Γ) (X := X)).symm.toBimodHom.comp
      (bimodLid (k := k) (Γ := Γ) (X := X)).toBimodHom
  | d + 1, g =>
    let rest := blockComp d (fun i => g i.castSucc)
    let last := g (Fin.last d)
    -- `(B^d ⊗ B) ⊗ X ≃ B^d ⊗ (B ⊗ X) —(1 ⊗ last)→ B^d ⊗ (X ⊗ B) ≃ (B^d ⊗ X) ⊗ B —(rest ⊗ 1)→ (X ⊗ B^d) ⊗ B ≃ X ⊗ (B^d ⊗ B)`
    ((bimodAssoc (k := k) (Γ := Γ)).toBimodHom.comp
      (bimodTensorMap (k := k) rest (BimodHom.id B))).comp
      (((bimodAssoc (k := k) (Γ := Γ)).symm.toBimodHom.comp
        (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B d)) last)).comp
        (bimodAssoc (k := k) (Γ := Γ)).toBimodHom)

theorem blockComp_factorsThroughProj [Module.Finite k Γ] {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    ∀ (d : ℕ) (g : Fin d → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)),
      (∃ i : Fin d, FactorsThroughProjectiveBimodule k Γ (g i)) →
      FactorsThroughProjectiveBimodule k Γ (blockComp d g)
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | d + 1, g, ⟨i, hi⟩ => by
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      exact factorsThroughProj_comp_left
        (factorsThroughProj_comp_right _
          (factorsThroughProj_comp_left
            (factorsThroughProj_tensor_left (B := BimodPow k Γ B d) hlast) _)) _
    · intro j hj
      have hrest : FactorsThroughProjectiveBimodule k Γ (blockComp d (fun l => g l.castSucc)) :=
        blockComp_factorsThroughProj d (fun l => g l.castSucc) ⟨j, hj⟩
      exact factorsThroughProj_comp_right _
        (factorsThroughProj_comp_left (factorsThroughProj_tensor_right (B := B) hrest) _)

/-- Left dual basis of `B₁ ⊗_Γ B₂` constructed from left dual bases of `B₁` and `B₂`. -/
theorem transferOp_step_comp {B₁ B₂ X Y Z : Type u}
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [Module.Finite k B₁] [Module.Projective Γ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₂] [Module.Projective Γ B₂]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [AddCommGroup Z] [Module k Z] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    [SMulCommClass Γ Γᵐᵒᵖ Z] [IsScalarTower k Γ Z] [IsScalarTower k Γᵐᵒᵖ Z]
    [Module.Finite k Γ]
    (f₂ : BimodHom Γ (BalancedTensor k Γ B₂ X) (BalancedTensor k Γ Y B₂))
    (f₁ : BimodHom Γ (BalancedTensor k Γ B₁ Y) (BalancedTensor k Γ Z B₁)) :
    let F : BimodHom Γ (BalancedTensor k Γ (BalancedTensor k Γ B₁ B₂) X)
        (BalancedTensor k Γ Z (BalancedTensor k Γ B₁ B₂)) :=
      ((bimodAssoc (k := k) (Γ := Γ)).toBimodHom.comp
        (bimodTensorMap (k := k) f₁ (BimodHom.id B₂))).comp
        (((bimodAssoc (k := k) (Γ := Γ)).symm.toBimodHom.comp
          (bimodTensorMap (k := k) (BimodHom.id B₁) f₂)).comp
          (bimodAssoc (k := k) (Γ := Γ)).toBimodHom)
    have : Module.Projective Γ (BalancedTensor k Γ B₁ B₂) := by
      have : Module.Finite Γ B₂ := Module.Finite.of_restrictScalars_finite k Γ B₂
      exact balancedTensor_leftProjective (k := k) (Γ := Γ) (B := B₁) (Q := B₂)
    transferOp F = (transferOp f₂).comp (transferOp f₁) := by
  intro F hP
  have : Module.Finite Γ B₁ := Module.Finite.of_restrictScalars_finite k Γ B₁
  have : Module.Finite Γ B₂ := Module.Finite.of_restrictScalars_finite k Γ B₂
  obtain ⟨d₁, b₁, h₁, hbh₁⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B₁)
  obtain ⟨d₂, b₂, h₂, hbh₂⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B₂)
  let eIdx : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
  let b12 : Fin (d₁ * d₂) → BalancedTensor k Γ B₁ B₂ :=
    fun t => BalancedTensor.tmul (b₁ (eIdx.symm t).1) (b₂ (eIdx.symm t).2)
  let h12k (i : Fin d₁) (j : Fin d₂) : BalancedTensor k Γ B₁ B₂ →ₗ[k] Γ :=
    balancedLift
      { toFun := fun u =>
          { toFun := fun v => h₁ i (MulOpposite.op (h₂ j v) • u)
            map_add' := fun v₁ v₂ => by rw [map_add, MulOpposite.op_add, add_smul, map_add]
            map_smul' := fun c v => by
              have hh2 : h₂ j (c • v) = c • h₂ j v := by
                rw [← algebraMap_smul Γ c v, map_smul, algebraMap_smul]
              change h₁ i (MulOpposite.op (h₂ j (c • v)) • u) = c • h₁ i (MulOpposite.op (h₂ j v) • u)
              rw [hh2, MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ c, map_smul, algebraMap_smul] }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [smul_add, map_add]
        map_smul' := fun c u => LinearMap.ext fun v => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_comm (MulOpposite.op (h₂ j v)) c, ← algebraMap_smul Γ c, map_smul, algebraMap_smul] }
      (fun u r v => by
        change h₁ i (MulOpposite.op (h₂ j v) • (MulOpposite.op r • u)) =
          h₁ i (MulOpposite.op (h₂ j (r • v)) • u)
        rw [(h₂ j).map_smul, smul_eq_mul, MulOpposite.op_mul, mul_smul])
  let h12 (t : Fin (d₁ * d₂)) : BalancedTensor k Γ B₁ B₂ →ₗ[Γ] Γ :=
    { toFun := h12k (eIdx.symm t).1 (eIdx.symm t).2
      map_add' := (h12k _ _).map_add
      map_smul' := fun r w => by
        induction w using balancedTensor_inductionOn with
        | tmul u v =>
          change h₁ _ (MulOpposite.op (h₂ _ v) • (r • u)) = r * h₁ _ (MulOpposite.op (h₂ _ v) • u)
          rw [← smul_comm r (MulOpposite.op (h₂ _ v)) u, (h₁ _).map_smul]; rfl
        | add w₁ w₂ hw₁ hw₂ => rw [smul_add, map_add, map_add, smul_add, hw₁, hw₂] }
  have hbh12 : ∀ w : BalancedTensor k Γ B₁ B₂, ∑ t : Fin (d₁ * d₂), h12 t w • b12 t = w := by
    intro w
    induction w using balancedTensor_inductionOn with
    | tmul u v =>
      rw [← Equiv.sum_comp eIdx]
      simp only [h12, b12, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ j : Fin d₂,
          ∑ i : Fin d₁, h12k i j (BalancedTensor.tmul u v) • BalancedTensor.tmul (b₁ i) (b₂ j) =
            BalancedTensor.tmul (MulOpposite.op (h₂ j v) • u) (b₂ j) := fun j => by
        have hsum : ∑ i : Fin d₁, BalancedTensor.tmul (k := k) (Γ := Γ)
              (h₁ i (MulOpposite.op (h₂ j v) • u) • b₁ i) (b₂ j) =
            BalancedTensor.tmul (∑ i : Fin d₁, h₁ i (MulOpposite.op (h₂ j v) • u) • b₁ i) (b₂ j) := by
          classical
          induction (Finset.univ : Finset (Fin d₁)) using Finset.induction_on with
          | empty => simp
          | insert i₀ S hi₀ ih => rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, tmul_add_left, ih]
        have hterm : ∀ i : Fin d₁,
            h12k i j (BalancedTensor.tmul u v) • BalancedTensor.tmul (b₁ i) (b₂ j) =
              BalancedTensor.tmul (h₁ i (MulOpposite.op (h₂ j v) • u) • b₁ i) (b₂ j) := fun i => by
          have hval : h12k i j (BalancedTensor.tmul u v) = h₁ i (MulOpposite.op (h₂ j v) • u) :=
            balancedLift_tmul _ _ u v
          rw [hval]
          exact balancedTensor_left_smul_tmul (k := k) (Γ := Γ) _ (b₁ i) (b₂ j)
        rw [Finset.sum_congr rfl fun i _ => hterm i, hsum, hbh₁]
      simp_rw [hinner]
      have hbal : ∀ j : Fin d₂,
          BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op (h₂ j v) • u) (b₂ j) =
            BalancedTensor.tmul u (h₂ j v • b₂ j) := fun j => tmul_balanced u (h₂ j v) (b₂ j)
      simp_rw [hbal]
      have hsum2 : ∑ j : Fin d₂, BalancedTensor.tmul (k := k) (Γ := Γ) u (h₂ j v • b₂ j) =
          BalancedTensor.tmul u (∑ j : Fin d₂, h₂ j v • b₂ j) := by
        classical
        induction (Finset.univ : Finset (Fin d₂)) using Finset.induction_on with
        | empty => simp
        | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, tmul_add_right, ih]
      rw [hsum2, hbh₂]
    | add w₁ w₂ hw₁ hw₂ =>
      simp_rw [map_add, add_smul, Finset.sum_add_distrib, hw₁, hw₂]
  rw [transferOp_eq_transferWithBasis b12 h12 hbh12,
    transferOp_eq_transferWithBasis b₂ h₂ hbh₂,
    transferOp_eq_transferWithBasis b₁ h₁ hbh₁]
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x
  change ∑ t : Fin (d₁ * d₂), evalDual (h12 t) φ (F.toFun (BalancedTensor.tmul (b12 t) x)) =
    ∑ j : Fin d₂, evalDual (h₂ j) (transferWithBasis b₁ h₁ hbh₁ f₁ φ) (f₂.toFun (BalancedTensor.tmul (b₂ j) x))
  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hstep : ∀ w : BalancedTensor k Γ Y B₂,
      ∑ i : Fin d₁, evalDual (h12 (eIdx (i, j))) φ
          ((bimodAssoc (k := k) (Γ := Γ)).toFun
            ((bimodTensorMap (k := k) f₁ (BimodHom.id B₂)).toFun
              ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul (b₁ i) w)))) =
        evalDual (h₂ j) (transferWithBasis b₁ h₁ hbh₁ f₁ φ) w := fun w => by
    induction w using balancedTensor_inductionOn with
    | tmul y v =>
      rw [evalDual_tmul]
      have hcyc : (transferWithBasis b₁ h₁ hbh₁ f₁ φ).1 (h₂ j v • y) =
          (transferWithBasis b₁ h₁ hbh₁ f₁ φ).1 (MulOpposite.op (h₂ j v) • y) :=
        (transferWithBasis b₁ h₁ hbh₁ f₁ φ).2 (h₂ j v) y
      rw [hcyc]
      change ∑ i : Fin d₁, evalDual (h12 (eIdx (i, j))) φ
          ((bimodAssoc (k := k) (Γ := Γ)).toFun
            (BalancedTensor.tmul (f₁.toFun (BalancedTensor.tmul (b₁ i) y)) v)) =
        ∑ i : Fin d₁, evalDual (h₁ i) φ (f₁.toFun (BalancedTensor.tmul (b₁ i) (MulOpposite.op (h₂ j v) • y)))
      refine Finset.sum_congr rfl fun i _ => ?_
      have hright : f₁.toFun (BalancedTensor.tmul (b₁ i) (MulOpposite.op (h₂ j v) • y)) =
          MulOpposite.op (h₂ j v) • f₁.toFun (BalancedTensor.tmul (b₁ i) y) :=
        f₁.map_smul_right' (MulOpposite.op (h₂ j v)) (BalancedTensor.tmul (b₁ i) y)
      rw [hright]
      have hev : ∀ u : BalancedTensor k Γ Z B₁,
          evalDual (h12 (eIdx (i, j))) φ ((bimodAssoc (k := k) (Γ := Γ)).toFun (BalancedTensor.tmul u v)) =
            evalDual (h₁ i) φ (MulOpposite.op (h₂ j v) • u) := fun u => by
        induction u using balancedTensor_inductionOn with
        | tmul z b₀ =>
          have hL : (bimodAssoc (k := k) (Γ := Γ)).toFun (BalancedTensor.tmul (BalancedTensor.tmul z b₀) v) =
              BalancedTensor.tmul z (BalancedTensor.tmul b₀ v) := rfl
          have hR : MulOpposite.op (h₂ j v) • BalancedTensor.tmul (k := k) (Γ := Γ) z b₀ =
              BalancedTensor.tmul z (MulOpposite.op (h₂ j v) • b₀) := rfl
          rw [hL, hR, evalDual_tmul, evalDual_tmul]
          simp only [h12, h12k, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
            balancedLift_tmul]
        | add u₁ u₂ hu₁ hu₂ =>
          rw [tmul_add_left, (bimodAssoc (k := k) (Γ := Γ)).map_add', smul_add, map_add, map_add, hu₁, hu₂]
      exact hev _
    | add w₁ w₂ hw₁ hw₂ =>
      simp_rw [tmul_add_right, (bimodAssoc (k := k) (Γ := Γ)).symm.map_add',
        (bimodTensorMap _ _).map_add', (bimodAssoc (k := k) (Γ := Γ)).map_add', map_add,
        Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hw₁ hw₂
  have hF : ∀ i : Fin d₁,
      F.toFun (BalancedTensor.tmul (b12 (eIdx (i, j))) x) =
        (bimodAssoc (k := k) (Γ := Γ)).toFun
          ((bimodTensorMap (k := k) f₁ (BimodHom.id B₂)).toFun
            ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
              (BalancedTensor.tmul (b₁ i) (f₂.toFun (BalancedTensor.tmul (b₂ j) x))))) := fun i => by
    simp only [b12, Equiv.symm_apply_apply]; rfl
  simp_rw [hF]
  exact hstep (f₂.toFun (BalancedTensor.tmul (b₂ j) x))

/-- `transferOp (blockComp d g)` equals the ordered composition of `transferOp (g i)`
(`Fin.last _` outermost, `0` innermost). -/
theorem transferOp_blockComp [Module.Finite k Γ] {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    ∀ (d : ℕ) (g : Fin d → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)),
      transferOp (blockComp d g) =
        (List.finRange d).foldl (fun acc i => (transferOp (g i)).comp acc) LinearMap.id
  | 0, _ => by
    rw [transferOp_eq_transferWithBasis (b := fun _ : Fin 1 => (1 : Γ))
      (h := fun _ => LinearMap.id) (hbh := fun x => by simp)]
    apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x
    change ∑ _ : Fin 1, evalDual LinearMap.id φ (BalancedTensor.tmul ((1 : Γ) • x) (1 : Γ)) = φ.1 x
    simp [evalDual_tmul]
  | d + 1, g => by
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    change transferOp (blockComp (d + 1) g) =
      (transferOp (g (Fin.last d))).comp
        ((List.finRange d).foldl (fun acc i => (transferOp (g i.castSucc)).comp acc) LinearMap.id)
    rw [← transferOp_blockComp d (fun i => g i.castSucc)]
    exact transferOp_step_comp (g (Fin.last d)) (blockComp d (fun i => g i.castSucc))

/-- Explicit cast equivalence `BimodPow k Γ B n₁ ≃ BimodPow k Γ B n₂` along `h : n₁ = n₂`. -/
noncomputable def bimodPowCast {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    BimodEquiv Γ (BimodPow k Γ B n₁) (BimodPow k Γ B n₂) :=
  h ▸ BimodEquiv.refl (BimodPow k Γ B n₁)

theorem bimodPowCast_tmul {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : BimodPow k Γ B n₁) (b : B) :
    (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ h)).toFun (BalancedTensor.tmul w b) =
      BalancedTensor.tmul ((bimodPowCast (k := k) (Γ := Γ) (B := B) h).toFun w) b := by
  subst h; rfl

theorem bimodPowCast_trans {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (w : BimodPow k Γ B n₁) :
    (bimodPowCast (k := k) (Γ := Γ) (B := B) h₂).toFun
        ((bimodPowCast (k := k) (Γ := Γ) (B := B) h₁).toFun w) =
      (bimodPowCast (k := k) (Γ := Γ) (B := B) (h₁.trans h₂)).toFun w := by
  subst h₁; subst h₂; rfl

/-- `succLeftEquiv` commutes with `powAddEquiv`:
`succLeftEquiv (a + b) (x ⊗ (w ⊗ u)) = cast (powAddEquiv (a + 1) b ((succLeftEquiv a (x ⊗ w)) ⊗ u))`. -/
theorem succLeft_powAdd {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (a : ℕ) :
    ∀ (b : ℕ) (x : B) (w : BimodPow k Γ B a) (u : BimodPow k Γ B b),
      (BimodPow.succLeftEquiv k Γ B (a + b)).toFun
          (BalancedTensor.tmul x ((BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w u))) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (show a + 1 + b = a + b + 1 by omega)).toFun
          ((BimodPow.powAddEquiv k Γ B (a + 1) b).toFun
            (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul x w)) u))
  | 0, x, w, r => by
    change (BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul x (MulOpposite.op r • w)) =
      MulOpposite.op r • (BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul x w)
    exact (BimodPow.succLeftEquiv k Γ B a).map_smul_right' (MulOpposite.op r) (BalancedTensor.tmul x w)
  | b + 1, x, w, u => by
    induction u using balancedTensor_inductionOn with
    | tmul u₀ b₀ =>
      change (BimodPow.succLeftEquiv k Γ B (a + b + 1)).toFun
          (BalancedTensor.tmul x (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w u₀)) b₀)) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ (show a + 1 + b = a + b + 1 by omega))).toFun
          (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B (a + 1) b).toFun
            (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul x w)) u₀)) b₀)
      rw [BimodPow.succLeftEquiv_succ_tmul, bimodPowCast_tmul, succLeft_powAdd a b x w u₀]
    | add u₁ u₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.powAddEquiv k Γ B a (b + 1)).map_add', tmul_add_right,
        (BimodPow.succLeftEquiv k Γ B (a + (b + 1))).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B (a + 1) (b + 1)).map_add', (bimodPowCast _).map_add', h₁, h₂]

/-- Associativity between `powAddEquiv` and `succLeftEquiv`:
`powAddEquiv j (a + 1) (v ⊗ succLeftEquiv a (b₁ ⊗ w)) = cast (powAddEquiv (j + 1) a ((v ⊗ b₁) ⊗ w))`. -/
theorem powAdd_succLeft_assoc {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (j : ℕ) :
    ∀ (a : ℕ) (v : BimodPow k Γ B j) (b₁ : B) (w : BimodPow k Γ B a),
      (BimodPow.powAddEquiv k Γ B j (a + 1)).toFun
          (BalancedTensor.tmul v ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w))) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (show j + 1 + a = j + (a + 1) by omega)).toFun
          ((BimodPow.powAddEquiv k Γ B (j + 1) a).toFun (BalancedTensor.tmul (BalancedTensor.tmul v b₁) w))
  | 0, v, b₁, r => by
    change BalancedTensor.tmul (k := k) (Γ := Γ) ((BimodPow.powAddEquiv k Γ B j 0).toFun
        (BalancedTensor.tmul v (1 : Γ))) (MulOpposite.op r • b₁) =
      MulOpposite.op r • BalancedTensor.tmul (k := k) (Γ := Γ) v b₁
    have h1 : (BimodPow.powAddEquiv k Γ B j 0).toFun (BalancedTensor.tmul v (1 : Γ)) = v := by
      change MulOpposite.op (1 : Γ) • v = v; simp
    rw [h1]; rfl
  | a + 1, v, b₁, w => by
    induction w using balancedTensor_inductionOn with
    | tmul w₀ b₀ =>
      change BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B j (a + 1)).toFun
          (BalancedTensor.tmul v ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w₀)))) b₀ =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ (show j + 1 + a = j + (a + 1) by omega))).toFun
          (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B (j + 1) a).toFun
            (BalancedTensor.tmul (BalancedTensor.tmul v b₁) w₀)) b₀)
      rw [bimodPowCast_tmul, powAdd_succLeft_assoc j a v b₁ w₀]
    | add w₁ w₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.succLeftEquiv k Γ B (a + 1)).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B j (a + 2)).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B (j + 1) (a + 1)).map_add', (bimodPowCast _).map_add', h₁, h₂]

/-- Associativity of `powAddEquiv`: `(w ⊗ u) ⊗ v = cast (w ⊗ (u ⊗ v))`. -/
theorem powAdd_assoc {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (a b : ℕ) :
    ∀ (c : ℕ) (w : BimodPow k Γ B a) (u : BimodPow k Γ B b) (v : BimodPow k Γ B c),
      (BimodPow.powAddEquiv k Γ B (a + b) c).toFun
          (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w u)) v) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (Nat.add_assoc a b c).symm).toFun
          ((BimodPow.powAddEquiv k Γ B a (b + c)).toFun
            (BalancedTensor.tmul w ((BimodPow.powAddEquiv k Γ B b c).toFun (BalancedTensor.tmul u v))))
  | 0, w, u, r => by
    change MulOpposite.op r • (BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w u) =
      (BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w (MulOpposite.op r • u))
    exact ((BimodPow.powAddEquiv k Γ B a b).map_smul_right' (MulOpposite.op r) (BalancedTensor.tmul w u)).symm
  | c + 1, w, u, v => by
    induction v using balancedTensor_inductionOn with
    | tmul v₀ b₀ =>
      change BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B (a + b) c).toFun
          (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B a b).toFun (BalancedTensor.tmul w u)) v₀)) b₀ =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ (Nat.add_assoc a b c).symm)).toFun
          (BalancedTensor.tmul ((BimodPow.powAddEquiv k Γ B a (b + c)).toFun
            (BalancedTensor.tmul w ((BimodPow.powAddEquiv k Γ B b c).toFun (BalancedTensor.tmul u v₀)))) b₀)
      rw [bimodPowCast_tmul, powAdd_assoc a b c w u v₀]
    | add v₁ v₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.powAddEquiv k Γ B (a + b) (c + 1)).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B b (c + 1)).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B a (b + (c + 1))).map_add', (bimodPowCast _).map_add', h₁, h₂]

/-- Left unit law for `powAddEquiv 0 d`: `1 ⊗ v ↦ cast v`. -/
theorem powAddEquiv_zero_left {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    ∀ (d : ℕ) (v : BimodPow k Γ B d),
      (BimodPow.powAddEquiv k Γ B 0 d).toFun (BalancedTensor.tmul (1 : Γ) v) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (Nat.zero_add d).symm).toFun v
  | 0, v => by
    change (1 : Γ) * v = v
    exact one_mul v
  | d + 1, v => by
    induction v using balancedTensor_inductionOn with
    | tmul v₀ b₀ =>
      change BalancedTensor.tmul (k := k) (Γ := Γ)
          ((BimodPow.powAddEquiv k Γ B 0 d).toFun (BalancedTensor.tmul (1 : Γ) v₀)) b₀ =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ (Nat.zero_add d).symm)).toFun
          (BalancedTensor.tmul v₀ b₀)
      rw [powAddEquiv_zero_left d v₀, bimodPowCast_tmul]
    | add v₁ v₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.powAddEquiv k Γ B 0 (d + 1)).map_add',
        (bimodPowCast _).map_add', h₁, h₂]

/-- Compatibility of `powMulEquiv` with `succLeftEquiv` on `B^d`:
`powMulEquiv d (q + 1) (succLeftEquiv (B^d) q (u ⊗ w)) = cast (powAddEquiv d (d * q) (u ⊗ powMulEquiv d q w))`. -/
theorem powMul_succLeft {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (d : ℕ) :
    ∀ (q : ℕ) (u : BimodPow k Γ B d) (w : BimodPow k Γ (BimodPow k Γ B d) q),
      (BimodPow.powMulEquiv k Γ B d (q + 1)).toFun
          ((BimodPow.succLeftEquiv k Γ (BimodPow k Γ B d) q).toFun (BalancedTensor.tmul u w)) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (show d + d * q = d * (q + 1) by ring)).toFun
          ((BimodPow.powAddEquiv k Γ B d (d * q)).toFun
            (BalancedTensor.tmul u ((BimodPow.powMulEquiv k Γ B d q).toFun w)))
  | 0, u, r => by
    change (BimodPow.powAddEquiv k Γ B 0 d).toFun (BalancedTensor.tmul (1 : Γ) (MulOpposite.op r • u)) =
      (bimodPowCast (k := k) (Γ := Γ) (B := B) (show d + 0 = 0 + d by omega)).toFun (MulOpposite.op r • u)
    rw [powAddEquiv_zero_left]
  | q + 1, u, w => by
    induction w using balancedTensor_inductionOn with
    | tmul w₀ u₀ =>
      change (BimodPow.powAddEquiv k Γ B (d * (q + 1)) d).toFun
          (BalancedTensor.tmul
            ((BimodPow.powMulEquiv k Γ B d (q + 1)).toFun
              ((BimodPow.succLeftEquiv k Γ (BimodPow k Γ B d) q).toFun (BalancedTensor.tmul u w₀))) u₀) =
        (bimodPowCast (k := k) (Γ := Γ) (B := B) (show d + d * (q + 1) = d * (q + 2) by ring)).toFun
          ((BimodPow.powAddEquiv k Γ B d (d * (q + 1))).toFun
            (BalancedTensor.tmul u
              ((BimodPow.powAddEquiv k Γ B (d * q) d).toFun
                (BalancedTensor.tmul ((BimodPow.powMulEquiv k Γ B d q).toFun w₀) u₀))))
      rw [powMul_succLeft d q u w₀]
      have hcast_pull : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (z : BimodPow k Γ B n₁) (v : BimodPow k Γ B d),
          (BimodPow.powAddEquiv k Γ B n₂ d).toFun
              (BalancedTensor.tmul ((bimodPowCast (k := k) (Γ := Γ) (B := B) h).toFun z) v) =
            (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg (· + d) h)).toFun
              ((BimodPow.powAddEquiv k Γ B n₁ d).toFun (BalancedTensor.tmul z v)) := by
        intro n₁ n₂ h z v; subst h; rfl
      rw [hcast_pull, powAdd_assoc d (d * q) d u ((BimodPow.powMulEquiv k Γ B d q).toFun w₀) u₀,
        bimodPowCast_trans]
      rfl
    | add w₁ w₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.succLeftEquiv k Γ (BimodPow k Γ B d) (q + 1)).map_add',
        (BimodPow.powMulEquiv k Γ B d (q + 2)).map_add',
        (BimodPow.powMulEquiv k Γ B d (q + 1)).map_add', tmul_add_right,
        (BimodPow.powAddEquiv k Γ B d (d * (q + 1))).map_add', (bimodPowCast _).map_add', h₁, h₂]

/-- Helper cyclic form pullback used in `rotPowOp_blockComp_conj` to keep `whnf` fast. -/
private noncomputable def rotBlockPull {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    {m : ℕ} (j a : ℕ) (h : j + a = m + 1)
    (φ : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X)) :
    CyclicForms k Γ (BalancedTensor k Γ (BalancedTensor k Γ (BimodPow k Γ B a) X) (BimodPow k Γ B j)) :=
  CyclicForms.rotate (CyclicForms.pullback
    ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B j) (Y := BimodPow k Γ B a) (Z := X)).symm.trans
      (bimodTensorEquiv ((BimodPow.powAddEquiv k Γ B j a).trans (bimodPowCast (k := k) (Γ := Γ) (B := B) h))
        (BimodEquiv.refl X))).toBimodHom φ)

private theorem rotBlockPull_tmul {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    {m : ℕ} (j a : ℕ) (h : j + a = m + 1)
    (φ : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X))
    (w : BimodPow k Γ B a) (x : X) (v : BimodPow k Γ B j) :
    (rotBlockPull j a h φ).1 (BalancedTensor.tmul (BalancedTensor.tmul w x) v) =
      φ.1 (BalancedTensor.tmul ((bimodPowCast (k := k) (Γ := Γ) (B := B) h).toFun
        ((BimodPow.powAddEquiv k Γ B j a).toFun (BalancedTensor.tmul v w))) x) := rfl

private theorem bimodAssoc_symm_tmul {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [AddCommGroup Z] [Module k Z] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    [SMulCommClass Γ Γᵐᵒᵖ Z] [IsScalarTower k Γ Z] [IsScalarTower k Γᵐᵒᵖ Z]
    (x : X) (y : Y) (z : Z) :
    (bimodAssoc (k := k) (Γ := Γ) (X := X) (Y := Y) (Z := Z)).symm.toFun
        (BalancedTensor.tmul x (BalancedTensor.tmul y z)) =
      BalancedTensor.tmul (BalancedTensor.tmul x y) z := rfl

set_option maxHeartbeats 800000 in
private theorem rotPowOp_blockComp_gen {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (m : ℕ) :
    ∀ (j : ℕ) (a : ℕ) (haj : a + j = m + 1)
      (gs : Fin j → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B))
      (φ : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X))
      (w : BimodPow k Γ B a) (u : BimodPow k Γ B j) (x : X),
      ((List.finRange j).foldl (fun acc i => (rotPowOp m (gs i)).comp acc) LinearMap.id φ).1
          (BalancedTensor.tmul ((bimodPowCast haj).toFun ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u))) x) =
        (rotBlockPull j a (Nat.add_comm j a ▸ haj) φ).1
          ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B j)).symm.toFun
            (BalancedTensor.tmul w ((blockComp j gs).toFun (BalancedTensor.tmul u x))))
  | 0, a, haj, gs, φ, w, r, x => by
    change φ.1 (BalancedTensor.tmul ((bimodPowCast haj).toFun (MulOpposite.op r • w)) x) =
      (rotBlockPull 0 a (Nat.add_comm 0 a ▸ haj) φ).1 (BalancedTensor.tmul (BalancedTensor.tmul w (r • x)) (1 : Γ))
    rw [rotBlockPull_tmul, powAddEquiv_zero_left, bimodPowCast_trans,
      (bimodPowCast haj).map_smul_right', tmul_balanced]
  | j + 1, a, haj, gs, φ, w, u, x => by
    have haj0 : a + j = m := by omega
    let rX := rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := X) m
    let ΦR := rotBlockPull (j + 1) a (Nat.add_comm (j + 1) a ▸ haj) φ
    induction u using balancedTensor_inductionOn with
    | tmul u₀ b₀ =>
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      let ψ := (List.finRange j).foldl (fun acc i => (rotPowOp m (gs i.castSucc)).comp acc) LinearMap.id φ
      let ΦL := CyclicForms.rotate (CyclicForms.pullback rX.toBimodHom ψ)
      have hLHS_step : ((rotPowOp m (gs (Fin.last j))).comp
          ((List.finRange j).foldl (fun acc i => (rotPowOp m (gs i.castSucc)).comp acc) LinearMap.id) φ).1
          (BalancedTensor.tmul ((bimodPowCast haj).toFun
            ((BimodPow.powAddEquiv k Γ B a (j + 1)).toFun (BalancedTensor.tmul w (BalancedTensor.tmul u₀ b₀)))) x) =
          ΦL.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.toFun
              (BalancedTensor.tmul ((bimodPowCast haj0).toFun
                ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u₀)))
                ((gs (Fin.last j)).toFun (BalancedTensor.tmul b₀ x)))) := by
        have htmul : (bimodPowCast (k := k) (Γ := Γ) (B := B) haj).toFun
            ((BimodPow.powAddEquiv k Γ B a (j + 1)).toFun (BalancedTensor.tmul w (BalancedTensor.tmul u₀ b₀))) =
            BalancedTensor.tmul ((bimodPowCast (k := k) (Γ := Γ) (B := B) haj0).toFun
              ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u₀))) b₀ :=
          bimodPowCast_tmul haj0 _ b₀
        change (rotPowOp m (gs (Fin.last j)) ψ).1 (BalancedTensor.tmul _ x) = _
        rw [htmul]
        rfl
      rw [hLHS_step]
      have hmatch : ∀ z : BalancedTensor k Γ X B,
          ΦL.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.toFun
                (BalancedTensor.tmul ((bimodPowCast haj0).toFun
                  ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u₀))) z)) =
            ΦR.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.toFun
                (BalancedTensor.tmul w
                  ((bimodAssoc (k := k) (Γ := Γ) (X := X) (Y := BimodPow k Γ B j) (Z := B)).toFun
                    ((bimodTensorMap (k := k) (blockComp j (fun i => gs i.castSucc)) (BimodHom.id B)).toFun
                      ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B j) (Y := X) (Z := B)).symm.toFun
                        (BalancedTensor.tmul u₀ z)))))) := fun z => by
        induction z using balancedTensor_inductionOn with
        | tmul x₁ b₁ =>
          have haj' : (a + 1) + j = m + 1 := by omega
          have h1 := rotPowOp_blockComp_gen m j (a + 1) haj' (fun i => gs i.castSucc) φ
            ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w)) u₀ x₁
          have hLHS_eq : ΦL.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.toFun
                  (BalancedTensor.tmul ((bimodPowCast haj0).toFun
                    ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u₀)))
                    (BalancedTensor.tmul x₁ b₁))) =
              ψ.1 (BalancedTensor.tmul ((bimodPowCast haj').toFun
                ((BimodPow.powAddEquiv k Γ B (a + 1) j).toFun
                  (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w)) u₀))) x₁) := by
            have hcast_succ : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : BimodPow k Γ B n₁),
                (BimodPow.succLeftEquiv k Γ B n₂).toFun
                    (BalancedTensor.tmul b₁ ((bimodPowCast (k := k) (Γ := Γ) (B := B) h).toFun v)) =
                  (bimodPowCast (k := k) (Γ := Γ) (B := B) (congrArg Nat.succ h)).toFun
                    ((BimodPow.succLeftEquiv k Γ B n₁).toFun (BalancedTensor.tmul b₁ v)) := by
              intro n₁ n₂ h v; subst h; rfl
            change ψ.1 (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun
              (BalancedTensor.tmul b₁ ((bimodPowCast haj0).toFun
                ((BimodPow.powAddEquiv k Γ B a j).toFun (BalancedTensor.tmul w u₀))))) x₁) = _
            rw [hcast_succ, succLeft_powAdd a j b₁ w u₀, bimodPowCast_trans]
          rw [hLHS_eq, h1]
          let ΦM := rotBlockPull j (a + 1) (Nat.add_comm j (a + 1) ▸ haj') φ
          have hRHS_eq : ∀ t : BalancedTensor k Γ X (BimodPow k Γ B j),
              ΦM.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B (a + 1)) (Y := X) (Z := BimodPow k Γ B j)).symm.toFun
                  (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w)) t)) =
              ΦR.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.toFun
                  (BalancedTensor.tmul w ((bimodAssoc (k := k) (Γ := Γ) (X := X) (Y := BimodPow k Γ B j) (Z := B)).toFun
                    (BalancedTensor.tmul t b₁)))) := fun t => by
            induction t using balancedTensor_inductionOn with
            | tmul x₂ v =>
              change (rotBlockPull j (a + 1) (Nat.add_comm j (a + 1) ▸ haj') φ).1
                  (BalancedTensor.tmul (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B a).toFun (BalancedTensor.tmul b₁ w)) x₂) v) =
                (rotBlockPull (j + 1) a (Nat.add_comm (j + 1) a ▸ haj) φ).1
                  (BalancedTensor.tmul (BalancedTensor.tmul w x₂) (BalancedTensor.tmul v b₁))
              rw [rotBlockPull_tmul, rotBlockPull_tmul, powAdd_succLeft_assoc j a v b₁ w, bimodPowCast_trans]
            | add t₁ t₂ ht₁ ht₂ =>
              rw [tmul_add_right, tmul_add_left,
                (bimodAssoc (k := k) (Γ := Γ) (X := X) (Y := BimodPow k Γ B j) (Z := B)).map_add',
                tmul_add_right,
                (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B (a + 1)) (Y := X) (Z := BimodPow k Γ B j)).symm.map_add',
                (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.map_add',
                map_add, map_add, ht₁, ht₂]
          exact hRHS_eq _
        | add z₁ z₂ hz₁ hz₂ =>
          rw [tmul_add_right, tmul_add_right,
            (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.map_add',
            (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B j) (Y := X) (Z := B)).symm.map_add',
            (bimodTensorMap (k := k) (blockComp j (fun i => gs i.castSucc)) (BimodHom.id B)).map_add',
            (bimodAssoc (k := k) (Γ := Γ) (X := X) (Y := BimodPow k Γ B j) (Z := B)).map_add',
            tmul_add_right,
            (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.map_add',
            map_add, map_add, hz₁, hz₂]
      exact hmatch ((gs (Fin.last j)).toFun (BalancedTensor.tmul b₀ x))
    | add u₁ u₂ hu₁ hu₂ =>
      change ((List.finRange (j + 1)).foldl (fun acc i => (rotPowOp m (gs i)).comp acc) LinearMap.id φ).1
          (BalancedTensor.tmul ((bimodPowCast haj).toFun
            ((BimodPow.powAddEquiv k Γ B a (j + 1)).toFun (BalancedTensor.tmul w (u₁ + u₂)))) x) =
        ΦR.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.toFun
          (BalancedTensor.tmul w ((blockComp (j + 1) gs).toFun (BalancedTensor.tmul (u₁ + u₂) x))))
      rw [tmul_add_right, (BimodPow.powAddEquiv k Γ B a (j + 1)).map_add',
        (bimodPowCast haj).map_add', tmul_add_left, map_add,
        tmul_add_left, (blockComp (j + 1) gs).map_add', tmul_add_right,
        (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B a) (Y := X) (Z := BimodPow k Γ B (j + 1))).symm.map_add',
        map_add]
      exact congrArg₂ (· + ·) hu₁ hu₂

set_option maxHeartbeats 800000 in
/-- Single-step compatibility for `rotPowOp`: for `q ≥ 1` (`q = q' + 1`) and `d ≥ 1` (`d = d' + 1`),
`rotPowOp q' (blockComp (d' + 1) g)` on `(B^{d'+1})^{q'+1} ⊗ X` is conjugated via
`powMulEquiv (d' + 1) (q' + 1) ⊗ 1_X` to the `(d' + 1)`-fold composition of `rotPowOp` on
`B^{(d'+1)*(q'+1)} ⊗ X`! -/
theorem rotPowOp_blockComp_conj {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (d' q' : ℕ)
    (g : Fin (d' + 1) → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) :
    let d := d' + 1
    let q := q' + 1
    let m := d * q - 1
    have hm : m + 1 = d * q := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos d') (Nat.succ_pos q'))
    let eCast : BimodEquiv Γ (BimodPow k Γ B (d * q)) (BimodPow k Γ B (m + 1)) :=
      bimodPowCast hm.symm
    let e : BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ (BimodPow k Γ B d) q) X)
        (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) :=
      bimodTensorEquiv ((BimodPow.powMulEquiv k Γ B d q).trans eCast) (BimodEquiv.refl X)
    (rotPowOp q' (blockComp d g)).comp (CyclicForms.pullback e.toBimodHom) =
      (CyclicForms.pullback e.toBimodHom).comp
        ((List.finRange d).foldl (fun acc i => (rotPowOp m (g i)).comp acc) LinearMap.id) := by
  intro d q m hm eCast e
  let rQ := rotPowRepack (k := k) (Γ := Γ) (B := BimodPow k Γ B d) (Y := X) q'
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wu x
  induction wu using balancedTensor_inductionOn with
  | tmul w u =>
    have haj : d * q' + d = m + 1 := hm.symm
    have h := rotPowOp_blockComp_gen m d (d * q') haj g φ ((BimodPow.powMulEquiv k Γ B d q').toFun w) u x
    let ΦA := CyclicForms.rotate (CyclicForms.pullback rQ.toBimodHom (CyclicForms.pullback e.toBimodHom φ))
    let ΦB := rotBlockPull d (d * q') (Nat.add_comm d (d * q') ▸ haj) φ
    change ΦA.1 ((bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ (BimodPow k Γ B d) q') (Y := X) (Z := BimodPow k Γ B d)).symm.toFun
          (BalancedTensor.tmul w ((blockComp d g).toFun (BalancedTensor.tmul u x)))) =
      ((List.finRange d).foldl (fun acc i => (rotPowOp m (g i)).comp acc) LinearMap.id φ).1
        (BalancedTensor.tmul ((bimodPowCast haj).toFun
          ((BimodPow.powAddEquiv k Γ B (d * q') d).toFun
            (BalancedTensor.tmul ((BimodPow.powMulEquiv k Γ B d q').toFun w) u))) x)
    rw [h]
    have hmatch : ∀ t : BalancedTensor k Γ X (BimodPow k Γ B d),
        ΦA.1 ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w t)) =
          ΦB.1 ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun
            (BalancedTensor.tmul ((BimodPow.powMulEquiv k Γ B d q').toFun w) t)) := fun t => by
      induction t using balancedTensor_inductionOn with
      | tmul x₁ u₁ =>
        rw [bimodAssoc_symm_tmul, bimodAssoc_symm_tmul]
        have hstepL2 : ΦA.1 (BalancedTensor.tmul (BalancedTensor.tmul w x₁) u₁) =
            (CyclicForms.pullback e.toBimodHom φ).1 (rQ.toFun (BalancedTensor.tmul u₁ (BalancedTensor.tmul w x₁))) := rfl
        have hstepL3 : rQ.toFun (BalancedTensor.tmul u₁ (BalancedTensor.tmul w x₁)) =
            BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ (BimodPow k Γ B d) q').toFun (BalancedTensor.tmul u₁ w)) x₁ :=
          rotPowRepack_tmul q' u₁ w x₁
        have hstepL4 : ∀ z : BimodPow k Γ (BimodPow k Γ B d) (q' + 1),
            (CyclicForms.pullback e.toBimodHom φ).1 (BalancedTensor.tmul z x₁) =
              φ.1 (BalancedTensor.tmul ((bimodPowCast (k := k) (Γ := Γ) (B := B) hm.symm).toFun
                ((BimodPow.powMulEquiv k Γ B d (q' + 1)).toFun z)) x₁) := fun _ => rfl
        rw [hstepL2, hstepL3, hstepL4, rotBlockPull_tmul, powMul_succLeft d q' u₁ w, bimodPowCast_trans]
      | add t₁ t₂ ht₁ ht₂ =>
        rw [tmul_add_right, tmul_add_right,
          (bimodAssoc (k := k) (Γ := Γ)).symm.map_add',
          (bimodAssoc (k := k) (Γ := Γ)).symm.map_add',
          map_add, map_add, ht₁, ht₂]
    exact hmatch _
  | add a₁ a₂ h₁ h₂ =>
    have h₁' : (rotPowOp q' (blockComp d g) (CyclicForms.pullback e.toBimodHom φ)).1 (BalancedTensor.tmul a₁ x) =
      (CyclicForms.pullback e.toBimodHom
        ((List.finRange d).foldl (fun acc i => (rotPowOp m (g i)).comp acc) LinearMap.id φ)).1
        (BalancedTensor.tmul a₁ x) := h₁
    have h₂' : (rotPowOp q' (blockComp d g) (CyclicForms.pullback e.toBimodHom φ)).1 (BalancedTensor.tmul a₂ x) =
      (CyclicForms.pullback e.toBimodHom
        ((List.finRange d).foldl (fun acc i => (rotPowOp m (g i)).comp acc) LinearMap.id φ)).1
        (BalancedTensor.tmul a₂ x) := h₂
    change (rotPowOp q' (blockComp d g) (CyclicForms.pullback e.toBimodHom φ)).1 (BalancedTensor.tmul (a₁ + a₂) x) =
      (CyclicForms.pullback e.toBimodHom
        ((List.finRange d).foldl (fun acc i => (rotPowOp m (g i)).comp acc) LinearMap.id φ)).1
        (BalancedTensor.tmul (a₁ + a₂) x)
    rw [tmul_add_left, map_add, map_add, h₁', h₂']

end RotPowOp

end ExactCategoriesProjectiveInjective.Bimodule
