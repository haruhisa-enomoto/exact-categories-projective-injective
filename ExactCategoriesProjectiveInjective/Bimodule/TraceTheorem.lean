module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ExactCategoriesProjectiveInjective.Bimodule.BaseChange
public import ExactCategoriesProjectiveInjective.Bimodule.PoweredClosing
public import ExactCategoriesProjectiveInjective.Bimodule.ProjectiveTrace
public import ExactCategoriesProjectiveInjective.Bimodule.SplitAlgebra
public import ExactCategoriesProjectiveInjective.Bimodule.StableTrace
public import ExactCategoriesProjectiveInjective.Bimodule.TensorPower
public import ExactCategoriesProjectiveInjective.Bimodule.WittLift
public import ExactCategoriesProjectiveInjective.Statement

/-!
# Theorem 5.1: All-Characteristic Bimodule Trace Theorem

This file completes the proof of the all-characteristic Bimodule Trace Theorem
(`ExactCategoriesProjectiveInjective.Statement.BimoduleTraceTheorem`):

Let `k` be any field, `Γ` a split finite-dimensional `k`-algebra, `B` a finite-dimensional
biprojective `Γ`-bimodule (central over `k`), and `ε : B → Γ` a bimodule homomorphism whose
left and right contractions `ε ⊗ 1_B` and `1_B ⊗ ε : B ⊗_Γ B → B` are stably invertible modulo
projective bimodules. Then the induced endomorphisms `- ⊗_Γ B` on `K₀^sp(proj Γ)` and
`B ⊗_Γ -` on `K₀^sp(proj Γᵒᵖ)` have equal integer traces.

## Proof structure

1. **Characteristic 0**: already proved in `ExactCategoriesProjectiveInjective.Bimodule.CharacterSpace`
   (`trace_leftMatrix_eq_rightMatrix_of_charZero`).
2. **Characteristic `p > 0`, algebraically closed `K`**: compare the powered character formula
   (`powered_char_formula`) for `(D, B)` with `wittReduction p r K` against `(D.op, BimodOp B)`
   with `wittFrobReduction p r K`, using `op_cyclicRot_equiv` and
   `poweredTrace_eq_frob_inv_of_pow_succ_eq_one` to cancel the powered cyclic rotation traces.
   Then `BimodPow.trace_pow_sub_eq` and `witt_intCast_eq_zero_iff` show
   `p^{r+1} ∣ tr(leftMatrix B) - tr(rightMatrix B)` for every `r : ℕ`, forcing equality in `ℤ`.
3. **Characteristic `p > 0`, arbitrary field `k`**: base-change `(D, B, ε, εL, εR)` to
   `K = AlgebraicClosure k` via `BaseChange`, apply the algebraically closed case, and pull back
   matrices via `SplitData.leftMatrix_baseChange` and `SplitData.rightMatrix_baseChange`.
4. **Assembly**: deduce `ExactCategoriesProjectiveInjective.Statement.BimoduleTraceTheorem` by splitting on `CharP.exists k`
   and connecting `D.leftMatrix B` / `D.rightMatrix B` to `D.leftProjEnd B` / `D.rightProjEnd B`.
-/

@[expose] public section

open scoped TensorProduct ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod
open ExactCategoriesProjectiveInjective.Statement

namespace ExactCategoriesProjectiveInjective.Bimodule

universe u

section OppositeStablyIdempotent

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Transport stably idempotent bimodule data `(ε, εL, εR)` on `B` over `Γ` to `BimodOp B`
over `Γᵐᵒᵖ`, swapping left and right contractions via tensor reversal. -/
theorem bimodOp_stablyIdempotent {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    ∃ (εOp : BimodHom Γᵐᵒᵖ (BimodOp B) Γᵐᵒᵖ)
      (εL_op εR_op : BimodHom Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) (BimodOp B)),
      (∀ x y : BimodOp B, εL_op.toFun (BalancedTensor.tmul x y) = εOp.toFun x • y) ∧
      (∀ x y : BimodOp B, εR_op.toFun (BalancedTensor.tmul x y) = MulOpposite.op (εOp.toFun y) • x) ∧
      IsStablyIso k Γᵐᵒᵖ εL_op ∧ IsStablyIso k Γᵐᵒᵖ εR_op := by
  let εOp : BimodHom Γᵐᵒᵖ (BimodOp B) Γᵐᵒᵖ :=
    { toFun := fun ⟨b⟩ => MulOpposite.op (ε.toFun b)
      map_add' := fun ⟨b₁⟩ ⟨b₂⟩ => by
        change MulOpposite.op (ε.toFun (b₁ + b₂)) = MulOpposite.op (ε.toFun b₁) + MulOpposite.op (ε.toFun b₂)
        rw [ε.map_add', MulOpposite.op_add]
      map_smul_left' := fun r ⟨b⟩ => by
        change MulOpposite.op (ε.toFun (r • b)) = r * MulOpposite.op (ε.toFun b)
        rw [ε.map_smul_right']; rfl
      map_smul_right' := fun r ⟨b⟩ => by
        change MulOpposite.op (ε.toFun (r.unop.unop • b)) = MulOpposite.op (ε.toFun b) * r.unop
        rw [ε.map_smul_left']; rfl }
  let revInv : BimodHom Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B))
      (BimodOp (BalancedTensor k Γ B B)) :=
    let ψ : BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B) →ₗ[k]
        BimodOp (BalancedTensor k Γ B B) :=
      balancedLift
        { toFun := fun ⟨y⟩ =>
            { toFun := fun ⟨x⟩ => BimodOp.mk (BalancedTensor.tmul x y)
              map_add' := fun ⟨x₁⟩ ⟨x₂⟩ => congrArg BimodOp.mk (tmul_add_left x₁ x₂ y)
              map_smul' := fun c ⟨x⟩ => congrArg BimodOp.mk (tmul_smul_left c x y) }
          map_add' := fun ⟨y₁⟩ ⟨y₂⟩ => LinearMap.ext fun ⟨x⟩ => congrArg BimodOp.mk (tmul_add_right x y₁ y₂)
          map_smul' := fun c ⟨y⟩ => LinearMap.ext fun ⟨x⟩ => congrArg BimodOp.mk (tmul_smul_right c x y) }
        (fun ⟨y⟩ r ⟨x⟩ => by
          apply congrArg BimodOp.mk
          change BalancedTensor.tmul x (r.unop • y) = BalancedTensor.tmul (r • x) y
          exact (tmul_balanced x r.unop y).symm)
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul_left' := fun r w => by
        induction w using balancedTensor_inductionOn with
        | tmul y x => cases y; cases x; rfl
        | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      map_smul_right' := fun r w => by
        induction w using balancedTensor_inductionOn with
        | tmul y x => cases y; cases x; rfl
        | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
  let revTo : BimodHom Γᵐᵒᵖ (BimodOp (BalancedTensor k Γ B B))
      (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) :=
    let φ : BalancedTensor k Γ B B →ₗ[k] BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B) :=
      balancedLift
        { toFun := fun x =>
            { toFun := fun y => BalancedTensor.tmul (BimodOp.mk y) (BimodOp.mk x)
              map_add' := fun y₁ y₂ => tmul_add_left (BimodOp.mk y₁) (BimodOp.mk y₂) _
              map_smul' := fun c y => tmul_smul_left c (BimodOp.mk y) _ }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => tmul_add_right _ (BimodOp.mk x₁) (BimodOp.mk x₂)
          map_smul' := fun c x => LinearMap.ext fun y => tmul_smul_right c _ (BimodOp.mk x) }
        (fun x r y => by
          change BalancedTensor.tmul (BimodOp.mk y) (BimodOp.mk (MulOpposite.op r • x)) =
            BalancedTensor.tmul (BimodOp.mk (r • y)) (BimodOp.mk x)
          exact (tmul_balanced (k := k) (Γ := Γᵐᵒᵖ) (BimodOp.mk y) (MulOpposite.op r) (BimodOp.mk x)).symm)
    { toFun := fun ⟨z⟩ => φ z
      map_add' := fun ⟨z₁⟩ ⟨z₂⟩ => φ.map_add z₁ z₂
      map_smul_left' := fun r ⟨z⟩ => by
        induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          dsimp only at h₁ h₂ ⊢
          change φ (r • (z₁ + z₂)) = r • φ (z₁ + z₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun r ⟨z⟩ => by
        induction z using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add z₁ z₂ h₁ h₂ =>
          dsimp only at h₁ h₂ ⊢
          change φ (r.unop.unop • (z₁ + z₂)) = r • φ (z₁ + z₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let opMap {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
      [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
      (f : BimodHom Γ X Y) : BimodHom Γᵐᵒᵖ (BimodOp X) (BimodOp Y) :=
    { toFun := fun ⟨x⟩ => ⟨f.toFun x⟩
      map_add' := fun ⟨x₁⟩ ⟨x₂⟩ => congrArg BimodOp.mk (f.map_add' x₁ x₂)
      map_smul_left' := fun r ⟨x⟩ => congrArg BimodOp.mk (f.map_smul_right' r x)
      map_smul_right' := fun r ⟨x⟩ => congrArg BimodOp.mk (f.map_smul_left' r.unop.unop x) }
  let freeOpTo : BimodHom Γᵐᵒᵖ (BimodOp (FreeBimod k Γ)) (FreeBimod k Γᵐᵒᵖ) :=
    let φ : (Γ ⊗[k] Γ) →ₗ[k] (Γᵐᵒᵖ ⊗[k] Γᵐᵒᵖ) :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun c => MulOpposite.op c ⊗ₜ[k] MulOpposite.op a
              map_add' := fun c₁ c₂ => by rw [MulOpposite.op_add, TensorProduct.add_tmul]
              map_smul' := fun t c => by rw [MulOpposite.op_smul, TensorProduct.smul_tmul']; rfl }
          map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [MulOpposite.op_add, TensorProduct.tmul_add]
          map_smul' := fun t a => LinearMap.ext fun c => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [MulOpposite.op_smul, TensorProduct.tmul_smul] }
    { toFun := fun ⟨⟨v⟩⟩ => ⟨φ v⟩
      map_add' := fun ⟨⟨v₁⟩⟩ ⟨⟨v₂⟩⟩ => congrArg FreeBimod.mk (φ.map_add v₁ v₂)
      map_smul_left' := fun r ⟨⟨v⟩⟩ => by
        apply congrArg FreeBimod.mk
        induction v using TensorProduct.inductionOn with
        | tmul a c =>
          change MulOpposite.op (c * r.unop) ⊗ₜ[k] MulOpposite.op a =
            (r * MulOpposite.op c) ⊗ₜ[k] MulOpposite.op a
          rw [MulOpposite.op_mul, MulOpposite.op_unop]
        | add v₁ v₂ h₁ h₂ =>
          change φ (TensorProduct.map LinearMap.id (LinearMap.mulRight k r.unop) (v₁ + v₂)) =
            TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (φ (v₁ + v₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun r ⟨⟨v⟩⟩ => by
        apply congrArg FreeBimod.mk
        induction v using TensorProduct.inductionOn with
        | tmul a c =>
          change MulOpposite.op c ⊗ₜ[k] MulOpposite.op (r.unop.unop * a) =
            MulOpposite.op c ⊗ₜ[k] (MulOpposite.op a * r.unop)
          rw [MulOpposite.op_mul, MulOpposite.op_unop]
        | add v₁ v₂ h₁ h₂ =>
          change φ (TensorProduct.map (LinearMap.mulLeft k r.unop.unop) LinearMap.id (v₁ + v₂)) =
            TensorProduct.map LinearMap.id (LinearMap.mulRight k r.unop) (φ (v₁ + v₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let freeOpInv : BimodHom Γᵐᵒᵖ (FreeBimod k Γᵐᵒᵖ) (BimodOp (FreeBimod k Γ)) :=
    let ψ : (Γᵐᵒᵖ ⊗[k] Γᵐᵒᵖ) →ₗ[k] (Γ ⊗[k] Γ) :=
      TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun a => a.unop ⊗ₜ[k] c.unop
              map_add' := fun a₁ a₂ => TensorProduct.add_tmul _ _ _
              map_smul' := fun t a => TensorProduct.smul_tmul' t _ _ }
          map_add' := fun c₁ c₂ => LinearMap.ext fun a => TensorProduct.tmul_add _ _ _
          map_smul' := fun t c => LinearMap.ext fun a => TensorProduct.tmul_smul t _ _ }
    { toFun := fun ⟨v⟩ => ⟨⟨ψ v⟩⟩
      map_add' := fun ⟨v₁⟩ ⟨v₂⟩ => congrArg BimodOp.mk (congrArg FreeBimod.mk (ψ.map_add v₁ v₂))
      map_smul_left' := fun r ⟨v⟩ => by
        apply congrArg BimodOp.mk; apply congrArg FreeBimod.mk
        induction v using TensorProduct.inductionOn with
        | tmul c a => rfl
        | add v₁ v₂ h₁ h₂ =>
          change ψ (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (v₁ + v₂)) =
            TensorProduct.map LinearMap.id (LinearMap.mulRight k r.unop) (ψ (v₁ + v₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun r ⟨v⟩ => by
        apply congrArg BimodOp.mk; apply congrArg FreeBimod.mk
        induction v using TensorProduct.inductionOn with
        | tmul c a => rfl
        | add v₁ v₂ h₁ h₂ =>
          change ψ (TensorProduct.map LinearMap.id (LinearMap.mulRight k r.unop) (v₁ + v₂)) =
            TensorProduct.map (LinearMap.mulLeft k r.unop.unop) LinearMap.id (ψ (v₁ + v₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  have hOp_proj : ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
      [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
      {f : BimodHom Γ X Y}, FactorsThroughProjectiveBimodule k Γ f →
      FactorsThroughProjectiveBimodule k Γᵐᵒᵖ (opMap f) := by
    intro X Y _ _ _ _ _ _ f ⟨n, a, b, hab⟩
    refine ⟨n,
      { toFun := fun x i => freeOpTo.toFun ⟨a.toFun x.val i⟩
        map_add' := fun ⟨x₁⟩ ⟨x₂⟩ => funext fun i => by
          have := congrFun (a.map_add' x₁ x₂) i
          exact (congrArg (fun u => freeOpTo.toFun ⟨u⟩) this).trans (freeOpTo.map_add' _ _)
        map_smul_left' := fun r ⟨x⟩ => funext fun i => by
          have := congrFun (a.map_smul_right' r x) i
          exact (congrArg (fun u => freeOpTo.toFun ⟨u⟩) this).trans (freeOpTo.map_smul_left' r _)
        map_smul_right' := fun r ⟨x⟩ => funext fun i => by
          have := congrFun (a.map_smul_left' r.unop.unop x) i
          exact (congrArg (fun u => freeOpTo.toFun ⟨u⟩) this).trans (freeOpTo.map_smul_right' r _) },
      { toFun := fun v => ⟨b.toFun (fun i => (freeOpInv.toFun (v i)).val)⟩
        map_add' := fun v₁ v₂ => congrArg BimodOp.mk (by
          rw [← b.map_add']; congr 1; funext i
          exact congrArg BimodOp.val (freeOpInv.map_add' (v₁ i) (v₂ i)))
        map_smul_left' := fun r v => congrArg BimodOp.mk (by
          rw [← b.map_smul_right']; congr 1; funext i
          exact congrArg BimodOp.val (freeOpInv.map_smul_left' r (v i)))
        map_smul_right' := fun r v => congrArg BimodOp.mk (by
          rw [← b.map_smul_left']; congr 1; funext i
          exact congrArg BimodOp.val (freeOpInv.map_smul_right' r (v i))) },
      fun ⟨x⟩ => congrArg BimodOp.mk ?_⟩
    rw [hab x]; congr 1; funext i
    suffices ∀ u : FreeBimod k Γ, u = (freeOpInv.toFun (freeOpTo.toFun ⟨u⟩)).val from
      this (a.toFun x i)
    rintro ⟨z⟩
    apply congrArg FreeBimod.mk
    induction z using TensorProduct.inductionOn with
    | tmul a₀ c₀ => rfl
    | add z₁ z₂ h₁ h₂ =>
      change z₁ + z₂ = (freeOpInv.toFun (freeOpTo.toFun (BimodOp.mk (FreeBimod.mk z₁) + BimodOp.mk (FreeBimod.mk z₂)))).val.val
      rw [freeOpTo.map_add', freeOpInv.map_add']; exact congrArg₂ (· + ·) h₁ h₂
  let εL_op : BimodHom Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) (BimodOp B) :=
    (opMap εR).comp revInv
  let εR_op : BimodHom Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) (BimodOp B) :=
    (opMap εL).comp revInv
  have hεL_op : ∀ x y : BimodOp B, εL_op.toFun (BalancedTensor.tmul x y) = εOp.toFun x • y := by
    rintro ⟨x⟩ ⟨y⟩; exact congrArg BimodOp.mk (hεR y x)
  have hεR_op : ∀ x y : BimodOp B, εR_op.toFun (BalancedTensor.tmul x y) = MulOpposite.op (εOp.toFun y) • x := by
    rintro ⟨x⟩ ⟨y⟩; exact congrArg BimodOp.mk (hεL y x)
  have hrev_lr : ∀ w : BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B), revTo.toFun (revInv.toFun w) = w := by
    intro w; induction w using balancedTensor_inductionOn with
    | tmul x y => cases x; cases y; rfl
    | add w₁ w₂ h₁ h₂ => rw [revInv.map_add', revTo.map_add', h₁, h₂]
  have hrev_rl : ∀ z : BimodOp (BalancedTensor k Γ B B), revInv.toFun (revTo.toFun z) = z := by
    rintro ⟨z⟩; induction z using balancedTensor_inductionOn with
    | tmul x y => rfl
    | add z₁ z₂ h₁ h₂ =>
      change revInv.toFun (revTo.toFun (BimodOp.mk z₁ + BimodOp.mk z₂)) = BimodOp.mk z₁ + BimodOp.mk z₂
      rw [revTo.map_add', revInv.map_add', h₁, h₂]
  have hIsoL_op : IsStablyIso k Γᵐᵒᵖ εL_op := by
    obtain ⟨g, hgl, hgr⟩ := hIsoR
    refine ⟨revTo.comp (opMap g), ?_, ?_⟩
    · change FactorsThroughProjectiveBimodule k Γᵐᵒᵖ
        (BimodHom.sub ((revTo.comp (opMap g)).comp εL_op) (BimodHom.id _))
      have heq : BimodHom.sub ((revTo.comp (opMap g)).comp εL_op) (BimodHom.id _) =
          revTo.comp ((opMap (BimodHom.sub (g.comp εR) (BimodHom.id _))).comp revInv) := by
        ext w
        have hsub : ∀ a b, revTo.toFun (a - b) = revTo.toFun a - revTo.toFun b := fun a b => by
          have := revTo.map_add' (a - b) b; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
        change revTo.toFun ⟨g.toFun (εR.toFun (revInv.toFun w).val)⟩ - w =
          revTo.toFun (⟨g.toFun (εR.toFun (revInv.toFun w).val)⟩ - revInv.toFun w)
        rw [hsub, hrev_lr]
      rw [heq]; exact factorsThroughProj_comp_left (factorsThroughProj_comp_right revInv (hOp_proj hgl)) revTo
    · change FactorsThroughProjectiveBimodule k Γᵐᵒᵖ
        (BimodHom.sub (εL_op.comp (revTo.comp (opMap g))) (BimodHom.id _))
      have heq : BimodHom.sub (εL_op.comp (revTo.comp (opMap g))) (BimodHom.id _) =
          opMap (BimodHom.sub (εR.comp g) (BimodHom.id _)) := by
        ext ⟨b⟩
        change (opMap εR).toFun (revInv.toFun (revTo.toFun ⟨g.toFun b⟩)) - ⟨b⟩ = _
        rw [hrev_rl]; rfl
      rw [heq]; exact hOp_proj hgr
  have hIsoR_op : IsStablyIso k Γᵐᵒᵖ εR_op := by
    obtain ⟨g, hgl, hgr⟩ := hIsoL
    refine ⟨revTo.comp (opMap g), ?_, ?_⟩
    · change FactorsThroughProjectiveBimodule k Γᵐᵒᵖ
        (BimodHom.sub ((revTo.comp (opMap g)).comp εR_op) (BimodHom.id _))
      have heq : BimodHom.sub ((revTo.comp (opMap g)).comp εR_op) (BimodHom.id _) =
          revTo.comp ((opMap (BimodHom.sub (g.comp εL) (BimodHom.id _))).comp revInv) := by
        ext w
        have hsub : ∀ a b, revTo.toFun (a - b) = revTo.toFun a - revTo.toFun b := fun a b => by
          have := revTo.map_add' (a - b) b; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
        change revTo.toFun ⟨g.toFun (εL.toFun (revInv.toFun w).val)⟩ - w =
          revTo.toFun (⟨g.toFun (εL.toFun (revInv.toFun w).val)⟩ - revInv.toFun w)
        rw [hsub, hrev_lr]
      rw [heq]; exact factorsThroughProj_comp_left (factorsThroughProj_comp_right revInv (hOp_proj hgl)) revTo
    · change FactorsThroughProjectiveBimodule k Γᵐᵒᵖ
        (BimodHom.sub (εR_op.comp (revTo.comp (opMap g))) (BimodHom.id _))
      have heq : BimodHom.sub (εR_op.comp (revTo.comp (opMap g))) (BimodHom.id _) =
          opMap (BimodHom.sub (εL.comp g) (BimodHom.id _)) := by
        ext ⟨b⟩
        change (opMap εL).toFun (revInv.toFun (revTo.toFun ⟨g.toFun b⟩)) - ⟨b⟩ = _
        rw [hrev_rl]; rfl
      rw [heq]; exact hOp_proj hgr
  exact ⟨εOp, εL_op, εR_op, hεL_op, hεR_op, hIsoL_op, hIsoR_op⟩

end OppositeStablyIdempotent

/-! ### 1. Characteristic `p > 0` over an algebraically closed field -/

section PositiveCharAlgClosed

/-- Parametric helper for matching `poweredTrace (wittFrobReduction p r K) D_op` with
`poweredTrace (wittReduction p r K) D` via an intertwining equivalence `e : V₁ ≃ₗ[K] V₂`. -/
private theorem poweredTrace_frob_conj_inv {p r : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] [IsAlgClosed K]
    {V₁ V₂ : Type u} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (e : V₁ ≃ₗ[K] V₂) (f₁ : V₁ →ₗ[K] V₁) (f₂ f₂_inv : V₂ →ₗ[K] V₂)
    (he : ∀ x, e (f₁ x) = f₂_inv (e x))
    (hpow : f₂ ^ (p ^ r + 1) = 1)
    (hinv : f₂_inv.comp f₂ = LinearMap.id) :
    poweredTrace (wittFrobReduction p r K) f₁ =
      poweredTrace (wittReduction p r K) f₂ := by
  have hconj : f₂_inv = (e.toLinearMap.comp f₁).comp e.symm.toLinearMap := by
    apply LinearMap.ext; intro y
    exact ((congrArg f₂_inv (e.apply_symm_apply y)).symm).trans (he (e.symm y)).symm
  have hpow_eq : f₂_inv = f₂ ^ (p ^ r) := by
    have h1 : f₂_inv * (f₂ * f₂ ^ (p ^ r)) = f₂_inv * 1 := by
      rw [← pow_succ', hpow]
    rw [← mul_assoc] at h1
    have hinv' : f₂_inv * f₂ = 1 := hinv
    rw [hinv', one_mul, mul_one] at h1
    exact h1.symm
  rw [← poweredTrace_conj (wittFrobReduction p r K) e f₁, ← hconj, hpow_eq]
  exact (poweredTrace_eq_frob_inv_of_pow_succ_eq_one (p := p) (r := r) (k := K) f₂ hpow).symm

/-- If `p^{r+1} ∣ d` in `ℤ` for every `r : ℕ` (with `p` prime), then `d = 0`. -/
private theorem int_eq_zero_of_prime_pow_dvd {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hd : ∀ r : ℕ, ((p ^ (r + 1) : ℕ) : ℤ) ∣ d) : d = 0 := by
  by_contra hne
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hne
  have hdvd : p ^ (d.natAbs + 1) ∣ d.natAbs := by
    have h := hd d.natAbs
    exact Int.natCast_dvd.mp h
  have hle : p ^ (d.natAbs + 1) ≤ d.natAbs := Nat.le_of_dvd hpos hdvd
  have hgt : d.natAbs < p ^ (d.natAbs + 1) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc d.natAbs < d.natAbs + 1 := Nat.lt_succ_self _
      _ < 2 ^ (d.natAbs + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (d.natAbs + 1) := Nat.pow_le_pow_left hp2 _
  omega

/-- Match the powered trace of `cyclicRot m` on `(BimodOp B)^{m+1}` (under `wittFrobReduction`)
with that of `cyclicRot m` on `B^{m+1}` (under `wittReduction`) when `m = p^r`. -/
private theorem poweredTrace_cyclicRot_op_eq {p r : ℕ} [Fact p.Prime] {K Γ B : Type u}
    [Field K] [CharP K p] [IsAlgClosed K]
    [Ring Γ] [Algebra K Γ] [Module.Finite K Γ]
    [AddCommGroup B] [Module K B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower K Γ B] [IsScalarTower K Γᵐᵒᵖ B]
    [Module.Finite K B] (m : ℕ) (hm : m = p ^ r) :
    poweredTrace (V := ↥(chSubCyclic K Γᵐᵒᵖ (BimodPow K Γᵐᵒᵖ (BimodOp B) (m + 1))))
        (wittFrobReduction p r K)
        ((cyclicRot (k := K) (Γ := Γᵐᵒᵖ) (B := BimodOp B) m).toLinearMap.restrict
          (fun _ h => cyclicRot_mem_chSubCyclic m h)) =
      poweredTrace (V := ↥(chSubCyclic K Γ (BimodPow K Γ B (m + 1))))
        (wittReduction p r K)
        ((cyclicRot (k := K) (Γ := Γ) (B := B) m).toLinearMap.restrict
          (fun _ h => cyclicRot_mem_chSubCyclic m h)) := by
  subst hm
  obtain ⟨eN1, heN1⟩ := op_cyclicRot_equiv (k := K) (Γ := Γ) (B := B) (p ^ r)
  let f₂ := (cyclicRot (k := K) (Γ := Γ) (B := B) (p ^ r)).toLinearMap.restrict
    (fun _ h => cyclicRot_mem_chSubCyclic (p ^ r) h)
  let f₂_inv := (cyclicRot (k := K) (Γ := Γ) (B := B) (p ^ r)).symm.toLinearMap.restrict
    (fun _ h => cyclicRot_symm_mem_chSubCyclic (p ^ r) h)
  have hf₂_pow : f₂ ^ (p ^ r + 1) = 1 := by
    have hpow_val : ∀ (t : ℕ) (φ : chSubCyclic K Γ (BimodPow K Γ B (p ^ r + 1))),
        ((f₂ ^ t) φ).1 = (((cyclicRot (k := K) (Γ := Γ) (B := B) (p ^ r)).toLinearMap ^ t) φ.1) := by
      intro t φ
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        exact congrArg (cyclicRot (p ^ r)) ih
    apply LinearMap.ext; intro φ; apply Subtype.ext
    rw [hpow_val (p ^ r + 1) φ,
      cyclicRot_pow_eq_one (k := K) (Γ := Γ) (B := B) (p ^ r)]
    rfl
  have hf₂_inv : f₂_inv.comp f₂ = LinearMap.id := by
    apply LinearMap.ext; intro φ; apply Subtype.ext
    exact (cyclicRot (p ^ r)).symm_apply_apply φ.1
  exact poweredTrace_frob_conj_inv
    (V₁ := ↥(chSubCyclic K Γᵐᵒᵖ (BimodPow K Γᵐᵒᵖ (BimodOp B) (p ^ r + 1))))
    (V₂ := ↥(chSubCyclic K Γ (BimodPow K Γ B (p ^ r + 1))))
    eN1 _ f₂ f₂_inv heN1 hf₂_pow hf₂_inv

/-- Over an algebraically closed field `K` of prime characteristic `p`, any stably idempotent
biprojective `Γ`-bimodule `B` over a split finite-dimensional `K`-algebra `Γ` satisfies
`tr(D.leftMatrix B) = tr(D.rightMatrix B)`. -/
theorem trace_leftMatrix_eq_rightMatrix_of_charP_algClosed {p : ℕ} [Fact p.Prime]
    {K Γ : Type u} [Field K] [CharP K p] [IsAlgClosed K]
    [Ring Γ] [Algebra K Γ] [Module.Finite K Γ]
    (D : SplitData K Γ) {B : Type u}
    [AddCommGroup B] [Module K B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower K Γ B] [IsScalarTower K Γᵐᵒᵖ B]
    [Module.Finite K B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor K Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso K Γ εL) (hIsoR : IsStablyIso K Γ εR) :
    Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B) := by
  obtain ⟨εOp, εL_op, εR_op, hεL_op, hεR_op, hIsoL_op, hIsoR_op⟩ :=
    bimodOp_stablyIdempotent ε εL εR hεL hεR hIsoL hIsoR
  obtain ⟨hdimB, _, _⟩ := op_chSubCyclic_equiv (k := K) (Γ := Γ) (B := B)
  have hdiff_zero : Matrix.trace (D.leftMatrix B) - Matrix.trace (D.rightMatrix B) = 0 := by
    apply int_eq_zero_of_prime_pow_dvd (p := p)
    intro r
    rw [← witt_intCast_eq_zero_iff (p := p) (r := r) (k := K)]
    have hn : 1 ≤ p ^ r := Nat.one_le_pow r p (Fact.out : p.Prime).pos
    rw [← BimodPow.trace_pow_sub_eq K Γ B D εL hIsoL hn, Int.cast_sub]
    have hL := powered_char_formula (p := p) (r := r) (wittReduction p r K) D
      ε εL εR hεL hεR hIsoL hIsoR
    have hR := powered_char_formula (p := p) (r := r) (wittFrobReduction p r K) D.op
      (B := BimodOp B) εOp εL_op εR_op hεL_op hεR_op hIsoL_op hIsoR_op
    dsimp only at hL hR
    have htr_op : Matrix.trace ((D.rightMatrix B) ^ (p ^ r)) =
        Matrix.trace ((D.op.leftMatrix (BimodOp B)) ^ (p ^ r)) := rfl
    rw [htr_op, hL, hR]
    obtain ⟨eN, _⟩ := op_cyclicRot_equiv (k := K) (Γ := Γ) (B := B) (p ^ r - 1)
    have hdimN : Module.finrank K (chSubCyclic K Γᵐᵒᵖ (BimodPow K Γᵐᵒᵖ (BimodOp B) (p ^ r - 1 + 1))) =
        Module.finrank K (chSubCyclic K Γ (BimodPow K Γ B (p ^ r - 1 + 1))) :=
      eN.finrank_eq
    have hrot_eq := poweredTrace_cyclicRot_op_eq (p := p) (r := r) (K := K) (Γ := Γ) (B := B)
      (p ^ r - 1 + 1) (Nat.sub_add_cancel hn)
    have hsub_eq : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : TruncatedWittVector p (r + 1) K},
        a₂ = a₁ → b₂ = b₁ → c₂ = c₁ → (a₁ + b₁ - c₁) - (a₂ + b₂ - c₂) = 0 := by
      rintro a b c _ _ _ rfl rfl rfl; exact sub_self _
    exact hsub_eq (congrArg Nat.cast hdimB) (congrArg Nat.cast hdimN) hrot_eq
  exact sub_eq_zero.mp hdiff_zero

end PositiveCharAlgClosed

/-! ### 2. Characteristic `p > 0` over an arbitrary field via base change to `AlgebraicClosure k` -/

section PositiveCharGeneral

/-- Composing a stably invertible bimodule map on the right with a bimodule equivalence stays
stably invertible. -/
private theorem isStablyIso_comp_bimodEquiv {k Γ X Y Z : Type u} [Field k] [Ring Γ] [Algebra k Γ]
    [AddCommGroup X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    {f : BimodHom Γ Y Z} (hf : IsStablyIso k Γ f) (e : BimodEquiv Γ X Y) :
    IsStablyIso k Γ (f.comp e.toBimodHom) := by
  obtain ⟨g, hgl, hgr⟩ := hf
  refine ⟨e.symm.toBimodHom.comp g, ?_, ?_⟩
  · have heq : BimodHom.sub ((e.symm.toBimodHom.comp g).comp (f.comp e.toBimodHom)) (BimodHom.id X) =
        e.symm.toBimodHom.comp ((BimodHom.sub (g.comp f) (BimodHom.id Y)).comp e.toBimodHom) := by
      ext x
      have hsub : ∀ a b : Y, e.symm.toFun (a - b) = e.symm.toFun a - e.symm.toFun b := fun a b => by
        have := e.symm.map_add' (a - b) b; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      change e.symm.toFun (g.toFun (f.toFun (e.toFun x))) - x =
        e.symm.toFun (g.toFun (f.toFun (e.toFun x)) - e.toFun x)
      rw [hsub]
      congr 1
      exact (e.left_inv x).symm
    change FactorsThroughProjectiveBimodule k Γ
      (BimodHom.sub ((e.symm.toBimodHom.comp g).comp (f.comp e.toBimodHom)) (BimodHom.id X))
    rw [heq]
    exact factorsThroughProj_comp_left (factorsThroughProj_comp_right e.toBimodHom hgl) e.symm.toBimodHom
  · have heq : BimodHom.sub ((f.comp e.toBimodHom).comp (e.symm.toBimodHom.comp g)) (BimodHom.id Z) =
        BimodHom.sub (f.comp g) (BimodHom.id Z) := by
      ext z
      change f.toFun (e.toFun (e.invFun (g.toFun z))) - z = f.toFun (g.toFun z) - z
      rw [e.right_inv]
    change FactorsThroughProjectiveBimodule k Γ
      (BimodHom.sub ((f.comp e.toBimodHom).comp (e.symm.toBimodHom.comp g)) (BimodHom.id Z))
    rw [heq]
    exact hgr

/-- Over any field `k` of prime characteristic `p`, any stably idempotent biprojective `Γ`-bimodule
`B` over a split finite-dimensional `k`-algebra `Γ` satisfies
`tr(D.leftMatrix B) = tr(D.rightMatrix B)`. -/
theorem trace_leftMatrix_eq_rightMatrix_of_charP {p : ℕ} [Fact p.Prime]
    {k Γ : Type u} [Field k] [CharP k p]
    [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B) := by
  let K := AlgebraicClosure k
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Module.Projective (K ⊗[k] Γ) (BimodBaseChange k K B) :=
    BimodBaseChange.leftProjective (k := k) (K := K) (Γ := Γ) (B := B)
  have : Module.Projective (K ⊗[k] Γ)ᵐᵒᵖ (BimodBaseChange k K B) :=
    BimodBaseChange.rightProjective (k := k) (K := K) (Γ := Γ) (B := B)
  let eReg := BimodBaseChange.regEquiv (k := k) (K := K) Γ
  let eTens := BimodBaseChange.balancedTensorEquiv (k := k) (K := K) (Γ := Γ) (B₁ := B) (B₂ := B)
  let εK : BimodHom (K ⊗[k] Γ) (BimodBaseChange k K B) (K ⊗[k] Γ) :=
    eReg.toBimodHom.comp (BimodBaseChange.mapHom (k := k) (K := K) ε)
  let εLK : BimodHom (K ⊗[k] Γ)
      (BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B) (BimodBaseChange k K B))
      (BimodBaseChange k K B) :=
    (BimodBaseChange.mapHom (k := k) (K := K) εL).comp eTens.symm.toBimodHom
  let εRK : BimodHom (K ⊗[k] Γ)
      (BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B) (BimodBaseChange k K B))
      (BimodBaseChange k K B) :=
    (BimodBaseChange.mapHom (k := k) (K := K) εR).comp eTens.symm.toBimodHom
  have heTens_symm_tmul : ∀ (c₁ c₂ : K) (b₁ b₂ : B),
      eTens.symm.toFun (BalancedTensor.tmul (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁))
          (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂))) =
        BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul b₁ b₂) := by
    intro c₁ c₂ b₁ b₂
    have hfwd : eTens.toFun (BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul b₁ b₂)) =
        BalancedTensor.tmul (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁))
          (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂)) := by
      rw [BimodBaseChange.balancedTensorEquiv_mk_tmul]
      have h1 : BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁) = c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁) := by
        apply BimodBaseChange.ext; change c₁ ⊗ₜ[k] b₁ = (c₁ * 1) ⊗ₜ[k] b₁; rw [mul_one]
      have h2 : BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂) = c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂) := by
        apply BimodBaseChange.ext; change c₂ ⊗ₜ[k] b₂ = (c₂ * 1) ⊗ₜ[k] b₂; rw [mul_one]
      rw [h1, h2, tmul_smul_left, tmul_smul_right, smul_smul]
    exact (congrArg eTens.symm.toFun hfwd.symm).trans (eTens.left_inv _)
  have hεLK : ∀ x y : BimodBaseChange k K B,
      εLK.toFun (BalancedTensor.tmul x y) = εK.toFun x • y := by
    rintro ⟨w₁⟩ ⟨w₂⟩
    induction w₁ using TensorProduct.inductionOn with
    | tmul c₁ b₁ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul c₂ b₂ =>
        change (BimodBaseChange.mapHom (k := k) (K := K) εL).toFun
            (eTens.symm.toFun (BalancedTensor.tmul (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁))
              (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂)))) =
          (c₁ ⊗ₜ[k] ε.toFun b₁) • BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂)
        rw [heTens_symm_tmul, BimodBaseChange.mapHom_mk_tmul, hεL]
        rfl
      | add u₁ u₂ h₁ h₂ =>
        change εLK.toFun (BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)) =
          εK.toFun _ • (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)
        rw [tmul_add_right, εLK.map_add', smul_add, h₁, h₂]
    | add v₁ v₂ h₁ h₂ =>
      change εLK.toFun (BalancedTensor.tmul (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) _) =
        εK.toFun (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) • _
      rw [tmul_add_left, εLK.map_add', εK.map_add', add_smul, h₁, h₂]
  have hεRK : ∀ x y : BimodBaseChange k K B,
      εRK.toFun (BalancedTensor.tmul x y) = MulOpposite.op (εK.toFun y) • x := by
    rintro ⟨w₁⟩ ⟨w₂⟩
    induction w₁ using TensorProduct.inductionOn with
    | tmul c₁ b₁ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul c₂ b₂ =>
        change (BimodBaseChange.mapHom (k := k) (K := K) εR).toFun
            (eTens.symm.toFun (BalancedTensor.tmul (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁))
              (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂)))) =
          MulOpposite.op (c₂ ⊗ₜ[k] ε.toFun b₂) • BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁)
        rw [heTens_symm_tmul, BimodBaseChange.mapHom_mk_tmul, hεR]
        apply BimodBaseChange.ext
        change (c₁ * c₂) ⊗ₜ[k] (MulOpposite.op (ε.toFun b₂) • b₁) =
          (c₂ * c₁) ⊗ₜ[k] (MulOpposite.op (ε.toFun b₂) • b₁)
        rw [mul_comm]
      | add u₁ u₂ h₁ h₂ =>
        change εRK.toFun (BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)) =
          MulOpposite.op (εK.toFun (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)) • _
        rw [tmul_add_right, εRK.map_add', εK.map_add', MulOpposite.op_add, add_smul, h₁, h₂]
    | add v₁ v₂ h₁ h₂ =>
      change εRK.toFun (BalancedTensor.tmul (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) _) =
        MulOpposite.op (εK.toFun _) • (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂)
      rw [tmul_add_left, εRK.map_add', smul_add, h₁, h₂]
  have hIsoLK : IsStablyIso K (K ⊗[k] Γ) εLK :=
    isStablyIso_comp_bimodEquiv (BimodBaseChange.isStablyIso_mapHom hIsoL) eTens.symm
  have hIsoRK : IsStablyIso K (K ⊗[k] Γ) εRK :=
    isStablyIso_comp_bimodEquiv (BimodBaseChange.isStablyIso_mapHom hIsoR) eTens.symm
  have hK := trace_leftMatrix_eq_rightMatrix_of_charP_algClosed (p := p) (D.baseChange K)
    εK εLK εRK hεLK hεRK hIsoLK hIsoRK
  rw [← D.leftMatrix_baseChange (K := K) (B := B), ← D.rightMatrix_baseChange (K := K) (B := B)]
  exact hK

end PositiveCharGeneral

/-! ### 3. Arbitrary characteristic & Theorem 5.1 (`Statement.BimoduleTraceTheorem`) -/

/-- **All-characteristic matrix trace equality**: over any field `k` of arbitrary characteristic,
any stably idempotent biprojective `Γ`-bimodule `B` over a split finite-dimensional `k`-algebra `Γ`
satisfies `tr(D.leftMatrix B) = tr(D.rightMatrix B)`. -/
theorem trace_leftMatrix_eq_rightMatrix {k Γ : Type u} [Field k]
    [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact trace_leftMatrix_eq_rightMatrix_of_charZero D ε εL εR hεL hεR hIsoL hIsoR
  · have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
    exact trace_leftMatrix_eq_rightMatrix_of_charP (p := p) D ε εL εR hεL hεR hIsoL hIsoR

/-- **Theorem 5.1 (All-characteristic Bimodule Trace Theorem)**, proving
`ExactCategoriesProjectiveInjective.Statement.BimoduleTraceTheorem`. -/
theorem bimoduleTraceTheorem : Statement.BimoduleTraceTheorem := by
  intro k _ Γ _ _ _ B _ _ _ _ _ _ _ _ _ _ ε hsplit hStab
  let _ := IsNoetherianRing.of_finite k Γ
  let _ := IsNoetherianRing.of_finite k Γᵐᵒᵖ
  obtain ⟨D⟩ := SplitData.ofIsSplitAlgebra hsplit
  obtain ⟨εL, εR, hεL, hεR, hIsoL, hIsoR⟩ := hStab
  have hFreeL : Module.Free ℤ (Statement.PropSplitK0 (Statement.isLeftProj Γ)) :=
    Module.Free.of_equiv D.leftProjK0Equiv.toIntLinearEquiv.symm
  have hFinL : Module.Finite ℤ (Statement.PropSplitK0 (Statement.isLeftProj Γ)) :=
    Module.Finite.equiv D.leftProjK0Equiv.toIntLinearEquiv.symm
  have hFreeR : Module.Free ℤ (Statement.PropSplitK0 (Statement.isRightProj Γ)) :=
    Module.Free.of_equiv D.op.leftProjK0Equiv.toIntLinearEquiv.symm
  have hFinR : Module.Finite ℤ (Statement.PropSplitK0 (Statement.isRightProj Γ)) :=
    Module.Finite.equiv D.op.leftProjK0Equiv.toIntLinearEquiv.symm
  refine ⟨D.rightProjEnd B, D.leftProjEnd B, hFreeR, hFinR, hFreeL, hFinL,
    D.rightProjEnd_of B, D.leftProjEnd_of B, ?_⟩
  rw [D.trace_rightProjEnd B, D.trace_leftProjEnd B]
  exact (trace_leftMatrix_eq_rightMatrix D ε εL εR hεL hεR hIsoL hIsoR).symm

end ExactCategoriesProjectiveInjective.Bimodule
