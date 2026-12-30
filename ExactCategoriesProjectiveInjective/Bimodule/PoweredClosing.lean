/-
Copyright (c) 2026 Resolving subcategory counting formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Choose.Dvd
public import ExactCategoriesProjectiveInjective.Bimodule.TensorPower

/-!
# Powered closing lemma, stable invariance, and the all-characteristic character formula

For a prime `p`, exponent `r : ℕ`, `n = p^r`, and a reduction `red : PrimePowerReduction p r O k`
to a field `k` of characteristic `p`:

1. **Powered Closing Lemma** (`poweredTrace_transferOp_eq_rotPowOp_of_factorsThroughProj`):
   if `f : B ⊗_Γ X → X ⊗_Γ B` factors through a projective bimodule, then
   `poweredTrace red (transferOp f) = poweredTrace red (rotPowOp (p^r - 1) f)` in `O`.
2. **Powered Stable Invariance** (`lambdaCh_eq_of_stablyEq`):
   on the character subspaces `chSubCyclic`, the powered trace difference
   `lambdaCh red f = poweredTrace red (T_f | Ch(X)) - poweredTrace red (R_n(f) | Ch(B^n ⊗ X))`
   depends only on the stable equivalence class of `f` modulo projective bimodules.
3. **All-characteristic Character Formula** (`powered_char_formula`):
   for a split finite-dimensional `k`-algebra `Γ` with `SplitData k Γ` and stably idempotent
   biprojective bimodule `(B, ε, εL, εR)`:
   `((Matrix.trace ((D.leftMatrix B) ^ (p^r)) : ℤ) : O) = (finrank k (Ch B) : O) + (finrank k (Ch (B^(p^r))) : O) - poweredTrace red (cyclicRot (p^r) | Ch (B^(p^r + 1)))`.
-/

@[expose] public section

open scoped TensorProduct Matrix ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod
open MulOpposite

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u

/-! ### 1. Matrix cyclic-product expansion and nested dual coordinates -/

section ClosingHelpers

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Every element of `BalancedTensor k Γ X B` is a finite sum of pure tensors. -/
theorem balancedTensor_exists_fin_sum_tmul {X B : Type u}
    [AddCommGroup X] [Module k X] [Module Γᵐᵒᵖ X]
    [AddCommGroup B] [Module k B] [Module Γ B]
    (z : BalancedTensor k Γ X B) :
    ∃ (m : ℕ) (u : Fin m → X) (v : Fin m → B),
      z = ∑ i : Fin m, BalancedTensor.tmul (u i) (v i) := by
  induction z using balancedTensor_inductionOn with
  | tmul x b =>
    exact ⟨1, fun _ => x, fun _ => b, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨m₁, u₁, v₁, rfl⟩ := h₁
    obtain ⟨m₂, u₂, v₂, rfl⟩ := h₂
    refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; simp
    · refine Finset.sum_congr rfl fun i _ => ?_; simp

/-- Factor a bimodule map `f : B ⊗ X → X ⊗ B` that factors through a projective bimodule into a
finite sum of maps through `FreeBimod k Γ` sending `1 ⊗_k 1` to pure tensors `u a ⊗ v a`. -/
theorem exists_pure_freeBimod_factorization {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f) :
    ∃ (M : ℕ) (u : Fin M → X) (v : Fin M → B)
      (α : Fin M → BimodHom Γ (BalancedTensor k Γ B X) (FreeBimod k Γ)),
      ∀ z : BalancedTensor k Γ B X,
        f.toFun z = ∑ a : Fin M,
          (freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (u a) (v a))).toFun ((α a).toFun z) := by
  obtain ⟨N, α₀, β₀, hαβ⟩ := hf
  choose k' u₀ v₀ hβ₀ using fun j : Fin N =>
    balancedTensor_exists_fin_sum_tmul (k := k) (Γ := Γ)
      (β₀.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))))
  let SigmaIdx := Σ j : Fin N, Fin (k' j)
  let M := Fintype.card SigmaIdx
  let e : SigmaIdx ≃ Fin M := Fintype.equivFin SigmaIdx
  let u : Fin M → X := fun a => u₀ (e.symm a).1 (e.symm a).2
  let v : Fin M → B := fun a => v₀ (e.symm a).1 (e.symm a).2
  let α (a : Fin M) : BimodHom Γ (BalancedTensor k Γ B X) (FreeBimod k Γ) :=
    { toFun := fun z => α₀.toFun z (e.symm a).1
      map_add' := fun z₁ z₂ => congrFun (α₀.map_add' z₁ z₂) (e.symm a).1
      map_smul_left' := fun r z => congrFun (α₀.map_smul_left' r z) (e.symm a).1
      map_smul_right' := fun r z => congrFun (α₀.map_smul_right' r z) (e.symm a).1 }
  refine ⟨M, u, v, α, fun z => ?_⟩
  rw [hαβ z]
  have hvec : α₀.toFun z = ∑ j : Fin N, Pi.single j (α₀.toFun z j) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact (Pi.single_eq_same (M := fun _ : Fin N => FreeBimod k Γ) j _).symm
    · intro j' _ hj'; exact Pi.single_eq_of_ne (M := fun _ : Fin N => FreeBimod k Γ) (Ne.symm hj') _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hβ_sum : β₀.toFun (α₀.toFun z) = ∑ j : Fin N, β₀.toFun (Pi.single j (α₀.toFun z j)) := by
    conv_lhs => rw [hvec]
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := β₀.map_add' 0 0; rw [add_zero] at h0
      exact add_left_cancel (h0.symm.trans (add_zero _).symm)
    | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, β₀.map_add', ih]
  rw [hβ_sum, ← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : ∀ w : FreeBimod k Γ,
      β₀.toFun (Pi.single j w) =
        ∑ l : Fin (k' j), (freeBimodHomOfElem (k := k) (Γ := Γ)
          (BalancedTensor.tmul (u₀ j l) (v₀ j l))).toFun w := fun ⟨w⟩ => by
    induction w using TensorProduct.inductionOn with
    | tmul a c =>
      have h1 : FreeBimod.mk (a ⊗ₜ[k] c) =
          a • (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) := by
        apply congrArg FreeBimod.mk
        change a ⊗ₜ[k] c = (a * 1) ⊗ₜ[k] (1 * c); rw [mul_one, one_mul]
      rw [h1]
      have hsing : Pi.single j (a • (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) =
          a • (MulOpposite.op c • (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) : Fin N → FreeBimod k Γ)) := by
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
      rw [hsing, β₀.map_smul_left', β₀.map_smul_right', hβ₀ j, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(freeBimodHomOfElem _).map_smul_left', (freeBimodHomOfElem _).map_smul_right']
      congr 2
      change BalancedTensor.tmul (k := k) (Γ := Γ) (u₀ j l) (v₀ j l) =
        (1 : Γ) • (MulOpposite.op (1 : Γ) • BalancedTensor.tmul (k := k) (Γ := Γ) (u₀ j l) (v₀ j l))
      rw [MulOpposite.op_one, one_smul, one_smul]
    | add w₁ w₂ hw₁ hw₂ =>
      have hw : FreeBimod.mk (w₁ + w₂) = FreeBimod.mk w₁ + FreeBimod.mk w₂ := rfl
      rw [hw]
      have hsing : Pi.single j (FreeBimod.mk w₁ + FreeBimod.mk w₂) =
          (Pi.single j (FreeBimod.mk w₁) : Fin N → FreeBimod k Γ) + Pi.single j (FreeBimod.mk w₂) := by
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
      rw [hsing, β₀.map_add', hw₁, hw₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ((freeBimodHomOfElem _).map_add' _ _).symm
  exact (hsingle (α₀.toFun z j)).trans
    (Finset.sum_congr rfl fun x _ => by
      have hx := e.symm_apply_apply ⟨j, x⟩
      dsimp only [u, v, α]
      rw [hx])

/-- Nested coordinate projection `Γ →ₗ[k] B^t` sending `γ ↦ γ • (b_{I 0} ⊗ ⋯ ⊗ b_{I (t-1)})`. -/
noncomputable def powCoordProj {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {d : ℕ} (b : Fin d → B) (t : ℕ) (I : Fin t → Fin d) :
    Γ →ₗ[k] BimodPow k Γ B t where
  toFun γ := γ • bimodPowPure t (fun s => b (I s))
  map_add' γ₁ γ₂ := add_smul γ₁ γ₂ _
  map_smul' c γ := smul_assoc c γ _

/-- One-step nested coordinate lift `W ⊗_Γ B →ₗ[Γ] Γ` given `inner : W →ₗ[Γ] Γ` and `h0 : B →ₗ[Γ] Γ`. -/
noncomputable def powCoordSectStep {W B : Type u}
    [AddCommGroup W] [Module k W] [Module Γ W] [Module Γᵐᵒᵖ W]
    [SMulCommClass Γ Γᵐᵒᵖ W] [IsScalarTower k Γ W] [IsScalarTower k Γᵐᵒᵖ W]
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    (inner : W →ₗ[Γ] Γ) (h0 : B →ₗ[Γ] Γ) :
    BalancedTensor k Γ W B →ₗ[Γ] Γ :=
  let fk : BalancedTensor k Γ W B →ₗ[k] Γ :=
    balancedLift
      { toFun := fun w =>
          { toFun := fun x => inner (MulOpposite.op (h0 x) • w)
            map_add' := fun x₁ x₂ => by rw [map_add, MulOpposite.op_add, add_smul, map_add]
            map_smul' := fun c x => by
              have hh : h0 (c • x) = c • h0 x := by
                rw [← algebraMap_smul Γ c x, map_smul, algebraMap_smul]
              change inner (MulOpposite.op (h0 (c • x)) • w) =
                c • inner (MulOpposite.op (h0 x) • w)
              rw [hh, MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ c, map_smul, algebraMap_smul] }
        map_add' := fun w₁ w₂ => LinearMap.ext fun x => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [smul_add, map_add]
        map_smul' := fun c w => LinearMap.ext fun x => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_comm (MulOpposite.op (h0 x)) c, ← algebraMap_smul Γ c,
            map_smul, algebraMap_smul] }
      (fun w r x => by
        change inner (MulOpposite.op (h0 x) • (MulOpposite.op r • w)) =
          inner (MulOpposite.op (h0 (r • x)) • w)
        rw [h0.map_smul, smul_eq_mul, MulOpposite.op_mul, mul_smul])
  { toFun := fk
    map_add' := fk.map_add
    map_smul' := fun r z => by
      induction z using balancedTensor_inductionOn with
      | tmul w x =>
        have hsmul : r • BalancedTensor.tmul (k := k) (Γ := Γ) w x =
            BalancedTensor.tmul (k := k) (Γ := Γ) (r • w) x :=
          balancedTensor_left_smul_tmul (k := k) (Γ := Γ) r w x
        rw [hsmul]
        change inner (MulOpposite.op (h0 x) • (r • w)) =
          r * inner (MulOpposite.op (h0 x) • w)
        rw [← smul_comm r (MulOpposite.op (h0 x)) w, inner.map_smul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

/-- Nested coordinate functional `B^t →ₗ[Γ] Γ` built inductively from a left dual basis `(b, h)` of `B`. -/
noncomputable def powCoordSect {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {d : ℕ} (h : Fin d → B →ₗ[Γ] Γ) :
    ∀ (t : ℕ), (Fin t → Fin d) → (BimodPow k Γ B t →ₗ[Γ] Γ)
  | 0, _ => LinearMap.id
  | t + 1, I =>
    powCoordSectStep (k := k) (powCoordSect h t (fun s => I s.castSucc)) (h (I (Fin.last t)))

theorem powCoordSect_succ_tmul {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {d : ℕ} (h : Fin d → B →ₗ[Γ] Γ) (t : ℕ) (I : Fin (t + 1) → Fin d)
    (w : BimodPow k Γ B t) (x : B) :
    powCoordSect (k := k) h (t + 1) I (BalancedTensor.tmul w x) =
      powCoordSect (k := k) h t (fun s => I s.castSucc) (MulOpposite.op (h (I (Fin.last t)) x) • w) := rfl

/-- Completeness of nested dual coordinates: `∑ I, powCoordProj b t I (powCoordSect h t I w) = w`. -/
theorem sum_powCoordProj_powCoordSect {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {d : ℕ} (b : Fin d → B) (h : Fin d → B →ₗ[Γ] Γ) (hbh : ∀ x : B, ∑ i : Fin d, h i x • b i = x) :
    ∀ (t : ℕ) (w : BimodPow k Γ B t),
      ∑ I : Fin t → Fin d, powCoordProj (k := k) b t I (powCoordSect (k := k) h t I w) = w
  | 0, r => by
    have hcard : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [hcard, Finset.sum_singleton]
    change r * (1 : Γ) = r
    exact mul_one r
  | t + 1, z => by
    induction z using balancedTensor_inductionOn with
    | tmul w x =>
      let eSnoc : (Fin t → Fin d) × Fin d ≃ (Fin (t + 1) → Fin d) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun I => (fun s => I s.castSucc, I (Fin.last t))
          left_inv := fun ⟨I₀, j⟩ => Prod.ext (funext fun s => by simp) (by simp)
          right_inv := fun I => funext fun s => by
            refine Fin.lastCases ?_ ?_ s <;> simp }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type_right]
      have hinner : ∀ j : Fin d,
          ∑ I₀ : Fin t → Fin d,
            powCoordProj (k := k) b (t + 1) (eSnoc (I₀, j))
              (powCoordSect (k := k) h (t + 1) (eSnoc (I₀, j)) (BalancedTensor.tmul w x)) =
            BalancedTensor.tmul (MulOpposite.op (h j x) • w) (b j) := fun j => by
        have hterm : ∀ I₀ : Fin t → Fin d,
            powCoordProj (k := k) b (t + 1) (eSnoc (I₀, j))
                (powCoordSect (k := k) h (t + 1) (eSnoc (I₀, j)) (BalancedTensor.tmul w x)) =
              BalancedTensor.tmul (powCoordProj (k := k) b t I₀
                (powCoordSect (k := k) h t I₀ (MulOpposite.op (h j x) • w))) (b j) := fun I₀ => by
          have h1 : (fun s : Fin t => eSnoc (I₀, j) s.castSucc) = I₀ := funext fun s => by simp [eSnoc]
          have h1' : (fun s : Fin t => b (eSnoc (I₀, j) s.castSucc)) = fun s => b (I₀ s) :=
            funext fun s => by simp [eSnoc]
          have h2 : eSnoc (I₀, j) (Fin.last t) = j := by simp [eSnoc]
          rw [powCoordSect_succ_tmul, h1, h2]
          change (powCoordSect (k := k) h t I₀ (MulOpposite.op (h j x) • w)) •
            BalancedTensor.tmul (k := k) (Γ := Γ)
              (bimodPowPure (k := k) (Γ := Γ) (B := B) t (fun s => b (eSnoc (I₀, j) s.castSucc)))
              (b (eSnoc (I₀, j) (Fin.last t))) = _
          rw [h1', h2]
          exact balancedTensor_left_smul_tmul (k := k) (Γ := Γ) _ _ _
        simp_rw [hterm]
        have hsum : ∑ I₀ : Fin t → Fin d, BalancedTensor.tmul (k := k) (Γ := Γ)
              (powCoordProj (k := k) b t I₀ (powCoordSect (k := k) h t I₀ (MulOpposite.op (h j x) • w))) (b j) =
            BalancedTensor.tmul (∑ I₀ : Fin t → Fin d,
              powCoordProj (k := k) b t I₀ (powCoordSect (k := k) h t I₀ (MulOpposite.op (h j x) • w))) (b j) := by
          classical
          induction (Finset.univ : Finset (Fin t → Fin d)) using Finset.induction_on with
          | empty => simp
          | insert I₁ S hI₁ ih => rw [Finset.sum_insert hI₁, Finset.sum_insert hI₁, tmul_add_left, ih]
        rw [hsum, sum_powCoordProj_powCoordSect b h hbh t]
      simp_rw [hinner]
      have hbal : ∀ j : Fin d,
          BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op (h j x) • w) (b j) =
            BalancedTensor.tmul w (h j x • b j) := fun j => tmul_balanced w (h j x) (b j)
      simp_rw [hbal]
      have hsum2 : ∑ j : Fin d, BalancedTensor.tmul (k := k) (Γ := Γ) w (h j x • b j) =
          BalancedTensor.tmul w (∑ j : Fin d, h j x • b j) := by
        classical
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, tmul_add_right, ih]
      rw [hsum2, hbh x]
    | add z₁ z₂ h₁ h₂ =>
      simp_rw [map_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) h₁ h₂

/-- Evaluation of `powCoordSect (t + 1) I` on `succLeftEquiv t (v ⊗ w)`:
it reads `I 0` on `v` after pushing the remaining `t` coordinates of `w` into the right of `v`! -/
theorem powCoordSect_succLeft {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    {d : ℕ} (h : Fin d → B →ₗ[Γ] Γ) :
    ∀ (t : ℕ) (I : Fin (t + 1) → Fin d) (v : B) (w : BimodPow k Γ B t),
      powCoordSect (k := k) h (t + 1) I ((BimodPow.succLeftEquiv k Γ B t).toFun (BalancedTensor.tmul v w)) =
        h (I 0) (MulOpposite.op (powCoordSect (k := k) h t (fun s => I s.succ) w) • v)
  | 0, I, v, r => by
    rw [BimodPow.succLeftEquiv_zero_tmul, powCoordSect_succ_tmul]
    change (1 : Γ) * h (I 0) (MulOpposite.op r • v) = h (I 0) (MulOpposite.op r • v)
    exact one_mul _
  | t + 1, I, v, z => by
    induction z using balancedTensor_inductionOn with
    | tmul w x =>
      rw [BimodPow.succLeftEquiv_succ_tmul, powCoordSect_succ_tmul]
      have hright : MulOpposite.op (h (I (Fin.last (t + 1))) x) •
            (BimodPow.succLeftEquiv k Γ B t).toFun (BalancedTensor.tmul v w) =
          (BimodPow.succLeftEquiv k Γ B t).toFun
            (BalancedTensor.tmul v (MulOpposite.op (h (I (Fin.last (t + 1))) x) • w)) :=
        ((BimodPow.succLeftEquiv k Γ B t).map_smul_right' _ _).symm
      rw [hright, powCoordSect_succLeft h t (fun s => I s.castSucc) v _, powCoordSect_succ_tmul,
        Fin.castSucc_zero]
      rfl
    | add z₁ z₂ h₁ h₂ =>
      rw [tmul_add_right, (BimodPow.succLeftEquiv k Γ B (t + 1)).map_add', map_add,
        map_add, MulOpposite.op_add, add_smul, map_add, h₁, h₂]

/-- Splitting a matrix power trace of a block matrix `(M (a, c))_{a, c : Fin K}` into a sum over
all index tuples `κ : ZMod n → Fin K` of `cyclicProd` of the `d × d` blocks. -/
theorem trace_pow_block_eq_sum_cyclicProd {O : Type*} [CommRing O] {K d : ℕ}
    (n : ℕ) [NeZero n] (M : Fin K → Fin K → Matrix (Fin d) (Fin d) O) :
    let e : Fin K × Fin d ≃ Fin (K * d) := finProdFinEquiv
    let fullM : Matrix (Fin (K * d)) (Fin (K * d)) O :=
      Matrix.of fun r s => M (e.symm r).1 (e.symm s).1 (e.symm r).2 (e.symm s).2
    Matrix.trace (fullM ^ n) =
      ∑ κ : ZMod n → Fin K,
        Matrix.trace (cyclicProd (fun j : ZMod n => M (κ (j + 1)) (κ j))) := by
  intro e fullM
  -- Prove for any `t : ℕ` (with `1 ≤ t`) that the `(a, c)` block of `fullM ^ t` is the sum over
  -- intermediate indices `Fin (t - 1) → Fin K` of the corresponding product of blocks!
  have hpow_block : ∀ (t : ℕ) (a c : Fin K) (i j : Fin d),
      (fullM ^ (t + 1)) (e (a, i)) (e (c, j)) =
        ∑ seq : Fin t → Fin K,
          ((List.finRange t).foldl
            (fun (acc : Matrix (Fin d) (Fin d) O) (s : Fin t) =>
              M (if hs : s.val + 1 < t then seq ⟨s.val + 1, hs⟩ else a) (seq s) * acc)
            (M (if ht : 0 < t then seq ⟨0, ht⟩ else a) c)) i j := by
    intro t
    induction t with
    | zero =>
      intro a c i j
      have hcard : (Finset.univ : Finset (Fin 0 → Fin K)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim f Fin.elim0
      rw [hcard, Finset.sum_singleton]
      simp [fullM]
    | succ t ih =>
      intro a c i j
      rw [pow_succ', Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ b : Fin K,
          ∑ l : Fin d, fullM (e (a, i)) (e (b, l)) * (fullM ^ (t + 1)) (e (b, l)) (e (c, j)) =
            ∑ seq₀ : Fin t → Fin K,
              (M a b * (List.finRange t).foldl
                (fun acc (s : Fin t) =>
                  M (if hs : s.val + 1 < t then seq₀ ⟨s.val + 1, hs⟩ else b) (seq₀ s) * acc)
                (M (if ht : 0 < t then seq₀ ⟨0, ht⟩ else b) c)) i j := fun b => by
        simp_rw [ih b c, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun seq₀ _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [fullM]
      simp_rw [hterm]
      let eSnoc : Fin K × (Fin t → Fin K) ≃ (Fin (t + 1) → Fin K) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun seq => (seq (Fin.last t), fun s => seq s.castSucc)
          left_inv := fun ⟨b, seq₀⟩ => Prod.ext (by simp) (funext fun s => by simp)
          right_inv := fun seq => funext fun s => by refine Fin.lastCases ?_ ?_ s <;> simp }
      let G : Fin K × (Fin t → Fin K) → O := fun p =>
        (M a p.1 * (List.finRange t).foldl
          (fun acc (s : Fin t) =>
            M (if hs : s.val + 1 < t then p.2 ⟨s.val + 1, hs⟩ else p.1) (p.2 s) * acc)
          (M (if ht : 0 < t then p.2 ⟨0, ht⟩ else p.1) c)) i j
      change ∑ b : Fin K, ∑ seq₀ : Fin t → Fin K, G (b, seq₀) = _
      rw [← Fintype.sum_prod_type G, ← Equiv.sum_comp eSnoc]
      refine Finset.sum_congr rfl fun ⟨b, seq₀⟩ _ => ?_
      dsimp only [G]
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have hlast : ¬ (t + 1 < t + 1) := Nat.lt_irrefl _
      simp only [eSnoc, Equiv.coe_fn_mk, Fin.val_last, hlast, ↓reduceDIte, Fin.snoc_last]
      have hinit : M (if ht : 0 < t then seq₀ ⟨0, ht⟩ else b) c =
          M (if ht : 0 < t + 1 then (Fin.snoc seq₀ b : Fin (t + 1) → Fin K) ⟨0, ht⟩ else a) c := by
        simp only [Nat.succ_pos, ↓reduceDIte]
        by_cases ht : 0 < t
        · simp only [ht, ↓reduceDIte]
          have h0 : (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) = (⟨0, ht⟩ : Fin t).castSucc := rfl
          rw [h0, Fin.snoc_castSucc]
        · have ht0 : t = 0 := by omega
          subst ht0
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          have h0 : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 := rfl
          rw [h0, Fin.snoc_last]
      rw [hinit]
      -- Compare the `foldl` steps over `s : Fin t`!
      have hfold : ∀ (l : List (Fin t)) (init : Matrix (Fin d) (Fin d) O),
          l.foldl (fun acc (s : Fin t) =>
            M (if hs : s.val + 1 < t then seq₀ ⟨s.val + 1, hs⟩ else b) (seq₀ s) * acc) init =
          l.foldl (fun acc (s : Fin t) =>
            M (if hs : s.castSucc.val + 1 < t + 1 then (Fin.snoc seq₀ b : Fin (t + 1) → Fin K) ⟨s.castSucc.val + 1, hs⟩ else a)
              ((Fin.snoc seq₀ b : Fin (t + 1) → Fin K) s.castSucc) * acc) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons s rest ihr =>
          intro init
          rw [List.foldl_cons, List.foldl_cons]
          have hlt : s.castSucc.val + 1 < t + 1 := Nat.succ_lt_succ s.isLt
          have hstep : (if hs : s.val + 1 < t then seq₀ ⟨s.val + 1, hs⟩ else b) =
              (if hs : s.castSucc.val + 1 < t + 1 then (Fin.snoc seq₀ b : Fin (t + 1) → Fin K) ⟨s.castSucc.val + 1, hs⟩ else a) := by
            simp only [hlt, ↓reduceDIte]
            by_cases hs : s.val + 1 < t
            · simp only [hs, ↓reduceDIte]
              have hcs : (⟨s.castSucc.val + 1, hlt⟩ : Fin (t + 1)) = (⟨s.val + 1, hs⟩ : Fin t).castSucc := by
                apply Fin.ext; simp
              rw [hcs, Fin.snoc_castSucc]
            · simp only [hs, ↓reduceDIte]
              have hlast' : (⟨s.castSucc.val + 1, hlt⟩ : Fin (t + 1)) = Fin.last t := by
                apply Fin.ext; simp [Fin.last]; omega
              rw [hlast', Fin.snoc_last]
          have hsnoc : (Fin.snoc seq₀ b : Fin (t + 1) → Fin K) s.castSucc = seq₀ s := by simp
          rw [hstep, hsnoc]
          exact ihr _
      exact congrFun (congrFun (congrArg (M a b * ·) (hfold (List.finRange t) _)) i) j
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  unfold Matrix.trace Matrix.diag
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [hpow_block t]
  let eTuple : Fin K × (Fin t → Fin K) ≃ (ZMod (t + 1) → Fin K) :=
    { toFun := fun ⟨a, seq⟩ j =>
        if hj : j.val = 0 then a
        else seq ⟨j.val - 1, by have := ZMod.val_lt j; omega⟩
      invFun := fun κ => (κ 0, fun s => κ ((s.val + 1 : ℕ) : ZMod (t + 1)))
      left_inv := fun ⟨a, seq⟩ => by
        apply Prod.ext
        · simp
        · funext s
          have hval : (((s.val + 1 : ℕ) : ZMod (t + 1))).val = s.val + 1 :=
            ZMod.val_natCast_of_lt (Nat.succ_lt_succ s.isLt)
          have hne : (((s.val + 1 : ℕ) : ZMod (t + 1))).val ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp only [hval]; omega)
      right_inv := fun κ => by
        funext j
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]
          have hj0 : j = 0 := by rw [← ZMod.natCast_zmod_val j, hj, Nat.cast_zero]
          rw [hj0]
        · simp only [hj, ↓reduceDIte]
          have h1 : ((j.val - 1 + 1 : ℕ) : ZMod (t + 1)) = j := by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj), ZMod.natCast_zmod_val]
          rw [h1] }
  have hswap : ∀ a : Fin K,
      (∑ i : Fin d, ∑ seq : Fin t → Fin K,
        ((List.finRange t).foldl
          (fun acc (s : Fin t) =>
            M (if hs : s.val + 1 < t then seq ⟨s.val + 1, hs⟩ else a) (seq s) * acc)
          (M (if ht : 0 < t then seq ⟨0, ht⟩ else a) a)) i i) =
      ∑ seq : Fin t → Fin K,
        Matrix.trace (cyclicProd (fun j : ZMod (t + 1) => M (eTuple (a, seq) (j + 1)) (eTuple (a, seq) j))) := fun a => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun seq _ => ?_
    unfold Matrix.trace Matrix.diag cyclicProd
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Matrix.mul_one]
    have h0 : eTuple (a, seq) 0 = a := by simp [eTuple]
    have h1 : eTuple (a, seq) 1 = if ht : 0 < t then seq ⟨0, ht⟩ else a := by
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceDIte, eTuple, Equiv.coe_fn_mk]
        have hv : (1 : ZMod (t + 1)).val = 1 := by
          have : (1 : ZMod (t + 1)) = ((1 : ℕ) : ZMod (t + 1)) := by simp
          rw [this, ZMod.val_natCast_of_lt (by omega)]
        simp [hv]
      · have ht0 : t = 0 := by omega
        subst ht0
        simp [eTuple, Subsingleton.elim (1 : ZMod 1) 0]
    rw [h0, h1]
    have hfold : ∀ (l : List (Fin t)) (init : Matrix (Fin d) (Fin d) O),
        l.foldl (fun acc (s : Fin t) =>
          M (if hs : s.val + 1 < t then seq ⟨s.val + 1, hs⟩ else a) (seq s) * acc) init =
        l.foldl (fun acc (s : Fin t) =>
          M (eTuple (a, seq) ((s.succ.val : ZMod (t + 1)) + 1))
            (eTuple (a, seq) (s.succ.val : ZMod (t + 1))) * acc) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons s rest ihr =>
        intro init
        simp only [List.foldl_cons]
        have hs1 : eTuple (a, seq) (s.succ.val : ZMod (t + 1)) = seq s := by
          simp only [eTuple, Equiv.coe_fn_mk, Fin.val_succ]
          have hv : ((s.val + 1 : ℕ) : ZMod (t + 1)).val = s.val + 1 :=
            ZMod.val_natCast_of_lt (Nat.succ_lt_succ s.isLt)
          have hne : ((s.val + 1 : ℕ) : ZMod (t + 1)).val ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp only [hv]; omega)
        have hs2 : eTuple (a, seq) ((s.succ.val : ZMod (t + 1)) + 1) =
            if hs : s.val + 1 < t then seq ⟨s.val + 1, hs⟩ else a := by
          have hcast : ((s.succ.val : ZMod (t + 1)) + 1) = ((s.val + 2 : ℕ) : ZMod (t + 1)) := by
            simp only [Fin.val_succ]; push_cast; ring
          rw [hcast]
          by_cases hs : s.val + 1 < t
          · simp only [hs, ↓reduceDIte, eTuple, Equiv.coe_fn_mk]
            have hv : ((s.val + 2 : ℕ) : ZMod (t + 1)).val = s.val + 2 :=
              ZMod.val_natCast_of_lt (by omega)
            have hne : ((s.val + 2 : ℕ) : ZMod (t + 1)).val ≠ 0 := by omega
            simp only [hne, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp only [hv]; omega)
          · simp only [hs, ↓reduceDIte, eTuple, Equiv.coe_fn_mk]
            have heq : s.val + 2 = t + 1 := by omega
            rw [heq, ZMod.natCast_self]
            simp
        rw [hs1, hs2]
        exact ihr _
    rw [hfold (List.finRange t) _]
  simp_rw [hswap]
  let G2 : Fin K × (Fin t → Fin K) → O := fun p =>
    Matrix.trace (cyclicProd (fun j : ZMod (t + 1) => M (eTuple p (j + 1)) (eTuple p j)))
  change ∑ a : Fin K, ∑ seq : Fin t → Fin K, G2 (a, seq) =
    ∑ κ : ZMod (t + 1) → Fin K, Matrix.trace (cyclicProd (fun j => M (κ (j + 1)) (κ j)))
  rw [← Fintype.sum_prod_type G2, ← Equiv.sum_comp eTuple]

/-- Expanding `cyclicProd` of finite sums over `ι` into the sum over all sequences `ZMod n → ι`. -/
theorem cyclicProd_sum {O : Type*} [CommRing O] {d n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    (F : ZMod n → ι → Matrix (Fin d) (Fin d) O) :
    cyclicProd (fun j => ∑ x : ι, F j x) =
      ∑ seq : ZMod n → ι, cyclicProd (fun j => F j (seq j)) := by
  classical
  unfold cyclicProd
  have hgen : ∀ (lst : List (Fin n)) (hl : lst.Nodup),
      lst.foldl (fun acc (i : Fin n) => (∑ x : ι, F (i.val : ZMod n) x) * acc) 1 =
        ∑ seq : (i : { j : ZMod n // j ∈ lst.map (fun i : Fin n => (i.val : ZMod n)) }) → ι,
          lst.foldl (fun acc (i : Fin n) =>
            (if hi : (i.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n))
             then F (i.val : ZMod n) (seq ⟨(i.val : ZMod n), hi⟩) else 1) * acc) 1 := by
    intro lst
    induction lst using List.reverseRecOn with
    | nil =>
      intro _
      have hcard : (Finset.univ : Finset ((i : { j : ZMod n // j ∈ ([] : List (ZMod n)) }) → ι)) =
          {fun i => False.elim (List.not_mem_nil i.2)} := by
        ext f; simp; funext i; exact False.elim (List.not_mem_nil i.2)
      rw [hcard, Finset.sum_singleton]; rfl
    | append_singleton lst a₀ ih =>
      intro hl
      have hnd : lst.Nodup := (List.nodup_append.mp hl).1
      have ha_not_lst : a₀ ∉ lst := fun hm =>
        (List.nodup_append.mp hl).2.2 a₀ hm a₀ (List.mem_singleton_self a₀) rfl
      have ha_not_map : (a₀.val : ZMod n) ∉ lst.map (fun i : Fin n => (i.val : ZMod n)) := by
        rw [List.mem_map]; rintro ⟨i, hi, hia⟩
        have hval : i = a₀ := Fin.ext (by
          have := congrArg ZMod.val hia
          rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt a₀.isLt] at this)
        exact ha_not_lst (hval ▸ hi)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      let T1 := { j : ZMod n // j ∈ lst.map (fun i : Fin n => (i.val : ZMod n)) }
      let T2 := { j : ZMod n // j ∈ (lst ++ [a₀]).map (fun i : Fin n => (i.val : ZMod n)) }
      let eExt : (ι × (T1 → ι)) ≃ (T2 → ι) :=
        { toFun := fun ⟨x, f⟩ ⟨j, hj⟩ =>
            if hj' : j ∈ lst.map (fun i : Fin n => (i.val : ZMod n)) then f ⟨j, hj'⟩ else x
          invFun := fun g => (g ⟨(a₀.val : ZMod n), by simp⟩, fun ⟨j, hj⟩ => g ⟨j, by simp [hj]⟩)
          left_inv := fun ⟨x, f⟩ => Prod.ext (by simp [ha_not_map]) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun g => funext fun ⟨j, hj⟩ => by
            by_cases hj' : j ∈ lst.map (fun i : Fin n => (i.val : ZMod n))
            · simp [hj']
            · simp only [hj', ↓reduceDIte]
              have hja : j = (a₀.val : ZMod n) := by
                rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hj
                exact hj.resolve_left hj'
              congr 1; exact Subtype.ext hja.symm }
      let Gext : ι × (T1 → ι) → Matrix (Fin d) (Fin d) O := fun p =>
        F (a₀.val : ZMod n) p.1 *
          lst.foldl (fun acc (i : Fin n) =>
            (if hi : (i.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n))
             then F (i.val : ZMod n) (p.2 ⟨(i.val : ZMod n), hi⟩) else 1) * acc) 1
      change ∑ x : ι, ∑ f : T1 → ι, Gext (x, f) = _
      rw [← Fintype.sum_prod_type Gext, ← Equiv.sum_comp eExt]
      refine Finset.sum_congr rfl fun ⟨x, f⟩ _ => ?_
      dsimp only [Gext]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ha_mem : (a₀.val : ZMod n) ∈ (lst ++ [a₀]).map (fun i : Fin n => (i.val : ZMod n)) := by simp
      simp only [ha_mem, ↓reduceDIte, eExt, Equiv.coe_fn_mk, ha_not_map]
      congr 1
      have hfold : ∀ (l' : List (Fin n)) (hl' : ∀ i ∈ l', (i.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n)))
          (init : Matrix (Fin d) (Fin d) O),
          l'.foldl (fun acc (i : Fin n) =>
            (if hi : (i.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n))
             then F (i.val : ZMod n) (f ⟨(i.val : ZMod n), hi⟩) else 1) * acc) init =
          l'.foldl (fun acc (i : Fin n) =>
            (if hi : (i.val : ZMod n) ∈ (lst ++ [a₀]).map (fun j : Fin n => (j.val : ZMod n))
             then F (i.val : ZMod n) (if hj' : (i.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n))
               then f ⟨(i.val : ZMod n), hj'⟩ else x) else 1) * acc) init := by
        intro l'
        induction l' with
        | nil => intro _ _; rfl
        | cons i₀ rest ihr =>
          intro hl' init
          have hi₀ : (i₀.val : ZMod n) ∈ lst.map (fun j : Fin n => (j.val : ZMod n)) :=
            hl' i₀ List.mem_cons_self
          have hi₀' : (i₀.val : ZMod n) ∈ (lst ++ [a₀]).map (fun j : Fin n => (j.val : ZMod n)) := by
            simp [hi₀]
          simp only [List.foldl_cons, hi₀, hi₀', ↓reduceDIte]
          exact ihr (fun i hi => hl' i (List.mem_cons_of_mem i₀ hi)) _
      exact hfold lst (fun i hi => List.mem_map_of_mem hi) 1
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  have hall : ∀ j : ZMod n, j ∈ (List.finRange n).map (fun i : Fin n => (i.val : ZMod n)) := fun j =>
    List.mem_map.mpr ⟨⟨j.val, ZMod.val_lt j⟩, List.mem_finRange _, ZMod.natCast_zmod_val j⟩
  let eAll : (ZMod n → ι) ≃ ({ j : ZMod n // j ∈ (List.finRange n).map (fun i : Fin n => (i.val : ZMod n)) } → ι) :=
    { toFun := fun f j => f j.1, invFun := fun g j => g ⟨j, hall j⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eAll]
  refine Finset.sum_congr rfl fun seq _ => ?_
  simp only [hall, ↓reduceDIte, eAll, Equiv.coe_fn_mk]

/-- Cyclic shift of a `cyclicProd` of two-factor products `A j * B j` equals `B (j + 1) * A j`
under matrix trace! -/
theorem trace_cyclicProd_mul_regroup {O : Type*} [CommRing O] {d n : ℕ} (hn : 0 < n)
    (A B : ZMod n → Matrix (Fin d) (Fin d) O) :
    Matrix.trace (cyclicProd (fun j => A j * B j)) =
      Matrix.trace (cyclicProd (fun j => B (j + 1) * A j)) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    have hmap_id : (List.finRange (m + 1)).map (Fin.castLE le_rfl) = List.finRange (m + 1) := by
      simp
    have hM : ∃ M : Matrix (Fin d) (Fin d) O,
        cyclicProd (fun j : ZMod (m + 1) => A j * B j) = M * B 0 ∧
        cyclicProd (fun j : ZMod (m + 1) => B (j + 1) * A j) = B 0 * M := by
      have hpart : ∀ (t : ℕ) (ht : t ≤ m),
          ∃ M : Matrix (Fin d) (Fin d) O,
            ((List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ ht))).foldl
                (fun acc (i : Fin (m + 1)) => (A (i.val : ZMod (m + 1)) * B (i.val : ZMod (m + 1))) * acc) 1 =
              M * B 0 ∧
            B ((t + 1 : ℕ) : ZMod (m + 1)) * M =
              ((List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ ht))).foldl
                (fun acc (i : Fin (m + 1)) => (B ((i.val : ZMod (m + 1)) + 1) * A (i.val : ZMod (m + 1))) * acc) 1 := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨A 0, ?_, ?_⟩
          · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
              List.foldl_cons, List.foldl_nil, Fin.val_castLE, Fin.val_zero, Nat.cast_zero,
              Matrix.mul_one]
          · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
              List.foldl_cons, List.foldl_nil, Fin.val_castLE, Fin.val_zero, Nat.cast_zero,
              zero_add, Nat.cast_one, Matrix.mul_one]
        | succ t ih =>
          intro ht
          obtain ⟨M₀, hM₁, hM₂⟩ := ih (Nat.le_of_succ_le ht)
          refine ⟨A ((t + 1 : ℕ) : ZMod (m + 1)) * (B ((t + 1 : ℕ) : ZMod (m + 1)) * M₀), ?_, ?_⟩
          · rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_map]
            have hm1 : (List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ ht) ∘ Fin.castSucc) =
                (List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ (Nat.le_of_succ_le ht))) := rfl
            rw [hm1, hM₁]
            simp only [Fin.val_castLE, Fin.val_last, Matrix.mul_assoc]
          · rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_map]
            have hm1 : (List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ ht) ∘ Fin.castSucc) =
                (List.finRange (t + 1)).map (Fin.castLE (Nat.succ_le_succ (Nat.le_of_succ_le ht))) := rfl
            rw [hm1, ← hM₂]
            have hcast : ((t + 2 : ℕ) : ZMod (m + 1)) = ((t + 1 : ℕ) : ZMod (m + 1)) + 1 := by
              push_cast; ring
            simp only [Fin.val_castLE, Fin.val_last, hcast, Matrix.mul_assoc]
      obtain ⟨M, h1, h2⟩ := hpart m le_rfl
      rw [hmap_id] at h1 h2
      rw [ZMod.natCast_self] at h2
      exact ⟨M, h1, h2.symm⟩
    obtain ⟨M, h1, h2⟩ := hM
    rw [h1, h2, Matrix.trace_mul_comm]

end ClosingHelpers

/-! ### 2. The Powered Closing Lemma -/

section PoweredClosingLemma

variable {p r : ℕ} [Fact p.Prime] {O k : Type u} [CommRing O] [Field k]
variable {Γ : Type u} [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]

instance instCyclicFormsAddCommGroup {M : Type u} [AddCommGroup M] [Module k M]
    [Module Γ M] [Module Γᵐᵒᵖ M] : AddCommGroup ↥(CyclicForms k Γ M) :=
  (CyclicForms k Γ M).addCommGroup

instance instCyclicFormsFree {M : Type u} [AddCommGroup M] [Module k M]
    [Module Γ M] [Module Γᵐᵒᵖ M] : Module.Free k ↥(CyclicForms k Γ M) :=
  @Module.Free.of_divisionRing k ↥(CyclicForms k Γ M) _ (CyclicForms k Γ M).addCommGroup
    (CyclicForms k Γ M).module

instance instChSubCyclicAddCommGroup {M : Type u}
    [AddCommGroup M] [Module k M] [Module Γ M] [Module Γᵐᵒᵖ M]
    [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M] [IsScalarTower k Γᵐᵒᵖ M] :
    AddCommGroup ↥(chSubCyclic k Γ M) :=
  @Submodule.addCommGroup k ↥(CyclicForms k Γ M) _ (CyclicForms k Γ M).addCommGroup
    (CyclicForms k Γ M).module (chSubCyclic k Γ M)

instance instChSubCyclicFree {M : Type u} [AddCommGroup M] [Module k M]
    [Module Γ M] [Module Γᵐᵒᵖ M]
    [SMulCommClass Γ Γᵐᵒᵖ M] [IsScalarTower k Γ M] [IsScalarTower k Γᵐᵒᵖ M] :
    Module.Free k ↥(chSubCyclic k Γ M) :=
  @Module.Free.of_divisionRing k ↥(chSubCyclic k Γ M) _
    (instChSubCyclicAddCommGroup (k := k) (Γ := Γ) (M := M)) (chSubCyclic k Γ M).module

omit [Module.Finite k Γ] in
private theorem bimodTensorMap_id_id {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] :
    bimodTensorMap (k := k) (BimodHom.id X) (BimodHom.id Y) =
      BimodHom.id (BalancedTensor k Γ X Y) := by
  ext z; induction z using balancedTensor_inductionOn with
  | tmul x y => rfl
  | add z₁ z₂ h₁ h₂ =>
    change (bimodTensorMap (k := k) (BimodHom.id X) (BimodHom.id Y)).toFun (z₁ + z₂) = z₁ + z₂
    rw [(bimodTensorMap (k := k) (BimodHom.id X) (BimodHom.id Y)).map_add', h₁, h₂]; rfl

private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- Recursive scalar coefficients appearing in the coordinate expansion of `AR` on `B^{m'+1}`. -/
private def cVal {Γ B : Type u} [Ring Γ] [AddCommGroup B] [Module Γ B] [Module Γᵐᵒᵖ B]
    {M L d : ℕ} (b : Fin d → B) (h : Fin d → B →ₗ[Γ] Γ)
    (hMap : Fin M → Fin M → Fin L → B →ₗ[Γ] Γ) :
    ∀ (t : ℕ), Fin M → Fin M → Fin L → (Fin (t + 1) → Fin d) → (Fin t → Fin d) → Γ
  | 0, a, c, l, cur, _ => hMap a c l (b (cur 0))
  | t + 1, a, c, l, cur, nxt =>
    h (nxt 0) (MulOpposite.op (cVal b h hMap t a c l (fun s => cur s.succ) (fun s => nxt s.succ)) • b (cur 0))

set_option maxHeartbeats 800000 in
/-- **Powered Closing Lemma**: if `f : B ⊗_Γ X → X ⊗_Γ B` factors through a projective bimodule,
then for every `red : PrimePowerReduction p r O k` (`n = p^r`),
`poweredTrace red (transferOp f) = poweredTrace red (rotPowOp (p^r - 1) f)` in `O`. -/
theorem poweredTrace_transferOp_eq_rotPowOp_of_factorsThroughProj
    (red : PrimePowerReduction p r O k)
    {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f) :
    poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp f) =
      poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X)))
        red (rotPowOp (p ^ r - 1) f) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hr : r = 0
  · -- Base case `r = 0`: `n = 1`, `red` is injective, reduce to `deltaCh_factorsThroughProj`!
    subst hr
    apply red.injective_of_r_zero
    rw [red.map_poweredTrace_r_zero, red.map_poweredTrace_r_zero]
    -- At `r = 0`, `p^0 - 1 = 0`, so `rotPowOp 0 f` is conjugate to `rotOp f`!
    let eX : BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ B 1) X) (BalancedTensor k Γ B X) :=
      bimodTensorEquiv (BimodPow.powOneEquiv k Γ B) (BimodEquiv.refl X)
    let eH : CyclicForms k Γ (BalancedTensor k Γ B X) ≃ₗ[k]
        CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B 1) X) :=
      LinearEquiv.ofLinearMap
        (CyclicForms.pullback eX.toBimodHom)
        (CyclicForms.pullback eX.symm.toBimodHom)
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun z => congrArg φ.1 (eX.left_inv z)))
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => congrArg φ.1 (eX.right_inv w)))
    have hconj : (rotPowOp 0 f) = (eH.toLinearMap.comp (rotOp f)).comp eH.symm.toLinearMap := by
      have h := rotPowOp_zero_conj_rotOp (k := k) (Γ := Γ) f
      apply LinearMap.ext; intro φ
      have h1 := LinearMap.congr_fun h (eH.symm φ)
      change (rotPowOp 0 f) (eH (eH.symm φ)) = eH ((rotOp f) (eH.symm φ)) at h1
      rwa [eH.apply_symm_apply] at h1
    have htr_rot : LinearMap.trace k (CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B 1) X))
          (rotPowOp 0 f) =
        LinearMap.trace k (CyclicForms k Γ (BalancedTensor k Γ B X)) (rotOp f) := by
      rw [hconj]
      let b1 := Module.finBasis k (CyclicForms k Γ (BalancedTensor k Γ B X))
      let b2 := b1.map eH
      rw [LinearMap.trace_eq_matrix_trace k b2, LinearMap.trace_eq_matrix_trace k b1]
      congr 1; ext i j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      simp [b2, LinearMap.comp_apply]
    change LinearMap.trace k _ (transferOp f) =
      LinearMap.trace k _ (rotPowOp 0 f)
    rw [htr_rot]
    -- Both `transferOp f` and `rotOp f` map ALL of `CyclicForms` into `chSubCyclic`!
    have htr_sub : ∀ {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
        (S : Submodule k V) (T : V →ₗ[k] V) (hT : ∀ x, T x ∈ S),
        LinearMap.trace k V T = LinearMap.trace k S (T.restrict fun x _ => hT x) := by
      intro V _ _ _ S T hT
      have : Module.Free k V := Module.Free.of_divisionRing k V
      have : Module.Free k ↥S := Module.Free.of_divisionRing k ↥S
      obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
      have : Module.Free k ↥S' := Module.Free.of_divisionRing k ↥S'
      let eP : (S × S') ≃ₗ[k] V := Submodule.prodEquivOfIsCompl S S' hS'
      let b1 := Module.finBasis k S
      let b2 := Module.finBasis k S'
      let b := (b1.prod b2).map eP
      rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b1]
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_sum_type]
      have h2 : ∑ j : Fin (Module.finrank k S'), LinearMap.toMatrix b b T (Sum.inr j) (Sum.inr j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [LinearMap.toMatrix_apply]
        have hbj : b (Sum.inr j) = (b2 j : V) := by
          have he : ∀ (a : S) (c : S'), eP (a, c) = (a : V) + (c : V) := fun _ _ => rfl
          simp [b, he]
        rw [hbj]
        have hmem : T (b2 j : V) ∈ S := hT _
        have hrepr : eP.symm (T (b2 j : V)) = (⟨T (b2 j : V), hmem⟩, 0) := by
          apply eP.injective; rw [eP.apply_symm_apply]; change T (b2 j : V) = T (b2 j : V) + 0; simp
        simp [b, Module.Basis.map_repr, hrepr]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (b1 i : V) := by
        have he : ∀ (a : S) (c : S'), eP (a, c) = (a : V) + (c : V) := fun _ _ => rfl
        simp [b, he]
      rw [hbi]
      have hrepr : eP.symm (T (b1 i : V)) = (⟨T (b1 i : V), hT _⟩, 0) := by
        apply eP.injective; rw [eP.apply_symm_apply]; change T (b1 i : V) = T (b1 i : V) + 0; simp
      simp [b, Module.Basis.map_repr, hrepr]
      rfl
    rw [htr_sub (V := ↥(CyclicForms k Γ X)) (chSubCyclic k Γ X) (transferOp f)
        (transferOp_factorsThroughProj_mem_chSubCyclic hf),
      htr_sub (V := ↥(CyclicForms k Γ (BalancedTensor k Γ B X))) (chSubCyclic k Γ (BalancedTensor k Γ B X))
        (rotOp f) (rotOp_factorsThroughProj_mem_chSubCyclic hf)]
    exact sub_eq_zero.mp (deltaCh_factorsThroughProj hf)
  · -- Positive exponent case `r ≥ 1`, so `n = p^r ≥ 2`, `m = n - 1 = m' + 1 ≥ 1`!
    let n := p ^ r
    have hn_ge2 : 2 ≤ n := by
      have hp2 : 2 ≤ p := hp.two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hr)
    have : NeZero n := ⟨by omega⟩
    let m := n - 1
    let m' := m - 1
    have hm_succ : m' + 1 = m := by omega
    have hn_succ : m + 1 = n := by omega
    -- Extract finite pure-tensor factorization of `f` and bases of `Γ` and left dual basis of `B`.
    obtain ⟨M, u, v, α, hf_eq⟩ := exists_pure_freeBimod_factorization (k := k) (Γ := Γ) hf
    have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
    obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
    let eΓ := Module.finBasis k Γ
    let L := Module.finrank k Γ
    let eΓ' := eΓ.dualBasis
    -- Projection `projL l : (Γ ⊗_k Γ) →ₗ[k] Γ` sending `a ⊗_k c ↦ (eΓ' l c) • a`.
    let projL (l : Fin L) : (Γ ⊗[k] Γ) →ₗ[k] Γ :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun c => (eΓ' l c) • a
              map_add' := fun c₁ c₂ => by rw [map_add, add_smul]
              map_smul' := fun s c => by rw [map_smul, smul_assoc]; rfl }
          map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; exact smul_add _ a₁ a₂
          map_smul' := fun s a => LinearMap.ext fun c => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; exact smul_comm _ s a }
    have hdecomp_ΓΓ : ∀ z : Γ ⊗[k] Γ, z = ∑ l : Fin L, projL l z ⊗ₜ[k] eΓ l := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        have hc : c = ∑ l : Fin L, (eΓ' l c) • eΓ l := by simp [eΓ']
        conv_lhs => rw [hc]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl
      | add z₁ z₂ h₁ h₂ =>
        conv_lhs => rw [h₁, h₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by rw [map_add, TensorProduct.add_tmul]
    have hprojL_mulLeft : ∀ (l : Fin L) (r₀ : Γ) (z : Γ ⊗[k] Γ),
        projL l (TensorProduct.map (LinearMap.mulLeft k r₀) LinearMap.id z) = r₀ * projL l z := fun l r₀ z => by
      induction z using TensorProduct.inductionOn with
      | tmul a c => change (eΓ' l c) • (r₀ * a) = r₀ * ((eΓ' l c) • a); exact (mul_smul_comm _ r₀ a).symm
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, mul_add, h₁, h₂]
    have hprojL_mulRight : ∀ (l' : Fin L) (r₀ : Γ) (z : Γ ⊗[k] Γ),
        projL l' (TensorProduct.map LinearMap.id (LinearMap.mulRight k r₀) z) =
          ∑ l : Fin L, (eΓ' l' (eΓ l * r₀)) • projL l z := fun l' r₀ z => by
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        have hc : c = ∑ l : Fin L, (eΓ' l c) • eΓ l := by simp [eΓ']
        change (eΓ' l' (c * r₀)) • a = ∑ l : Fin L, (eΓ' l' (eΓ l * r₀)) • ((eΓ' l c) • a)
        conv_lhs => rw [hc, Finset.sum_mul]
        simp_rw [smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]
      | add z₁ z₂ h₁ h₂ =>
        simp_rw [map_add, smul_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) h₁ h₂
    -- Left `Γ`-linear maps `hMap a c l : B →ₗ[Γ] Γ` reading `α a (w ⊗ u c) = ∑ l, hMap a c l w ⊗_k eΓ l`.
    let hMap (a c : Fin M) (l : Fin L) : B →ₗ[Γ] Γ :=
      { toFun := fun w => projL l ((α a).toFun (BalancedTensor.tmul w (u c))).val
        map_add' := fun w₁ w₂ => by rw [tmul_add_left, (α a).map_add']; exact map_add (projL l) _ _
        map_smul' := fun r₀ w => by
          change projL l ((α a).toFun (r₀ • BalancedTensor.tmul w (u c))).val = _
          rw [(α a).map_smul_left']
          exact hprojL_mulLeft l r₀ _ }
    -- Step A: Factor `transferOp f = Q_T ∘ P_T` through `Fin M → (Γ →ₗ[k] k)` and dualize to `A_T`.
    let PT : CyclicForms k Γ X →ₗ[k] (Fin M → (Γ →ₗ[k] k)) :=
      { toFun := fun φ c =>
          { toFun := fun γ => φ.1 (γ • u c)
            map_add' := fun γ₁ γ₂ => by rw [add_smul, map_add]
            map_smul' := fun s γ => by rw [smul_assoc, map_smul]; rfl }
        map_add' := fun φ₁ φ₂ => funext fun c => LinearMap.ext fun γ => rfl
        map_smul' := fun s φ => funext fun c => LinearMap.ext fun γ => rfl }
    let QT : (Fin M → (Γ →ₗ[k] k)) →ₗ[k] CyclicForms k Γ X :=
      { toFun := fun ψ =>
          ⟨{ toFun := fun x => ∑ a : Fin M, ∑ l : Fin L,
                ψ a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) x)).val)
             map_add' := fun x₁ x₂ => by
               simp_rw [tmul_add_right, (α _).map_add']
               have hadd : ∀ (a : Fin M) (l : Fin L) (z₁ z₂ : FreeBimod k Γ),
                   ψ a (projL l (z₁ + z₂).val) = ψ a (projL l z₁.val) + ψ a (projL l z₂.val) :=
                 fun a l z₁ z₂ => by rw [← map_add (ψ a), ← map_add (projL l)]; rfl
               simp_rw [hadd, Finset.sum_add_distrib]
             map_smul' := fun s x => by
               simp_rw [tmul_smul_right]
               have hsm : ∀ (a : Fin M) (l : Fin L) (z : BalancedTensor k Γ B X),
                   ψ a (projL l ((α a).toFun (s • z)).val) = s * ψ a (projL l ((α a).toFun z).val) :=
                 fun a l z => by
                   have h1 := (α a).map_smul_left' (algebraMap k Γ s) z
                   rw [algebraMap_smul, algebraMap_smul] at h1
                   rw [h1]
                   have h2 : (s • (α a).toFun z).val = s • ((α a).toFun z).val := rfl
                   rw [h2, map_smul, map_smul, smul_eq_mul]
               simp_rw [hsm, ← Finset.mul_sum]; rfl },
           fun r₀ x => by
            change ∑ a : Fin M, ∑ l : Fin L,
                ψ a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) (r₀ • x))).val) =
              ∑ a : Fin M, ∑ l : Fin L,
                ψ a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) (MulOpposite.op r₀ • x))).val)
            refine Finset.sum_congr rfl fun a _ => ?_
            have h1 : ∀ l' : Fin L,
                ψ a (projL l' ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) (MulOpposite.op r₀ • x))).val) =
                  ∑ l : Fin L, (eΓ' l' (eΓ l * r₀)) *
                    ψ a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) x)).val) := fun l' => by
              have hright : (α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) (MulOpposite.op r₀ • x)) =
                  MulOpposite.op r₀ • (α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) x) := by
                rw [← balancedTensor_right_smul_tmul (k := k) (Γ := Γ) (MulOpposite.op r₀) _ x]
                exact (α a).map_smul_right' (MulOpposite.op r₀) _
              rw [hright]
              change ψ a (projL l' (TensorProduct.map LinearMap.id (LinearMap.mulRight k r₀) _)) = _
              rw [hprojL_mulRight, map_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
            have hRHS : ∑ l' : Fin L, ψ a (projL l' ((α a).toFun
                  (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) (MulOpposite.op r₀ • x))).val) =
                ∑ l : Fin L, ψ a (projL l ((α a).toFun
                  (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) (r₀ • x))).val) := by
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              have hlin : (∑ l' : Fin L, (eΓ' l' (eΓ l * r₀)) *
                    ψ a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l') • v a) x)).val)) =
                  ψ a (projL l ((α a).toFun (BalancedTensor.tmul
                    (MulOpposite.op (∑ l' : Fin L, (eΓ' l' (eΓ l * r₀)) • eΓ l') • v a) x)).val) := by
                have hsum_op : MulOpposite.op (∑ l' : Fin L, (eΓ' l' (eΓ l * r₀)) • eΓ l') • v a =
                    ∑ l' : Fin L, (eΓ' l' (eΓ l * r₀)) • (MulOpposite.op (eΓ l') • v a) := by
                  classical
                  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
                  | empty => simp
                  | insert l₀ S hl₀ ih =>
                    rw [Finset.sum_insert hl₀, Finset.sum_insert hl₀, MulOpposite.op_add, add_smul,
                      MulOpposite.op_smul, smul_assoc, ih]
                rw [hsum_op]
                classical
                induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty, tmul_zero_left]
                  have h0 := (α a).map_add' 0 0; rw [add_zero] at h0
                  have h0' : (α a).toFun 0 = 0 := add_left_cancel (h0.symm.trans (add_zero _).symm)
                  rw [h0']; change 0 = ψ a (projL l 0); rw [map_zero, map_zero]
                | insert l₀ S hl₀ ih =>
                  rw [Finset.sum_insert hl₀, Finset.sum_insert hl₀, tmul_add_left, (α a).map_add',
                    tmul_smul_left]
                  have hsm : (α a).toFun ((eΓ' l₀ (eΓ l * r₀)) • BalancedTensor.tmul (MulOpposite.op (eΓ l₀) • v a) x) =
                      (eΓ' l₀ (eΓ l * r₀)) • (α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l₀) • v a) x) := by
                    have h := (α a).map_smul_left' (algebraMap k Γ (eΓ' l₀ (eΓ l * r₀)))
                      (BalancedTensor.tmul (MulOpposite.op (eΓ l₀) • v a) x)
                    rwa [algebraMap_smul, algebraMap_smul] at h
                  rw [hsm]
                  have hadd_val : ∀ z₁ z₂ : FreeBimod k Γ,
                      ψ a (projL l (z₁ + z₂).val) = ψ a (projL l z₁.val) + ψ a (projL l z₂.val) :=
                    fun z₁ z₂ => by rw [← map_add (ψ a), ← map_add (projL l)]; rfl
                  rw [hadd_val, ih]
                  congr 1
                  have hsm_val : ((eΓ' l₀ (eΓ l * r₀)) • (α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l₀) • v a) x)).val =
                      (eΓ' l₀ (eΓ l * r₀)) • ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l₀) • v a) x)).val := rfl
                  rw [hsm_val, map_smul, map_smul, smul_eq_mul]
              rw [hlin]
              have hrepr : ∑ l' : Fin L, (eΓ' l' (eΓ l * r₀)) • eΓ l' = eΓ l * r₀ := by
                simp [eΓ']
              rw [hrepr, MulOpposite.op_mul, mul_smul, tmul_balanced]
            exact hRHS.symm⟩
        map_add' := fun ψ₁ ψ₂ => Subtype.ext (LinearMap.ext fun x => by
          change ∑ a, ∑ l, (ψ₁ a + ψ₂ a) _ = (∑ a, ∑ l, ψ₁ a _) + ∑ a, ∑ l, ψ₂ a _
          simp_rw [LinearMap.add_apply, Finset.sum_add_distrib])
        map_smul' := fun s ψ => Subtype.ext (LinearMap.ext fun x => by
          change ∑ a, ∑ l, (s • ψ a) _ = s * ∑ a, ∑ l, ψ a _
          simp_rw [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]) }
    have hT_fac : transferOp f = QT.comp PT := by
      rw [transferOp_eq_transferWithBasis b h hbh]
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x
      change ∑ i : Fin d, evalDual (h i) φ (f.toFun (BalancedTensor.tmul (b i) x)) =
        ∑ a : Fin M, ∑ l : Fin L, φ.1 ((projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) x)).val) • u a)
      simp_rw [hf_eq, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ i : Fin d,
          evalDual (h i) φ ((freeBimodHomOfElem (k := k) (Γ := Γ)
              (BalancedTensor.tmul (u a) (v a))).toFun ((α a).toFun (BalancedTensor.tmul (b i) x))) =
            ∑ l : Fin L, φ.1 ((h i (MulOpposite.op (eΓ l) • v a) *
              projL l ((α a).toFun (BalancedTensor.tmul (b i) x)).val) • u a) := fun i => by
        have hdec : (α a).toFun (BalancedTensor.tmul (b i) x) =
            FreeBimod.mk (∑ l : Fin L, projL l ((α a).toFun (BalancedTensor.tmul (b i) x)).val ⊗ₜ[k] eΓ l) := by
          cases hα : (α a).toFun (BalancedTensor.tmul (b i) x) with
          | mk z => exact congrArg FreeBimod.mk (hdecomp_ΓΓ z)
        conv_lhs => rw [hdec]
        have hsum_free : ∀ (S : Finset (Fin L)) (g : Fin L → Γ ⊗[k] Γ),
            evalDual (h i) φ ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (u a) (v a))).toFun
              (FreeBimod.mk (∑ l ∈ S, g l))) =
            ∑ l ∈ S, evalDual (h i) φ ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (u a) (v a))).toFun
              (FreeBimod.mk (g l))) := fun S g => by
          classical
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            change evalDual (h i) φ ((freeBimodHomOfElem (k := k) (Γ := Γ)
              (BalancedTensor.tmul (k := k) (Γ := Γ) (u a) (v a))).toFun 0) = 0
            have h0 := (freeBimodHomOfElem (k := k) (Γ := Γ)
              (BalancedTensor.tmul (k := k) (Γ := Γ) (u a) (v a))).map_add' 0 0
            rw [add_zero] at h0
            have h0' : (freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (u a) (v a))).toFun 0 = 0 :=
              add_left_cancel (h0.symm.trans (add_zero _).symm)
            rw [h0', map_zero]
          | insert l₀ S hl₀ ih =>
            rw [Finset.sum_insert hl₀, Finset.sum_insert hl₀]
            have hadd : FreeBimod.mk (g l₀ + ∑ l ∈ S, g l) = FreeBimod.mk (g l₀) + FreeBimod.mk (∑ l ∈ S, g l) := rfl
            rw [hadd, (freeBimodHomOfElem _).map_add', map_add, ih]
        rw [hsum_free]
        refine Finset.sum_congr rfl fun l _ => ?_
        change evalDual (h i) φ (BalancedTensor.tmul
            (projL l ((α a).toFun (BalancedTensor.tmul (b i) x)).val • u a) (MulOpposite.op (eΓ l) • v a)) = _
        rw [evalDual_tmul, smul_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← map_sum, ← Finset.sum_smul]
      congr 2
      have hleft_sum : ∑ i : Fin d, h i (MulOpposite.op (eΓ l) • v a) *
            projL l ((α a).toFun (BalancedTensor.tmul (b i) x)).val =
          projL l ((α a).toFun (BalancedTensor.tmul (∑ i : Fin d, h i (MulOpposite.op (eΓ l) • v a) • b i) x)).val := by
        have hstep : ∀ i : Fin d, h i (MulOpposite.op (eΓ l) • v a) *
              projL l ((α a).toFun (BalancedTensor.tmul (b i) x)).val =
            projL l ((α a).toFun (BalancedTensor.tmul (h i (MulOpposite.op (eΓ l) • v a) • b i) x)).val := fun i => by
          rw [← hprojL_mulLeft]
          change projL l (h i (MulOpposite.op (eΓ l) • v a) • (α a).toFun (BalancedTensor.tmul (b i) x)).val = _
          rw [← (α a).map_smul_left']; rfl
        simp_rw [hstep]
        classical
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, tmul_zero_left]
          have h0 := (α a).map_add' 0 0; rw [add_zero] at h0
          have h0' : (α a).toFun 0 = 0 := add_left_cancel (h0.symm.trans (add_zero _).symm)
          rw [h0']; change 0 = projL l 0; rw [map_zero]
        | insert i₀ S hi₀ ih =>
          rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, tmul_add_left, (α a).map_add']
          have hadd : ∀ z₁ z₂ : FreeBimod k Γ, projL l (z₁ + z₂).val = projL l z₁.val + projL l z₂.val :=
            fun z₁ z₂ => (map_add (projL l) z₁.val z₂.val)
          rw [hadd, ih]
      rw [hleft_sum, hbh]
    -- Define `AT : (Fin M → Γ) →ₗ[k] (Fin M → Γ)` and prove `poweredTrace red (transferOp f) = poweredTrace red AT`!
    let AT : (Fin M → Γ) →ₗ[k] (Fin M → Γ) :=
      { toFun := fun x a => ∑ c : Fin M, ∑ l : Fin L, hMap a c l (MulOpposite.op (eΓ l * x c) • v a)
        map_add' := fun x₁ x₂ => funext fun a => by
          simp only [Pi.add_apply]
          simp_rw [mul_add, MulOpposite.op_add, add_smul, map_add, Finset.sum_add_distrib]
        map_smul' := fun s x => funext fun a => by
          simp only [Pi.smul_apply, RingHom.id_apply]
          have hsm : ∀ (c : Fin M) (l : Fin L),
              hMap a c l (MulOpposite.op (eΓ l * (s • x c)) • v a) =
                s • hMap a c l (MulOpposite.op (eΓ l * x c) • v a) := fun c l => by
            rw [mul_smul_comm, MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ s,
              map_smul, algebraMap_smul]
          simp_rw [hsm, ← Finset.smul_sum] }
    let eDualT : (Fin M → (Γ →ₗ[k] k)) ≃ₗ[k] Module.Dual k (Fin M → Γ) :=
      { toFun := fun ψ =>
          { toFun := fun x => ∑ a : Fin M, ψ a (x a)
            map_add' := fun x₁ x₂ => by simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
            map_smul' := fun s x => by simp_rw [Pi.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum]; rfl }
        invFun := fun Φ a =>
          { toFun := fun γ => Φ (Pi.single a γ)
            map_add' := fun γ₁ γ₂ => by rw [Pi.single_add, map_add]
            map_smul' := fun s γ => by rw [Pi.single_smul, map_smul]; rfl }
        left_inv := fun ψ => funext fun a => LinearMap.ext fun γ => by
          change ∑ b : Fin M, ψ b (Pi.single (M := fun _ : Fin M => Γ) a γ b) = ψ a γ
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        right_inv := fun Φ => LinearMap.ext fun x => by
          have hx : x = ∑ a : Fin M, Pi.single a (x a) := by
            funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Pi.single_eq_of_ne (Ne.symm hba)]
            · intro h; exact absurd (Finset.mem_univ a) h
          conv_rhs => rw [hx, map_sum]
          rfl
        map_add' := fun ψ₁ ψ₂ => LinearMap.ext fun x => by
          change ∑ a, (ψ₁ a + ψ₂ a) (x a) = (∑ a, ψ₁ a (x a)) + ∑ a, ψ₂ a (x a)
          simp_rw [LinearMap.add_apply, Finset.sum_add_distrib]
        map_smul' := fun s ψ => LinearMap.ext fun x => by
          change ∑ a, (s • ψ a) (x a) = s * ∑ a, ψ a (x a)
          simp_rw [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
    have hPTQT : (eDualT.toLinearMap.comp (PT.comp QT)).comp eDualT.symm.toLinearMap = AT.dualMap := by
      apply LinearMap.ext; intro Φ; apply LinearMap.ext; intro x
      have hx : x = ∑ c : Fin M, Pi.single c (x c) := by
        funext c; rw [Finset.sum_apply, Finset.sum_eq_single c]
        · simp
        · intro c' _ hcc'; simp [Pi.single_eq_of_ne (Ne.symm hcc')]
        · intro h; exact absurd (Finset.mem_univ c) h
      change ∑ c : Fin M, ∑ a : Fin M, ∑ l : Fin L,
          Φ (Pi.single a (projL l ((α a).toFun (BalancedTensor.tmul (MulOpposite.op (eΓ l) • v a) (x c • u c))).val)) =
        Φ (AT x)
      rw [Finset.sum_comm]
      have hAT : AT x = ∑ a : Fin M, Pi.single a (∑ c : Fin M, ∑ l : Fin L, hMap a c l (MulOpposite.op (eΓ l * x c) • v a)) := by
        funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
        · simp [AT]
        · intro a' _ haa'; simp [Pi.single_eq_of_ne (Ne.symm haa')]
        · intro h; exact absurd (Finset.mem_univ a) h
      conv_rhs => rw [hAT, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [← map_sum]
      congr 1
      have hsing : ∀ (S : Finset (Fin M)) (g : Fin M → Γ),
          ∑ c ∈ S, Pi.single a (g c) = (Pi.single a (∑ c ∈ S, g c) : Fin M → Γ) := fun S g => by
        funext a'; by_cases ha : a' = a
        · subst ha; simp [Finset.sum_apply]
        · simp [Finset.sum_apply, Pi.single_eq_of_ne ha]
      have hsingL : ∀ (S : Finset (Fin L)) (g : Fin L → Γ),
          ∑ l ∈ S, Pi.single a (g l) = (Pi.single a (∑ l ∈ S, g l) : Fin M → Γ) := fun S g => by
        funext a'; by_cases ha : a' = a
        · subst ha; simp [Finset.sum_apply]
        · simp [Finset.sum_apply, Pi.single_eq_of_ne ha]
      simp_rw [hsingL]
      rw [hsing]
      congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
      have hbal : BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op (eΓ l) • v a) (x c • u c) =
          BalancedTensor.tmul (MulOpposite.op (eΓ l * x c) • v a) (u c) := by
        rw [← tmul_balanced, smul_smul, ← MulOpposite.op_mul]
      rw [hbal]; rfl
    have htr_T : poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp f) = poweredTrace red AT := by
      rw [hT_fac, poweredTrace_comp_comm (V := ↥(CyclicForms k Γ X)) red PT QT,
        ← poweredTrace_conj red eDualT (PT.comp QT),
        hPTQT, poweredTrace_dualMap]
    -- Step B: Factor `rotPowOp m f = Q_R ∘ P_R` through `Fin M → (B^m →ₗ[k] k)` and dualize to `A_R`.
    let PR : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) →ₗ[k]
        (Fin M → (BimodPow k Γ B m →ₗ[k] k)) :=
      { toFun := fun φ c =>
          { toFun := fun w => φ.1 (BalancedTensor.tmul
              ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v c) w)) (u c))
            map_add' := fun w₁ w₂ => by
              rw [tmul_add_right, (BimodPow.succLeftEquiv k Γ B m).map_add', tmul_add_left, map_add]
            map_smul' := fun s w => by
              rw [tmul_smul_right]
              have h1 := (BimodPow.succLeftEquiv k Γ B m).map_smul_left' (algebraMap k Γ s) (BalancedTensor.tmul (v c) w)
              rw [algebraMap_smul, algebraMap_smul] at h1
              rw [h1, tmul_smul_left, map_smul]; rfl }
        map_add' := fun φ₁ φ₂ => funext fun c => LinearMap.ext fun w => rfl
        map_smul' := fun s φ => funext fun c => LinearMap.ext fun w => rfl }
    let αStep (a : Fin M) : BimodHom Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X)
        (BalancedTensor k Γ (BimodPow k Γ B m) (FreeBimod k Γ)) :=
      (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B m)) (α a)).comp
        (bimodAssoc (k := k) (Γ := Γ)).toBimodHom
    let QR : (Fin M → (BimodPow k Γ B m →ₗ[k] k)) →ₗ[k]
        CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) :=
      { toFun := fun ψ => ∑ a : Fin M, CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (ψ a))
        map_add' := fun ψ₁ ψ₂ => by
          simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun s ψ => by
          simp_rw [Pi.smul_apply, map_smul, ← Finset.smul_sum]; rfl }
    have hR_fac : rotPowOp m f = QR.comp PR := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro wb x
      induction wb using balancedTensor_inductionOn with
      | tmul w b₀ =>
        change (CyclicForms.rotate (CyclicForms.pullback
              (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := X) m).toBimodHom φ)).1
            ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w (f.toFun (BalancedTensor.tmul b₀ x)))) =
          (∑ a : Fin M, CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (PR φ a))).1
            (BalancedTensor.tmul (BalancedTensor.tmul w b₀) x)
        rw [Submodule.coe_sum, LinearMap.sum_apply, hf_eq]
        have hsum_lhs : (CyclicForms.rotate (CyclicForms.pullback
                (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := X) m).toBimodHom φ)).1
              ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w
                (∑ a : Fin M, (freeBimodHomOfElem (k := k) (Γ := Γ)
                  (BalancedTensor.tmul (u a) (v a))).toFun ((α a).toFun (BalancedTensor.tmul b₀ x))))) =
            ∑ a : Fin M, (CyclicForms.rotate (CyclicForms.pullback
                (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := X) m).toBimodHom φ)).1
              ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w
                ((freeBimodHomOfElem (k := k) (Γ := Γ)
                  (BalancedTensor.tmul (u a) (v a))).toFun ((α a).toFun (BalancedTensor.tmul b₀ x))))) := by
          classical
          induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, tmul_zero_right]
            have h0 := (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.map_add' 0 0
            rw [add_zero] at h0
            have h0' : (bimodAssoc (k := k) (Γ := Γ) (X := BimodPow k Γ B m) (Y := X) (Z := B)).symm.toFun 0 = 0 :=
              add_left_cancel (h0.symm.trans (add_zero _).symm)
            rw [h0', map_zero]
          | insert a₀ S ha₀ ih =>
            rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀, tmul_add_right,
              (bimodAssoc (k := k) (Γ := Γ)).symm.map_add', map_add, ih]
        rw [hsum_lhs]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hstep : ∀ z : FreeBimod k Γ,
            (CyclicForms.rotate (CyclicForms.pullback
                  (rotPowRepack (k := k) (Γ := Γ) (B := B) (Y := X) m).toBimodHom φ)).1
                ((bimodAssoc (k := k) (Γ := Γ)).symm.toFun (BalancedTensor.tmul w
                  ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (u a) (v a))).toFun z))) =
              (CyclicForms.freeEquiv (PR φ a)).1 (BalancedTensor.tmul w z) := fun ⟨z⟩ => by
          induction z using TensorProduct.inductionOn with
          | tmul r₁ r₂ =>
            rw [CyclicForms.freeEquiv_tmul]
            change φ.1 (BalancedTensor.tmul
                ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r₂ • v a) w))
                (r₁ • u a)) =
              φ.1 (BalancedTensor.tmul
                ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v a) (r₂ • (MulOpposite.op r₁ • w))))
                (u a))
            have h1 : BalancedTensor.tmul (k := k) (Γ := Γ)
                  ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (MulOpposite.op r₂ • v a) w))
                  (r₁ • u a) =
                BalancedTensor.tmul
                  ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v a) (r₂ • (MulOpposite.op r₁ • w))))
                  (u a) := by
              rw [← tmul_balanced,
                ← (BimodPow.succLeftEquiv k Γ B m).map_smul_right' (MulOpposite.op r₁)]
              congr 1
              change (BimodPow.succLeftEquiv k Γ B m).toFun
                  (BalancedTensor.tmul (MulOpposite.op r₂ • v a) (MulOpposite.op r₁ • w)) = _
              rw [tmul_balanced]
            rw [h1]
          | add z₁ z₂ hz₁ hz₂ =>
            have hz : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            rw [hz, (freeBimodHomOfElem _).map_add', tmul_add_right,
              (bimodAssoc (k := k) (Γ := Γ)).symm.map_add', tmul_add_right, map_add, map_add, hz₁, hz₂]
        exact hstep _
      | add w₁ w₂ h₁ h₂ =>
        change (rotPowOp m f φ).1 (BalancedTensor.tmul (w₁ + w₂) x) =
          (QR (PR φ)).1 (BalancedTensor.tmul (w₁ + w₂) x)
        rw [tmul_add_left, map_add, map_add, h₁, h₂]; rfl
    -- Define `AR : (Fin M → B^m) →ₗ[k] (Fin M → B^m)` (written on `B^{m'+1}` via `hm_succ : m' + 1 = m`).
    let eCastM : BimodEquiv Γ (BimodPow k Γ B (m' + 1)) (BimodPow k Γ B m) := bimodPowCast hm_succ
    let ARstep (a c : Fin M) (l : Fin L) : BimodPow k Γ B (m' + 1) →ₗ[k] BimodPow k Γ B (m' + 1) :=
      balancedLift
        { toFun := fun w' =>
            { toFun := fun b' =>
                eΓ l • (MulOpposite.op (hMap a c l b') •
                  (BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w'))
              map_add' := fun b₁ b₂ => by rw [map_add, MulOpposite.op_add, add_smul, smul_add]
              map_smul' := fun s b' => by
                have hh : hMap a c l (s • b') = s • hMap a c l b' := by
                  rw [← algebraMap_smul Γ s b', map_smul, algebraMap_smul]
                change eΓ l • (MulOpposite.op (hMap a c l (s • b')) • _) =
                  s • (eΓ l • (MulOpposite.op (hMap a c l b') • _))
                rw [hh, MulOpposite.op_smul, smul_assoc, smul_comm (eΓ l) s] }
          map_add' := fun w₁ w₂ => LinearMap.ext fun b' => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [tmul_add_right, (BimodPow.succLeftEquiv k Γ B m').map_add', smul_add, smul_add]
          map_smul' := fun s w' => LinearMap.ext fun b' => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [tmul_smul_right]
            have h1 := (BimodPow.succLeftEquiv k Γ B m').map_smul_left' (algebraMap k Γ s) (BalancedTensor.tmul (v c) w')
            rw [algebraMap_smul, algebraMap_smul] at h1
            rw [h1, smul_comm (MulOpposite.op _) s, smul_comm (eΓ l) s] }
        (fun w' r₀ b' => by
          change eΓ l • (MulOpposite.op (hMap a c l b') •
              (BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) (MulOpposite.op r₀ • w'))) =
            eΓ l • (MulOpposite.op (hMap a c l (r₀ • b')) •
              (BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w'))
          rw [(hMap a c l).map_smul, smul_eq_mul, MulOpposite.op_mul, mul_smul,
            ← (BimodPow.succLeftEquiv k Γ B m').map_smul_right' (MulOpposite.op r₀),
            ← balancedTensor_right_smul_tmul (k := k) (Γ := Γ)])
    let AR : (Fin M → BimodPow k Γ B (m' + 1)) →ₗ[k] (Fin M → BimodPow k Γ B (m' + 1)) :=
      { toFun := fun x a => ∑ c : Fin M, ∑ l : Fin L, ARstep a c l (x c)
        map_add' := fun x₁ x₂ => funext fun a => by
          simp only [Pi.add_apply]; simp_rw [map_add, Finset.sum_add_distrib]
        map_smul' := fun s x => funext fun a => by
          simp only [Pi.smul_apply, RingHom.id_apply]; simp_rw [map_smul, ← Finset.smul_sum] }
    let eDualR : (Fin M → (BimodPow k Γ B m →ₗ[k] k)) ≃ₗ[k]
        Module.Dual k (Fin M → BimodPow k Γ B (m' + 1)) :=
      { toFun := fun ψ =>
          { toFun := fun x => ∑ a : Fin M, ψ a (eCastM.toFun (x a))
            map_add' := fun x₁ x₂ => by simp_rw [Pi.add_apply, eCastM.map_add', map_add, Finset.sum_add_distrib]
            map_smul' := fun s x => by
              simp only [Pi.smul_apply, RingHom.id_apply]
              have hsm : ∀ a : Fin M, ψ a (eCastM.toFun (s • x a)) = s * ψ a (eCastM.toFun (x a)) := fun a => by
                have h1 := eCastM.map_smul_left' (algebraMap k Γ s) (x a)
                rw [algebraMap_smul, algebraMap_smul] at h1
                rw [h1, map_smul, smul_eq_mul]
              simp_rw [hsm, ← Finset.mul_sum]; rfl }
        invFun := fun Φ a =>
          { toFun := fun w => Φ (Pi.single a (eCastM.symm.toFun w))
            map_add' := fun w₁ w₂ => by rw [eCastM.symm.map_add', Pi.single_add, map_add]
            map_smul' := fun s w => by
              have h1 := eCastM.symm.map_smul_left' (algebraMap k Γ s) w
              rw [algebraMap_smul, algebraMap_smul] at h1
              rw [h1, Pi.single_smul, map_smul]; rfl }
        left_inv := fun ψ => funext fun a => LinearMap.ext fun w => by
          change ∑ c : Fin M, ψ c (eCastM.toFun
              (Pi.single (M := fun _ : Fin M => BimodPow k Γ B (m' + 1)) a (eCastM.symm.toFun w) c)) = ψ a w
          rw [Finset.sum_eq_single a]
          · simp only [Pi.single_eq_same]
            exact congrArg (ψ a) (eCastM.right_inv w)
          · intro c _ hca
            simp only [Pi.single_eq_of_ne hca]
            have h0 := eCastM.map_add' 0 0; rw [add_zero] at h0
            have h0' : eCastM.toFun 0 = 0 := add_left_cancel (h0.symm.trans (add_zero _).symm)
            rw [h0', map_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
        right_inv := fun Φ => LinearMap.ext fun x => by
          have hx : x = ∑ a : Fin M, Pi.single a (x a) := by
            funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
            · simp
            · intro c _ hca; simp [Pi.single_eq_of_ne (Ne.symm hca)]
            · intro h; exact absurd (Finset.mem_univ a) h
          conv_rhs => rw [hx, map_sum]
          change ∑ a : Fin M, Φ (Pi.single a (eCastM.symm.toFun (eCastM.toFun (x a)))) = _
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show eCastM.symm.toFun (eCastM.toFun (x a)) = x a from eCastM.left_inv (x a)]
        map_add' := fun ψ₁ ψ₂ => LinearMap.ext fun x => by
          change ∑ a, (ψ₁ a + ψ₂ a) _ = (∑ a, ψ₁ a _) + ∑ a, ψ₂ a _
          simp_rw [LinearMap.add_apply, Finset.sum_add_distrib]
        map_smul' := fun s ψ => LinearMap.ext fun x => by
          change ∑ a, (s • ψ a) _ = s * ∑ a, ψ a _
          simp_rw [LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
    have hPRQR : (eDualR.toLinearMap.comp (PR.comp QR)).comp eDualR.symm.toLinearMap = AR.dualMap := by
      apply LinearMap.ext; intro Φ; apply LinearMap.ext; intro x
      have hAR : AR x = ∑ a : Fin M, Pi.single a (∑ c : Fin M, ∑ l : Fin L, ARstep a c l (x c)) := by
        funext a; rw [Finset.sum_apply, Finset.sum_eq_single a]
        · simp [AR]
        · intro a' _ haa'; simp [Pi.single_eq_of_ne (Ne.symm haa')]
        · intro h; exact absurd (Finset.mem_univ a) h
      conv_rhs => change Φ (AR x); rw [hAR, map_sum]
      change ∑ c : Fin M, (∑ a : Fin M, CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (eDualR.symm Φ a))).1
          (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v c) (eCastM.toFun (x c)))) (u c)) = _
      have hLHS_sum : ∀ c : Fin M,
          (∑ a : Fin M, CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (eDualR.symm Φ a))).1
            (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v c) (eCastM.toFun (x c)))) (u c)) =
          ∑ a : Fin M, (CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (eDualR.symm Φ a))).1
            (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v c) (eCastM.toFun (x c)))) (u c)) :=
        fun c => by rw [Submodule.coe_sum, LinearMap.sum_apply]
      simp_rw [hLHS_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsing : ∀ (S : Finset (Fin M)) (g : Fin M → BimodPow k Γ B (m' + 1)),
          ∑ c ∈ S, Pi.single a (g c) = (Pi.single a (∑ c ∈ S, g c) : Fin M → BimodPow k Γ B (m' + 1)) := fun S g => by
        funext a'; by_cases ha : a' = a
        · subst ha; simp [Finset.sum_apply]
        · simp [Finset.sum_apply, Pi.single_eq_of_ne ha]
      rw [← hsing, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hterm : ∀ z : BimodPow k Γ B (m' + 1),
          (CyclicForms.pullback (αStep a) (CyclicForms.freeEquiv (eDualR.symm Φ a))).1
              (BalancedTensor.tmul ((BimodPow.succLeftEquiv k Γ B m).toFun (BalancedTensor.tmul (v c) (eCastM.toFun z))) (u c)) =
            Φ (Pi.single a (∑ l : Fin L, ARstep a c l z)) := fun z => by
        induction z using balancedTensor_inductionOn with
        | tmul w' b' =>
          have hsucc_eq_gen : ∀ {n₁ n₂ : ℕ} (h : n₁ + 1 = n₂) (w₁ : BimodPow k Γ B n₁) (b₁ : B),
              (BimodPow.succLeftEquiv k Γ B n₂).toFun
                (BalancedTensor.tmul (v c) ((bimodPowCast h).toFun (BalancedTensor.tmul w₁ b₁))) =
              BalancedTensor.tmul
                ((bimodPowCast h).toFun ((BimodPow.succLeftEquiv k Γ B n₁).toFun (BalancedTensor.tmul (v c) w₁))) b₁ := by
            intro n₁ n₂ h; subst h; intro w₁ b₁; rfl
          have hsucc_eq := hsucc_eq_gen hm_succ w' b'
          rw [hsucc_eq]
          have hdec : (α a).toFun (BalancedTensor.tmul b' (u c)) =
              FreeBimod.mk (∑ l : Fin L, hMap a c l b' ⊗ₜ[k] eΓ l) := by
            cases hα : (α a).toFun (BalancedTensor.tmul b' (u c)) with
            | mk y =>
              apply congrArg FreeBimod.mk
              simpa [hMap, hα] using hdecomp_ΓΓ y
          change (CyclicForms.freeEquiv (eDualR.symm Φ a)).1
              (BalancedTensor.tmul (eCastM.toFun ((BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w')))
                ((α a).toFun (BalancedTensor.tmul b' (u c)))) = _
          conv_lhs => rw [hdec]
          have hsum_free : ∀ (S : Finset (Fin L)) (g : Fin L → Γ ⊗[k] Γ),
              (CyclicForms.freeEquiv (eDualR.symm Φ a)).1
                (BalancedTensor.tmul (eCastM.toFun ((BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w')))
                  (FreeBimod.mk (∑ l ∈ S, g l))) =
              ∑ l ∈ S, (CyclicForms.freeEquiv (eDualR.symm Φ a)).1
                (BalancedTensor.tmul (eCastM.toFun ((BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w')))
                  (FreeBimod.mk (g l))) := fun S g => by
            classical
            induction S using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              change (CyclicForms.freeEquiv (eDualR.symm Φ a)).1
                (BalancedTensor.tmul _ (0 : FreeBimod k Γ)) = 0
              rw [tmul_zero_right, map_zero]
            | insert l₀ S hl₀ ih =>
              rw [Finset.sum_insert hl₀, Finset.sum_insert hl₀]
              have hadd : FreeBimod.mk (g l₀ + ∑ l ∈ S, g l) = FreeBimod.mk (g l₀) + FreeBimod.mk (∑ l ∈ S, g l) := rfl
              rw [hadd, tmul_add_right, map_add, ih]
          rw [hsum_free]
          have hsingL : ∀ (S : Finset (Fin L)) (g : Fin L → BimodPow k Γ B (m' + 1)),
              ∑ l ∈ S, Pi.single a (g l) = (Pi.single a (∑ l ∈ S, g l) : Fin M → BimodPow k Γ B (m' + 1)) := fun S g => by
            funext a'; by_cases ha : a' = a
            · subst ha; simp [Finset.sum_apply]
            · simp [Finset.sum_apply, Pi.single_eq_of_ne ha]
          rw [← hsingL, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [CyclicForms.freeEquiv_tmul]
          change Φ (Pi.single a (eCastM.symm.toFun (eΓ l • (MulOpposite.op (hMap a c l b') •
            eCastM.toFun ((BimodPow.succLeftEquiv k Γ B m').toFun (BalancedTensor.tmul (v c) w')))))) =
            Φ (Pi.single a (ARstep a c l (BalancedTensor.tmul w' b')))
          rw [eCastM.symm.map_smul_left', eCastM.symm.map_smul_right',
            show eCastM.symm.toFun (eCastM.toFun _) = _ from eCastM.left_inv _]
          rfl
        | add z₁ z₂ hz₁ hz₂ =>
          rw [eCastM.map_add', tmul_add_right, (BimodPow.succLeftEquiv k Γ B m).map_add',
            tmul_add_left, map_add, hz₁, hz₂, ← map_add]
          congr 1; funext a'; by_cases ha : a' = a
          · subst ha; simp [Finset.sum_add_distrib]
          · simp [Pi.single_eq_of_ne ha]
      exact hterm (x c)
    have htr_R : poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X)))
        red (rotPowOp m f) = poweredTrace red AR := by
      rw [hR_fac,
        poweredTrace_comp_comm (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X))) red PR QR,
        ← poweredTrace_conj red eDualR (PR.comp QR),
        hPRQR, poweredTrace_dualMap]
    -- Step C: Pass from `AR` on `Fin M → B^{m'+1}` to `ARcoord` on `Fin M × (Fin (m'+1) → Fin d) → Γ`
    -- via nested coordinates `(powCoordProj, powCoordSect)` and rectangular cyclicity!
    rw [htr_T, htr_R]
    let Idx := Fin M × (Fin (m' + 1) → Fin d)
    let projC : (Idx → Γ) →ₗ[k] (Fin M → BimodPow k Γ B (m' + 1)) :=
      { toFun := fun y c => ∑ I : Fin (m' + 1) → Fin d, powCoordProj (k := k) b (m' + 1) I (y (c, I))
        map_add' := fun y₁ y₂ => funext fun c => by simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun s y => funext fun c => by simp_rw [Pi.smul_apply, map_smul, ← Finset.smul_sum]; rfl }
    let sectC : (Fin M → BimodPow k Γ B (m' + 1)) →ₗ[k] (Idx → Γ) :=
      { toFun := fun x p => powCoordSect (k := k) h (m' + 1) p.2 (x p.1)
        map_add' := fun x₁ x₂ => funext fun p => map_add _ _ _
        map_smul' := fun s x => funext fun p => by
          have := (powCoordSect (k := k) h (m' + 1) p.2).map_smul (algebraMap k Γ s) (x p.1)
          rwa [algebraMap_smul, algebraMap_smul] at this }
    have hprojSect : projC.comp sectC = LinearMap.id := by
      apply LinearMap.ext; intro x; funext c
      exact sum_powCoordProj_powCoordSect b h hbh (m' + 1) (x c)
    have htr_Rcoord : poweredTrace red AR = poweredTrace red ((sectC.comp AR).comp projC) := by
      calc poweredTrace red AR
          = poweredTrace red ((AR.comp projC).comp sectC) := by
            rw [LinearMap.comp_assoc, hprojSect, LinearMap.comp_id]
        _ = poweredTrace red (sectC.comp (AR.comp projC)) := poweredTrace_comp_comm red sectC (AR.comp projC)
        _ = poweredTrace red ((sectC.comp AR).comp projC) := by rw [LinearMap.comp_assoc]
    rw [htr_Rcoord]
    -- Now prove `poweredTrace red AT = poweredTrace red ((sectC.comp AR).comp projC)` via `cyclic_replacement`!
    -- For any `k`-linear map `T : Γ →ₗ[k] Γ`, write `mat T := liftMatrix red (LinearMap.toMatrix eΓ eΓ T)`.
    let mat (T : Γ →ₗ[k] Γ) : Matrix (Fin L) (Fin L) O := liftMatrix red (LinearMap.toMatrix eΓ eΓ T)
    have hmat_red : ∀ T : Γ →ₗ[k] Γ, (mat T).map red.toRingHom = LinearMap.toMatrix eΓ eΓ T :=
      fun T => map_liftMatrix red _
    let Rmul (c₀ : Γ) : Γ →ₗ[k] Γ := LinearMap.mulRight k c₀
    let Lmul (c₀ : Γ) : Γ →ₗ[k] Γ := LinearMap.mulLeft k c₀
    let Fop (c : Fin M) (l : Fin L) (i : Fin d) : Γ →ₗ[k] Γ :=
      { toFun := fun γ => eΓ l * h i (MulOpposite.op γ • v c)
        map_add' := fun γ₁ γ₂ => by rw [MulOpposite.op_add, add_smul, map_add, mul_add]
        map_smul' := fun s γ => by
          have hh : h i (MulOpposite.op (s • γ) • v c) = s • h i (MulOpposite.op γ • v c) := by
            rw [MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ s, map_smul, algebraMap_smul]
          change eΓ l * h i (MulOpposite.op (s • γ) • v c) = s • (eΓ l * h i (MulOpposite.op γ • v c))
          rw [hh, mul_smul_comm] }
    let Gop (a c : Fin M) (l : Fin L) : Γ →ₗ[k] Γ :=
      { toFun := fun γ => hMap a c l (MulOpposite.op γ • v c)
        map_add' := fun γ₁ γ₂ => by rw [MulOpposite.op_add, add_smul, map_add]
        map_smul' := fun s γ => by
          rw [MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ s, map_smul, algebraMap_smul]; rfl }
    let Hop (a c : Fin M) (l : Fin L) (v₀ : B) : Γ →ₗ[k] Γ :=
      { toFun := fun γ => hMap a c l (MulOpposite.op γ • v₀)
        map_add' := fun γ₁ γ₂ => by rw [MulOpposite.op_add, add_smul, map_add]
        map_smul' := fun s γ => by
          rw [MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ s, map_smul, algebraMap_smul]; rfl }
    -- Check that `powCoordSect m' I'_tail (op (hMap a c l (b (I (last m')))) • bimodPowPure m' (b ∘ I ∘ castSucc))`
    -- equals `cVal b h hMap m' a c l I (fun s => I' s.succ)`!
    have hcVal_eq : ∀ (t : ℕ) (a c : Fin M) (l : Fin L)
        (I : Fin (t + 1) → Fin d) (J : Fin t → Fin d),
        powCoordSect (k := k) h t J
            (MulOpposite.op (hMap a c l (b (I (Fin.last t)))) • bimodPowPure t (fun s => b (I s.castSucc))) =
          cVal b h hMap t a c l I J := by
      intro t
      induction t with
      | zero =>
        intro a c l I J
        simp only [cVal, powCoordSect, bimodPowPure, LinearMap.id_apply]
        change (1 : Γ) * hMap a c l (b (I (Fin.last 0))) = hMap a c l (b (I 0))
        rw [one_mul]; rfl
      | succ t ih =>
        intro a c l I J
        -- Evaluate `powCoordSect (t + 1) J` on `op c0 • (bimodPowPure (t+1) ...)` using `succLeftEquiv`!
        have hpure_split : bimodPowPure (k := k) (Γ := Γ) (t + 1) (fun s => b (I s.castSucc)) =
            (BimodPow.succLeftEquiv k Γ B t).toFun
              (BalancedTensor.tmul (b (I 0)) (bimodPowPure t (fun s => b (I s.succ.castSucc)))) := by
          rw [succLeftEquiv_bimodPowPure]
          congr 1; funext s
          refine Fin.cases ?_ ?_ s
          · rfl
          · intro j; rfl
        rw [hpure_split, ← (BimodPow.succLeftEquiv k Γ B t).map_smul_right',
          balancedTensor_right_smul_tmul (k := k) (Γ := Γ), powCoordSect_succLeft]
        have hih := ih a c l (fun s => I s.succ) (fun s => J s.succ)
        have hlast : I (Fin.last (t + 1)) = (fun s : Fin (t + 1) => I s.succ) (Fin.last t) := rfl
        have hcast : (fun s : Fin t => b (I s.succ.castSucc)) = (fun s : Fin t => b (I s.castSucc.succ)) :=
          funext fun s => congrArg (fun j => b (I j)) (Fin.ext rfl)
        rw [hlast, hcast, hih]
        rfl
    -- Compute the `(a, I') × (c, I)` block of `(sectC ∘ AR ∘ projC)` on `γ : Γ`:
    have hRblock : ∀ (a c : Fin M) (I' I : Fin (m' + 1) → Fin d) (γ : Γ),
        ((sectC.comp AR).comp projC) (Pi.single (c, I) γ) (a, I') =
          ∑ l : Fin L, (Fop c l (I' 0)).comp (Rmul (cVal b h hMap m' a c l I (fun s => I' s.succ))) γ := by
      intro a c I' I γ
      have hproj_sing : projC (Pi.single (c, I) γ) =
          Pi.single c (powCoordProj (k := k) b (m' + 1) I γ) := by
        funext c'
        by_cases hc : c' = c
        · subst hc
          simp only [projC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
          rw [Finset.sum_eq_single I]
          · simp
          · intro I₁ _ hI₁; simp [Pi.single_eq_of_ne (show (c', I₁) ≠ (c', I) from fun h => hI₁ (Prod.mk.inj h).2)]
          · intro h; exact absurd (Finset.mem_univ I) h
        · simp only [projC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hc]
          refine Finset.sum_eq_zero fun I₁ _ => ?_
          simp [Pi.single_eq_of_ne (show (c', I₁) ≠ (c, I) from fun h => hc (Prod.mk.inj h).1)]
      change powCoordSect (k := k) h (m' + 1) I' (AR (projC (Pi.single (c, I) γ)) a) = _
      rw [hproj_sing]
      have hAR_sing : AR (Pi.single c (powCoordProj (k := k) b (m' + 1) I γ)) a =
          ∑ l : Fin L, ARstep a c l (powCoordProj (k := k) b (m' + 1) I γ) := by
        change ∑ c' : Fin M, ∑ l : Fin L, ARstep a c' l
          (Pi.single (M := fun _ : Fin M => BimodPow k Γ B (m' + 1)) c (powCoordProj (k := k) b (m' + 1) I γ) c') = _
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [Pi.single_eq_of_ne hc']
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [hAR_sing, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hp : powCoordProj (k := k) b (m' + 1) I γ =
          BalancedTensor.tmul (γ • bimodPowPure m' (fun s => b (I s.castSucc))) (b (I (Fin.last m'))) :=
        balancedTensor_left_smul_tmul (k := k) (Γ := Γ) γ _ _
      rw [hp]
      have hstep : ARstep a c l (BalancedTensor.tmul (γ • bimodPowPure m' (fun s => b (I s.castSucc))) (b (I (Fin.last m')))) =
          eΓ l • (MulOpposite.op (hMap a c l (b (I (Fin.last m')))) •
            (BimodPow.succLeftEquiv k Γ B m').toFun
              (BalancedTensor.tmul (v c) (γ • bimodPowPure m' (fun s => b (I s.castSucc))))) :=
        balancedLift_tmul _ _ _ _
      rw [hstep, (powCoordSect (k := k) h (m' + 1) I').map_smul, smul_eq_mul,
        ← (BimodPow.succLeftEquiv k Γ B m').map_smul_right',
        balancedTensor_right_smul_tmul (k := k) (Γ := Γ), powCoordSect_succLeft]
      have hsm : MulOpposite.op (hMap a c l (b (I (Fin.last m')))) •
            (γ • bimodPowPure (k := k) (Γ := Γ) m' (fun s => b (I s.castSucc))) =
          γ • (MulOpposite.op (hMap a c l (b (I (Fin.last m')))) •
            bimodPowPure (k := k) (Γ := Γ) m' (fun s => b (I s.castSucc))) :=
        (smul_comm γ (MulOpposite.op _) _).symm
      rw [hsm, (powCoordSect (k := k) h m' _).map_smul, smul_eq_mul, hcVal_eq]
      rfl
    -- Now define `Z (s : ℕ) (hs : s ≤ m') : O` using `cyclicProd`!
    -- At stage `s` (`0 ≤ s ≤ m'`), the remaining tuple of coordinate indices has length `t + 1` where `t = m' - s`,
    -- and at step `j : ZMod n`, `F` uses `idx (j + (s + 1)) 0` while `cVal` uses `idx (j + s)` and `idx (j + s + 1)`!
    let Z (t : ℕ) (ht : t ≤ m') : O :=
      let s := m' - t
      ∑ a : ZMod n → Fin M, ∑ l : ZMod n → Fin L, ∑ idx : ZMod n → (Fin (t + 1) → Fin d),
        Matrix.trace (cyclicProd (fun j : ZMod n =>
          mat (Fop (a j) (l j) (idx (j + ((s + 1 : ℕ) : ZMod n)) 0)) *
          mat (Rmul (cVal b h hMap t (a (j + ((s + 1 : ℕ) : ZMod n))) (a (j + (s : ZMod n))) (l (j + (s : ZMod n)))
            (idx (j + (s : ZMod n))) (fun r₀ => idx (j + ((s + 1 : ℕ) : ZMod n)) r₀.succ)))))
    -- Step C1: `poweredTrace red ((sectC.comp AR).comp projC) = Z m' le_rfl`!
    have hZ_top : poweredTrace red ((sectC.comp AR).comp projC) = Z m' le_rfl := by
      let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
      let K := Fintype.card Idx
      let eB : Fin K × Fin L ≃ Fin (K * L) := finProdFinEquiv
      let bSpace : Module.Basis (Fin (K * L)) k (Idx → Γ) :=
        Module.Basis.ofEquivFun
          { toFun := fun y p => eΓ.repr (y (eIdx.symm (eB.symm p).1)) (eB.symm p).2
            invFun := fun f q => ∑ r₀ : Fin L, f (eB (eIdx q, r₀)) • eΓ r₀
            left_inv := fun y => funext fun q => by
              simp only [eB.symm_apply_apply, eIdx.symm_apply_apply]
              exact eΓ.sum_repr (y q)
            right_inv := fun f => funext fun p => by
              obtain ⟨⟨q₀, r₀⟩, rfl⟩ := eB.surjective p
              simp only [Equiv.symm_apply_apply, map_sum, map_smul, finsupp_sum_apply,
                Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
              rw [Finset.sum_eq_single r₀]
              · simp
              · intro r₁ _ hr₁; simp [Finsupp.single_eq_of_ne hr₁.symm]
              · intro h; exact absurd (Finset.mem_univ r₀) h
            map_add' := fun y₁ y₂ => funext fun p => by simp
            map_smul' := fun s y => funext fun p => by simp }
      let blk (p q : Fin K) : Matrix (Fin L) (Fin L) O :=
        let a := (eIdx.symm p).1
        let I' := (eIdx.symm p).2
        let c := (eIdx.symm q).1
        let I := (eIdx.symm q).2
        ∑ l : Fin L, mat (Fop c l (I' 0)) * mat (Rmul (cVal b h hMap m' a c l I (fun s => I' s.succ)))
      let fullM : Matrix (Fin (K * L)) (Fin (K * L)) O :=
        Matrix.of fun r₁ r₂ => blk (eB.symm r₁).1 (eB.symm r₂).1 (eB.symm r₁).2 (eB.symm r₂).2
      have hfullM_red : fullM.map red.toRingHom =
          LinearMap.toMatrix bSpace bSpace ((sectC.comp AR).comp projC) := by
        ext r₁ r₂
        obtain ⟨⟨p, u₁⟩, rfl⟩ := eB.surjective r₁
        obtain ⟨⟨q, u₂⟩, rfl⟩ := eB.surjective r₂
        rw [LinearMap.toMatrix_apply]
        have hb : bSpace (eB (q, u₂)) = Pi.single (eIdx.symm q) (eΓ u₂) := by
          apply bSpace.repr.injective
          ext p₀
          rw [bSpace.repr_self]
          obtain ⟨⟨q₀, r₀⟩, rfl⟩ := eB.surjective p₀
          change Finsupp.single (eB (q, u₂)) (1 : k) (eB (q₀, r₀)) =
            eΓ.repr (Pi.single (M := fun _ : Idx => Γ) (eIdx.symm q) (eΓ u₂) (eIdx.symm (eB.symm (eB (q₀, r₀))).1))
              (eB.symm (eB (q₀, r₀))).2
          simp only [Equiv.symm_apply_apply]
          by_cases hqq : q₀ = q
          · subst hqq
            simp only [Pi.single_eq_same, Module.Basis.repr_self]
            by_cases hur : u₂ = r₀
            · subst hur; simp
            · have hne : eB (q₀, u₂) ≠ eB (q₀, r₀) := fun h => hur (Prod.mk.inj (eB.injective h)).2
              rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hur)]
          · have hneI : eIdx.symm q₀ ≠ eIdx.symm q := fun h => hqq (eIdx.symm.injective h)
            have hneB : eB (q, u₂) ≠ eB (q₀, r₀) := fun h => hqq (Prod.mk.inj (eB.injective h)).1.symm
            rw [Pi.single_eq_of_ne hneI, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne hneB.symm]
        rw [hb]
        have hrepr : bSpace.repr (((sectC.comp AR).comp projC) (Pi.single (eIdx.symm q) (eΓ u₂))) (eB (p, u₁)) =
            eΓ.repr (((sectC.comp AR).comp projC) (Pi.single (eIdx.symm q) (eΓ u₂)) (eIdx.symm p)) u₁ := by
          change eΓ.repr _ (eB.symm (eB (p, u₁))).2 = _
          simp
        rw [hrepr]
        have hpair_q : eIdx.symm q = ((eIdx.symm q).1, (eIdx.symm q).2) := rfl
        have hpair_p : eIdx.symm p = ((eIdx.symm p).1, (eIdx.symm p).2) := rfl
        rw [hpair_q, hpair_p, hRblock]
        simp only [fullM, Matrix.map_apply, Matrix.of_apply, blk, Equiv.symm_apply_apply,
          Matrix.sum_apply, map_sum, finsupp_sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hmul_red : ((mat (Fop (eIdx.symm q).1 l ((eIdx.symm p).2 0)) *
              mat (Rmul (cVal b h hMap m' (eIdx.symm p).1 (eIdx.symm q).1 l (eIdx.symm q).2 (fun s => (eIdx.symm p).2 s.succ)))).map red.toRingHom) u₁ u₂ =
            eΓ.repr (((Fop (eIdx.symm q).1 l ((eIdx.symm p).2 0)).comp
              (Rmul (cVal b h hMap m' (eIdx.symm p).1 (eIdx.symm q).1 l (eIdx.symm q).2 (fun s => (eIdx.symm p).2 s.succ)))) (eΓ u₂)) u₁ := by
          have h1 : (mat (Fop (eIdx.symm q).1 l ((eIdx.symm p).2 0)) *
                mat (Rmul (cVal b h hMap m' (eIdx.symm p).1 (eIdx.symm q).1 l (eIdx.symm q).2 (fun s => (eIdx.symm p).2 s.succ)))).map red.toRingHom =
              LinearMap.toMatrix eΓ eΓ ((Fop (eIdx.symm q).1 l ((eIdx.symm p).2 0)).comp
                (Rmul (cVal b h hMap m' (eIdx.symm p).1 (eIdx.symm q).1 l (eIdx.symm q).2 (fun s => (eIdx.symm p).2 s.succ)))) := by
            rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
            ext x₁ x₂; simp [Matrix.mul_apply, map_sum, map_mul]
          rw [h1, LinearMap.toMatrix_apply]
        exact hmul_red
      rw [poweredTrace_eq_trace_pow red bSpace _ fullM hfullM_red,
        trace_pow_block_eq_sum_cyclicProd n blk]
      -- Apply `cyclicProd_sum` to `blk`!
      simp_rw [blk, cyclicProd_sum, Matrix.trace_sum]
      let eSplit : (ZMod n → Fin M) × (ZMod n → (Fin (m' + 1) → Fin d)) ≃ (ZMod n → Fin K) :=
        { toFun := fun ⟨a, idx⟩ j => eIdx (a j, idx j)
          invFun := fun κ => (fun j => (eIdx.symm (κ j)).1, fun j => (eIdx.symm (κ j)).2)
          left_inv := fun ⟨a, idx⟩ => Prod.ext (funext fun j => by simp) (funext fun j => by simp)
          right_inv := fun κ => funext fun j => by simp }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      dsimp only [Z, Nat.sub_self, Nat.cast_zero, zero_add, add_zero, Nat.cast_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun idx _ => by
        simp [eSplit]
    -- Step C2: Induction step `Z (t + 1) ht = Z t (Nat.le_of_succ_le ht)` via `cyclic_replacement`!
    have hZ_step : ∀ (t : ℕ) (ht : t + 1 ≤ m'), Z (t + 1) ht = Z t (Nat.le_of_succ_le ht) := by
      intro t ht
      let s := m' - (t + 1)
      have hs_succ : m' - t = s + 1 := by omega
      -- Regroup `mat (Fop ...) * mat (Rmul (cVal (t+1) ...))` using `trace_cyclicProd_mul_regroup`!
      have hregroup : Z (t + 1) ht =
          ∑ a : ZMod n → Fin M, ∑ l : ZMod n → Fin L, ∑ idx : ZMod n → (Fin (t + 2) → Fin d),
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              mat (Rmul (cVal b h hMap (t + 1) (a (j + ((s + 2 : ℕ) : ZMod n))) (a (j + ((s + 1 : ℕ) : ZMod n)))
                (l (j + ((s + 1 : ℕ) : ZMod n))) (idx (j + ((s + 1 : ℕ) : ZMod n)))
                (fun r₀ => idx (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ))) *
              mat (Fop (a j) (l j) (idx (j + ((s + 1 : ℕ) : ZMod n)) 0)))) := by
        dsimp only [Z]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun idx _ => ?_
        rw [trace_cyclicProd_mul_regroup (pow_pos hp.pos r)]
        congr 1; congr 1; funext j
        have h1 : j + 1 + ((m' - (t + 1) + 1 : ℕ) : ZMod n) = j + ((s + 2 : ℕ) : ZMod n) := by
          change j + 1 + ((s + 1 : ℕ) : ZMod n) = _; push_cast; ring
        have h2 : j + 1 + ((m' - (t + 1) : ℕ) : ZMod n) = j + ((s + 1 : ℕ) : ZMod n) := by
          change j + 1 + (s : ZMod n) = _; push_cast; ring
        rw [h1, h2]
      rw [hregroup]
      -- Split `idx : ZMod n → Fin (t + 2) → Fin d` into `(idx0 : ZMod n → Fin d, idxRest : ZMod n → Fin (t + 1) → Fin d)`!
      let eIdxSplit : (ZMod n → Fin d) × (ZMod n → (Fin (t + 1) → Fin d)) ≃
          (ZMod n → (Fin (t + 2) → Fin d)) :=
        { toFun := fun ⟨i0, iR⟩ j => Fin.cons (i0 j) (iR j)
          invFun := fun idx => (fun j => idx j 0, fun j r₀ => idx j r₀.succ)
          left_inv := fun ⟨i0, iR⟩ => Prod.ext (funext fun j => rfl) (funext fun j => funext fun r₀ => rfl)
          right_inv := fun idx => funext fun j => funext fun r₀ => by refine Fin.cases rfl (fun _ => rfl) r₀ }
      -- Sum out `i0` inside each cyclic factor!
      have hcollapse : ∀ (a : ZMod n → Fin M) (l : ZMod n → Fin L)
          (iR : ZMod n → (Fin (t + 1) → Fin d)),
          (∑ i0 : ZMod n → Fin d,
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              mat (Rmul (h (iR (j + ((s + 2 : ℕ) : ZMod n)) 0)
                (MulOpposite.op (cVal b h hMap t (a (j + ((s + 2 : ℕ) : ZMod n))) (a (j + ((s + 1 : ℕ) : ZMod n)))
                  (l (j + ((s + 1 : ℕ) : ZMod n))) (iR (j + ((s + 1 : ℕ) : ZMod n)))
                  (fun r₀ => iR (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ)) • b (i0 (j + ((s + 1 : ℕ) : ZMod n)))))) *
              mat (Fop (a j) (l j) (i0 (j + ((s + 1 : ℕ) : ZMod n))))))) =
          Matrix.trace (cyclicProd (fun j : ZMod n =>
            ∑ i : Fin d,
              mat (Rmul (h (iR (j + ((s + 2 : ℕ) : ZMod n)) 0)
                (MulOpposite.op (cVal b h hMap t (a (j + ((s + 2 : ℕ) : ZMod n))) (a (j + ((s + 1 : ℕ) : ZMod n)))
                  (l (j + ((s + 1 : ℕ) : ZMod n))) (iR (j + ((s + 1 : ℕ) : ZMod n)))
                  (fun r₀ => iR (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ)) • b i))) *
              mat (Fop (a j) (l j) i))) := by
        intro a l iR
        -- Re-index `i0` by shifting `j ↦ j + (s + 1)`!
        let eShift : (ZMod n → Fin d) ≃ (ZMod n → Fin d) :=
          { toFun := fun g j => g (j - ((s + 1 : ℕ) : ZMod n))
            invFun := fun g j => g (j + ((s + 1 : ℕ) : ZMod n))
            left_inv := fun g => funext fun j => by simp
            right_inv := fun g => funext fun j => by simp }
        rw [← Equiv.sum_comp eShift]
        simp only [eShift, Equiv.coe_fn_mk, add_sub_cancel_right]
        rw [cyclicProd_sum, Matrix.trace_sum]
      -- Now apply `cyclic_replacement` on `Θ := (ZMod n → Fin M) × (ZMod n → Fin L) × (ZMod n → Fin (t + 1) → Fin d)`!
      let Θ := (ZMod n → Fin M) × (ZMod n → Fin L) × (ZMod n → (Fin (t + 1) → Fin d))
      let σ : Θ ≃ Θ :=
        { toFun := fun ⟨a, l, iR⟩ => (fun j => a (j + 1), fun j => l (j + 1), fun j => iR (j + 1))
          invFun := fun ⟨a, l, iR⟩ => (fun j => a (j - 1), fun j => l (j - 1), fun j => iR (j - 1))
          left_inv := fun ⟨a, l, iR⟩ => Prod.ext (funext fun j => by simp) (Prod.ext (funext fun j => by simp) (funext fun j => by simp))
          right_inv := fun ⟨a, l, iR⟩ => Prod.ext (funext fun j => by simp) (Prod.ext (funext fun j => by simp) (funext fun j => by simp)) }
      have hσ : ∀ θ : Θ, σ^[p ^ r] θ = θ := by
        have hiter : ∀ (u₀ : ℕ) (θ : Θ), σ^[u₀] θ =
            (fun j => θ.1 (j + (u₀ : ZMod n)), fun j => θ.2.1 (j + (u₀ : ZMod n)), fun j => θ.2.2 (j + (u₀ : ZMod n))) := by
          intro u₀
          induction u₀ with
          | zero => intro θ; simp
          | succ u₀ ih =>
            intro θ
            rw [Function.iterate_succ_apply', ih θ]
            apply Prod.ext
            · funext j; exact congrArg θ.1 (show j + 1 + (u₀ : ZMod n) = j + ((u₀ + 1 : ℕ) : ZMod n) by push_cast; ring)
            · apply Prod.ext
              · funext j; exact congrArg θ.2.1 (show j + 1 + (u₀ : ZMod n) = j + ((u₀ + 1 : ℕ) : ZMod n) by push_cast; ring)
              · funext j; exact congrArg θ.2.2 (show j + 1 + (u₀ : ZMod n) = j + ((u₀ + 1 : ℕ) : ZMod n) by push_cast; ring)
        rintro ⟨a, l, iR⟩
        rw [hiter (p ^ r) (a, l, iR)]
        have hn0 : ((p ^ r : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
        simp only [hn0, add_zero]
      let B1 : ZMod n → Θ → Matrix (Fin L) (Fin L) O := fun j θ =>
        mat (Fop (θ.1 j) (θ.2.1 j) (θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) 0)) *
        mat (Rmul (cVal b h hMap t (θ.1 (j + ((s + 2 : ℕ) : ZMod n))) (θ.1 (j + ((s + 1 : ℕ) : ZMod n)))
          (θ.2.1 (j + ((s + 1 : ℕ) : ZMod n))) (θ.2.2 (j + ((s + 1 : ℕ) : ZMod n)))
          (fun r₀ => θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ)))
      let B2 : ZMod n → Θ → Matrix (Fin L) (Fin L) O := fun j θ =>
        ∑ i : Fin d,
          mat (Rmul (h (θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) 0)
            (MulOpposite.op (cVal b h hMap t (θ.1 (j + ((s + 2 : ℕ) : ZMod n))) (θ.1 (j + ((s + 1 : ℕ) : ZMod n)))
              (θ.2.1 (j + ((s + 1 : ℕ) : ZMod n))) (θ.2.2 (j + ((s + 1 : ℕ) : ZMod n)))
              (fun r₀ => θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ)) • b i))) *
          mat (Fop (θ.1 j) (θ.2.1 j) i)
      have hB1 : ∀ j θ, B1 j (σ θ) = B1 (j + 1) θ := fun j ⟨a, l, iR⟩ => by
        dsimp only [B1, σ, Equiv.coe_fn_mk]
        simp only [add_right_comm]
      have hB2 : ∀ j θ, B2 j (σ θ) = B2 (j + 1) θ := fun j ⟨a, l, iR⟩ => by
        dsimp only [B2, σ, Equiv.coe_fn_mk]
        simp only [add_right_comm]
      have hcong : ∀ j θ r₁ r₂, red.toRingHom (B1 j θ r₁ r₂) = red.toRingHom (B2 j θ r₁ r₂) := by
        intro j θ r₁ r₂
        let x₀ := cVal b h hMap t (θ.1 (j + ((s + 2 : ℕ) : ZMod n))) (θ.1 (j + ((s + 1 : ℕ) : ZMod n)))
          (θ.2.1 (j + ((s + 1 : ℕ) : ZMod n))) (θ.2.2 (j + ((s + 1 : ℕ) : ZMod n)))
          (fun r₀ => θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ)
        let k' := θ.2.2 (j + ((s + 2 : ℕ) : ZMod n)) 0
        have hB1_map : (B1 j θ).map red.toRingHom =
            LinearMap.toMatrix eΓ eΓ ((Fop (θ.1 j) (θ.2.1 j) k').comp (Rmul x₀)) := by
          rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
          ext u₁ u₂; simp [B1, x₀, k', Matrix.mul_apply, map_sum, map_mul]
        have hB2_map : (B2 j θ).map red.toRingHom =
            LinearMap.toMatrix eΓ eΓ (∑ i : Fin d, (Rmul (h k' (MulOpposite.op x₀ • b i))).comp (Fop (θ.1 j) (θ.2.1 j) i)) := by
          rw [map_sum]
          ext u₁ u₂
          simp only [B2, x₀, k', Matrix.map_apply, Matrix.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hm : ((mat (Rmul (h k' (MulOpposite.op x₀ • b i))) * mat (Fop (θ.1 j) (θ.2.1 j) i)).map red.toRingHom) u₁ u₂ =
              LinearMap.toMatrix eΓ eΓ ((Rmul (h k' (MulOpposite.op x₀ • b i))).comp (Fop (θ.1 j) (θ.2.1 j) i)) u₁ u₂ := by
            rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
            simp [Matrix.mul_apply, map_sum, map_mul]
          exact hm
        have hlin_eq : (Fop (θ.1 j) (θ.2.1 j) k').comp (Rmul x₀) =
            ∑ i : Fin d, (Rmul (h k' (MulOpposite.op x₀ • b i))).comp (Fop (θ.1 j) (θ.2.1 j) i) := by
          apply LinearMap.ext; intro γ
          rw [LinearMap.sum_apply]
          change eΓ (θ.2.1 j) * h k' (MulOpposite.op (γ * x₀) • v (θ.1 j)) =
            ∑ i : Fin d, (eΓ (θ.2.1 j) * h i (MulOpposite.op γ • v (θ.1 j))) * h k' (MulOpposite.op x₀ • b i)
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          have hterm : ∀ i : Fin d, h i (MulOpposite.op γ • v (θ.1 j)) * h k' (MulOpposite.op x₀ • b i) =
              h k' (MulOpposite.op x₀ • (h i (MulOpposite.op γ • v (θ.1 j)) • b i)) := fun i => by
            rw [← smul_eq_mul, ← (h k').map_smul, smul_comm]
          simp_rw [hterm, ← map_sum, ← Finset.smul_sum, hbh, smul_smul, ← MulOpposite.op_mul]
        have hmat_eq : (B1 j θ).map red.toRingHom = (B2 j θ).map red.toRingHom := by
          rw [hB1_map, hB2_map, hlin_eq]
        exact congrFun (congrFun hmat_eq r₁) r₂
      have hrep := cyclic_replacement red σ hσ B1 B2 hB1 hB2 hcong
      -- Identify LHS with `∑ θ, tr(cyclicProd (B2 · θ))` and RHS with `∑ θ, tr(cyclicProd (B1 · θ))`!
      have hLHS_eq : (∑ a : ZMod n → Fin M, ∑ l : ZMod n → Fin L, ∑ idx : ZMod n → (Fin (t + 2) → Fin d),
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              mat (Rmul (cVal b h hMap (t + 1) (a (j + ((s + 2 : ℕ) : ZMod n))) (a (j + ((s + 1 : ℕ) : ZMod n)))
                (l (j + ((s + 1 : ℕ) : ZMod n))) (idx (j + ((s + 1 : ℕ) : ZMod n)))
                (fun r₀ => idx (j + ((s + 2 : ℕ) : ZMod n)) r₀.succ))) *
              mat (Fop (a j) (l j) (idx (j + ((s + 1 : ℕ) : ZMod n)) 0))))) =
          ∑ θ : Θ, Matrix.trace (cyclicProd (fun j => B2 j θ)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Equiv.sum_comp eIdxSplit, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun iR _ => ?_
        simp only [eIdxSplit, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, cVal, B2]
        exact hcollapse a l iR
      have hRHS_eq : ∑ θ : Θ, Matrix.trace (cyclicProd (fun j => B1 j θ)) = Z t (Nat.le_of_succ_le ht) := by
        rw [Fintype.sum_prod_type]
        dsimp only [Z]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun iR _ => ?_
        simp only [B1, hs_succ]
      rw [hLHS_eq, hrep, hRHS_eq]
    -- Chain `Z m' le_rfl = Z 0 (Nat.zero_le m')`!
    have hZ_chain : Z m' le_rfl = Z 0 (Nat.zero_le m') := by
      suffices ∀ (t : ℕ) (ht : t ≤ m'), Z t ht = Z 0 (Nat.zero_le m') from this m' le_rfl
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih => intro ht; exact (hZ_step t ht).trans (ih (Nat.le_of_succ_le ht))
    -- Step C3: Final step `Z 0 (Nat.zero_le m') = poweredTrace red AT` via two `cyclic_replacement`s!
    have hZ_bot : Z 0 (Nat.zero_le m') = poweredTrace red AT := by
      -- At `t = 0`, `s = m'`, `(m' + 1 : ZMod n) = (m : ZMod n) = -1`, `(m' : ZMod n) = -2`!
      have hs1 : ((m' + 1 : ℕ) : ZMod n) = -1 := by
        have h1 : ((m' + 1 : ℕ) : ZMod n) + 1 = 0 := by
          have : ((m' + 1 : ℕ) : ZMod n) + 1 = ((m + 1 : ℕ) : ZMod n) := by rw [← hm_succ]; push_cast; rfl
          rw [this, hn_succ, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h1
      have hs0 : (m' : ZMod n) = -2 := by
        have h1 : (m' : ZMod n) + 1 = -1 := by
          have : (m' : ZMod n) + 1 = ((m' + 1 : ℕ) : ZMod n) := by push_cast; rfl
          rw [this, hs1]
        linear_combination h1
      -- First regroup `mat (Fop ...) * mat (Rmul (hMap ... (b (idx ...))))` and sum out `idx`!
      have hregroup0 : Z 0 (Nat.zero_le m') =
          ∑ a : ZMod n → Fin M, ∑ l : ZMod n → Fin L,
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              ∑ i : Fin d,
                mat (Rmul (hMap (a j) (a (j - 1)) (l (j - 1)) (b i))) *
                mat (Fop (a j) (l j) i))) := by
        dsimp only [Z, Nat.sub_zero]
        simp only [hs1, hs0, cVal]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        have hreg : ∀ idx : ZMod n → (Fin 1 → Fin d),
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              mat (Fop (a j) (l j) (idx (j + -1) 0)) *
              mat (Rmul (hMap (a (j + -1)) (a (j + -2)) (l (j + -2)) (b (idx (j + -2) 0)))))) =
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              mat (Rmul (hMap (a j) (a (j - 1)) (l (j - 1)) (b (idx (j - 1) 0)))) *
              mat (Fop (a j) (l j) (idx (j - 1) 0)))) := fun idx => by
          rw [trace_cyclicProd_mul_regroup (pow_pos hp.pos r)]
          congr 1; congr 1; funext j
          have h1 : j + 1 + -1 = j := by ring
          have h2 : j + 1 + -2 = j - 1 := by ring
          have h3 : j + -1 = j - 1 := by ring
          rw [h1, h2, h3]
        simp_rw [hreg]
        let e1 : (ZMod n → Fin d) ≃ (ZMod n → (Fin 1 → Fin d)) :=
          { toFun := fun g j _ => g (j + 1)
            invFun := fun idx j => idx (j - 1) 0
            left_inv := fun g => funext fun j => by simp
            right_inv := fun idx => funext fun j => funext fun r₀ => by
              rw [Fin.eq_zero r₀]; simp }
        rw [← Equiv.sum_comp e1]
        simp only [e1, Equiv.coe_fn_mk, sub_add_cancel]
        rw [cyclicProd_sum, Matrix.trace_sum]
      rw [hregroup0]
      -- Define shift action on `Θ0 := (ZMod n → Fin M) × (ZMod n → Fin L)`.
      let Θ0 := (ZMod n → Fin M) × (ZMod n → Fin L)
      let σ0 : Θ0 ≃ Θ0 :=
        { toFun := fun ⟨a, l⟩ => (fun j => a (j + 1), fun j => l (j + 1))
          invFun := fun ⟨a, l⟩ => (fun j => a (j - 1), fun j => l (j - 1))
          left_inv := fun ⟨a, l⟩ => Prod.ext (funext fun j => by simp) (funext fun j => by simp)
          right_inv := fun ⟨a, l⟩ => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
      have hσ0 : ∀ θ : Θ0, σ0^[p ^ r] θ = θ := by
        have hiter : ∀ (u₀ : ℕ) (θ : Θ0), σ0^[u₀] θ =
            (fun j => θ.1 (j + (u₀ : ZMod n)), fun j => θ.2 (j + (u₀ : ZMod n))) := by
          intro u₀
          induction u₀ with
          | zero => intro θ; simp
          | succ u₀ ih =>
            intro θ
            rw [Function.iterate_succ_apply', ih θ]
            apply Prod.ext
            · funext j; exact congrArg θ.1 (show j + 1 + (u₀ : ZMod n) = j + ((u₀ + 1 : ℕ) : ZMod n) by push_cast; ring)
            · funext j; exact congrArg θ.2 (show j + 1 + (u₀ : ZMod n) = j + ((u₀ + 1 : ℕ) : ZMod n) by push_cast; ring)
        rintro ⟨a, l⟩
        rw [hiter (p ^ r) (a, l)]
        have hn0 : ((p ^ r : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
        simp only [hn0, add_zero]
      -- First replacement: `∑ i, mat (Rmul (hMap (a j) (a (j-1)) (l (j-1)) (b i))) * mat (Fop (a j) (l j) i)`
      --  ≡ `mat (Lmul (eΓ (l j))) * mat (Hop (a j) (a (j-1)) (l (j-1)) (v (a j)))`!
      let C1 : ZMod n → Θ0 → Matrix (Fin L) (Fin L) O := fun j θ =>
        mat (Lmul (eΓ (θ.2 j))) * mat (Hop (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (v (θ.1 j)))
      let C2 : ZMod n → Θ0 → Matrix (Fin L) (Fin L) O := fun j θ =>
        ∑ i : Fin d,
          mat (Rmul (hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i))) *
          mat (Fop (θ.1 j) (θ.2 j) i)
      have hC1 : ∀ j θ, C1 j (σ0 θ) = C1 (j + 1) θ := fun j ⟨a, l⟩ => by
        dsimp only [C1, σ0, Equiv.coe_fn_mk]
        rw [show j - 1 + 1 = j + 1 - 1 by ring]
      have hC2 : ∀ j θ, C2 j (σ0 θ) = C2 (j + 1) θ := fun j ⟨a, l⟩ => by
        dsimp only [C2, σ0, Equiv.coe_fn_mk]
        rw [show j - 1 + 1 = j + 1 - 1 by ring]
      have hcongC : ∀ j θ r₁ r₂, red.toRingHom (C1 j θ r₁ r₂) = red.toRingHom (C2 j θ r₁ r₂) := by
        intro j θ r₁ r₂
        have h1 : (C1 j θ).map red.toRingHom =
            LinearMap.toMatrix eΓ eΓ ((Lmul (eΓ (θ.2 j))).comp (Hop (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (v (θ.1 j)))) := by
          rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
          ext u₁ u₂; simp [C1, Matrix.mul_apply, map_sum, map_mul]
        have h2 : (C2 j θ).map red.toRingHom =
            LinearMap.toMatrix eΓ eΓ (∑ i : Fin d,
              (Rmul (hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i))).comp (Fop (θ.1 j) (θ.2 j) i)) := by
          rw [map_sum]; ext u₁ u₂
          simp only [C2, Matrix.map_apply, Matrix.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hm : ((mat (Rmul (hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i))) *
                mat (Fop (θ.1 j) (θ.2 j) i)).map red.toRingHom) u₁ u₂ =
              LinearMap.toMatrix eΓ eΓ
                ((Rmul (hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i))).comp (Fop (θ.1 j) (θ.2 j) i)) u₁ u₂ := by
            rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
            simp [Matrix.mul_apply, map_sum, map_mul]
          exact hm
        have hlin : (Lmul (eΓ (θ.2 j))).comp (Hop (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (v (θ.1 j))) =
            ∑ i : Fin d, (Rmul (hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i))).comp (Fop (θ.1 j) (θ.2 j) i) := by
          apply LinearMap.ext; intro γ
          rw [LinearMap.sum_apply]
          change eΓ (θ.2 j) * hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (MulOpposite.op γ • v (θ.1 j)) =
            ∑ i : Fin d, (eΓ (θ.2 j) * h i (MulOpposite.op γ • v (θ.1 j))) *
              hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i)
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          have hterm : ∀ i : Fin d,
              h i (MulOpposite.op γ • v (θ.1 j)) * hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (b i) =
                hMap (θ.1 j) (θ.1 (j - 1)) (θ.2 (j - 1)) (h i (MulOpposite.op γ • v (θ.1 j)) • b i) := fun i => by
            rw [(hMap _ _ _).map_smul]; rfl
          simp_rw [hterm, ← map_sum, hbh]
        have hmat_eq : (C1 j θ).map red.toRingHom = (C2 j θ).map red.toRingHom := by rw [h1, h2, hlin]
        exact congrFun (congrFun hmat_eq r₁) r₂
      have hrep1 := cyclic_replacement red σ0 hσ0 C1 C2 hC1 hC2 hcongC
      have hsum_C2 : (∑ a : ZMod n → Fin M, ∑ l : ZMod n → Fin L,
            Matrix.trace (cyclicProd (fun j : ZMod n =>
              ∑ i : Fin d,
                mat (Rmul (hMap (a j) (a (j - 1)) (l (j - 1)) (b i))) *
                mat (Fop (a j) (l j) i)))) =
          ∑ θ : Θ0, Matrix.trace (cyclicProd (fun j => C2 j θ)) := by
        symm; exact Fintype.sum_prod_type _
      rw [hsum_C2, hrep1]
      -- Regroup `C1`: `Lmul (eΓ (θ.2 j)) * Hop (θ.1 j) (θ.1 (j-1)) (θ.2 (j-1)) (v (θ.1 j))`
      --  → `Hop (θ.1 (j+1)) (θ.1 j) (θ.2 j) (v (θ.1 (j+1))) * Lmul (eΓ (θ.2 j))`!
      have hregC1 : ∀ θ : Θ0,
          Matrix.trace (cyclicProd (fun j => C1 j θ)) =
            Matrix.trace (cyclicProd (fun j =>
              mat (Hop (θ.1 (j + 1)) (θ.1 j) (θ.2 j) (v (θ.1 (j + 1)))) *
              mat (Lmul (eΓ (θ.2 j))))) := fun θ => by
        rw [trace_cyclicProd_mul_regroup (pow_pos hp.pos r)]
        congr 1; congr 1; funext j
        have hsub : j + 1 - 1 = j := by ring
        rw [hsub]
      rw [Finset.sum_congr rfl fun θ _ => hregC1 θ]
      -- Second replacement: replace `mat (Hop ...) * mat (Lmul (eΓ (θ.2 j)))` by `mat (ATblk ...)`!
      let ATterm (a c : Fin M) (l : Fin L) : Γ →ₗ[k] Γ :=
        (Hop a c l (v a)).comp (Lmul (eΓ l))
      let D1 : ZMod n → Θ0 → Matrix (Fin L) (Fin L) O := fun j θ =>
        mat (ATterm (θ.1 (j + 1)) (θ.1 j) (θ.2 j))
      let D2 : ZMod n → Θ0 → Matrix (Fin L) (Fin L) O := fun j θ =>
        mat (Hop (θ.1 (j + 1)) (θ.1 j) (θ.2 j) (v (θ.1 (j + 1)))) * mat (Lmul (eΓ (θ.2 j)))
      have hD1 : ∀ j θ, D1 j (σ0 θ) = D1 (j + 1) θ := fun j ⟨a, l⟩ => rfl
      have hD2 : ∀ j θ, D2 j (σ0 θ) = D2 (j + 1) θ := fun j ⟨a, l⟩ => rfl
      have hcongD : ∀ j θ r₁ r₂, red.toRingHom (D1 j θ r₁ r₂) = red.toRingHom (D2 j θ r₁ r₂) := by
        intro j θ r₁ r₂
        have hmat_eq : (D1 j θ).map red.toRingHom = (D2 j θ).map red.toRingHom := by
          rw [hmat_red]
          have h2 : (D2 j θ).map red.toRingHom =
              LinearMap.toMatrix eΓ eΓ (ATterm (θ.1 (j + 1)) (θ.1 j) (θ.2 j)) := by
            rw [LinearMap.toMatrix_comp eΓ eΓ eΓ, ← hmat_red, ← hmat_red]
            ext u₁ u₂; simp [D2, Matrix.mul_apply, map_sum, map_mul]
          exact h2.symm
        exact congrFun (congrFun hmat_eq r₁) r₂
      rw [cyclic_replacement red σ0 hσ0 D1 D2 hD1 hD2 hcongD]
      -- Assemble `∑ θ, tr(cyclicProd (D1 · θ)) = poweredTrace red AT` via `trace_pow_block_eq_sum_cyclicProd`!
      rw [Fintype.sum_prod_type]
      have hsum_l : ∀ a : ZMod n → Fin M,
          ∑ l : ZMod n → Fin L, Matrix.trace (cyclicProd (fun j => D1 j (a, l))) =
            Matrix.trace (cyclicProd (fun j => ∑ l : Fin L, mat (ATterm (a (j + 1)) (a j) l))) := fun a => by
        rw [cyclicProd_sum, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun a _ => hsum_l a]
      let blkT (a c : Fin M) : Matrix (Fin L) (Fin L) O := ∑ l : Fin L, mat (ATterm a c l)
      rw [← trace_pow_block_eq_sum_cyclicProd n blkT]
      let eMT : Fin M × Fin L ≃ Fin (M * L) := finProdFinEquiv
      let bT : Module.Basis (Fin (M * L)) k (Fin M → Γ) :=
        Module.Basis.ofEquivFun
          { toFun := fun x p => eΓ.repr (x (eMT.symm p).1) (eMT.symm p).2
            invFun := fun f a => ∑ r₀ : Fin L, f (eMT (a, r₀)) • eΓ r₀
            left_inv := fun x => funext fun a => by
              simp only [Equiv.symm_apply_apply]; exact eΓ.sum_repr (x a)
            right_inv := fun f => funext fun p => by
              obtain ⟨⟨a, r₀⟩, rfl⟩ := eMT.surjective p
              simp only [Equiv.symm_apply_apply, map_sum, map_smul, finsupp_sum_apply,
                Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
              rw [Finset.sum_eq_single r₀]
              · simp
              · intro r₁ _ hr₁; simp [Finsupp.single_eq_of_ne hr₁.symm]
              · intro h; exact absurd (Finset.mem_univ r₀) h
            map_add' := fun x₁ x₂ => funext fun p => by simp
            map_smul' := fun s x => funext fun p => by simp }
      let fullT : Matrix (Fin (M * L)) (Fin (M * L)) O :=
        Matrix.of fun r₁ r₂ => blkT (eMT.symm r₁).1 (eMT.symm r₂).1 (eMT.symm r₁).2 (eMT.symm r₂).2
      have hfullT_red : fullT.map red.toRingHom = LinearMap.toMatrix bT bT AT := by
        ext r₁ r₂
        obtain ⟨⟨a, u₁⟩, rfl⟩ := eMT.surjective r₁
        obtain ⟨⟨c, u₂⟩, rfl⟩ := eMT.surjective r₂
        rw [LinearMap.toMatrix_apply]
        have hb : bT (eMT (c, u₂)) = Pi.single c (eΓ u₂) := by
          apply bT.repr.injective
          ext p₀
          rw [bT.repr_self]
          obtain ⟨⟨c₀, r₀⟩, rfl⟩ := eMT.surjective p₀
          change Finsupp.single (eMT (c, u₂)) (1 : k) (eMT (c₀, r₀)) =
            eΓ.repr (Pi.single (M := fun _ : Fin M => Γ) c (eΓ u₂) (eMT.symm (eMT (c₀, r₀))).1)
              (eMT.symm (eMT (c₀, r₀))).2
          simp only [Equiv.symm_apply_apply]
          by_cases hcc : c₀ = c
          · subst hcc
            simp only [Pi.single_eq_same, Module.Basis.repr_self]
            by_cases hur : u₂ = r₀
            · subst hur; simp
            · have hne : eMT (c₀, u₂) ≠ eMT (c₀, r₀) := fun h => hur (Prod.mk.inj (eMT.injective h)).2
              rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hur)]
          · have hneB : eMT (c, u₂) ≠ eMT (c₀, r₀) := fun h => hcc (Prod.mk.inj (eMT.injective h)).1.symm
            rw [Pi.single_eq_of_ne hcc, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne hneB.symm]
        rw [hb]
        have hrepr : bT.repr (AT (Pi.single c (eΓ u₂))) (eMT (a, u₁)) =
            eΓ.repr (AT (Pi.single c (eΓ u₂)) a) u₁ := by
          change eΓ.repr _ (eMT.symm (eMT (a, u₁))).2 = _; simp
        rw [hrepr]
        have hAT_sing : AT (Pi.single c (eΓ u₂)) a = ∑ l : Fin L, ATterm a c l (eΓ u₂) := by
          change ∑ c' : Fin M, ∑ l : Fin L,
            hMap a c' l (MulOpposite.op (eΓ l * Pi.single (M := fun _ : Fin M => Γ) c (eΓ u₂) c') • v a) = _
          rw [Finset.sum_eq_single c]
          · simp [ATterm, Hop, Lmul]
          · intro c' _ hc'; simp [Pi.single_eq_of_ne hc']
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [hAT_sing, map_sum]
        simp only [fullT, Matrix.map_apply, Matrix.of_apply, blkT, Equiv.symm_apply_apply,
          Matrix.sum_apply, map_sum, finsupp_sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hm := congrFun (congrFun (hmat_red (ATterm a c l)) u₁) u₂
        simpa [LinearMap.toMatrix_apply] using hm
      exact (poweredTrace_eq_trace_pow red bT AT fullT hfullT_red).symm
    rw [hZ_top, hZ_chain, hZ_bot]

end PoweredClosingLemma

/-! ### 3. Powered stable invariance on `CyclicForms` and `chSubCyclic` -/

section PoweredStableInvariance

variable {p r : ℕ} [Fact p.Prime] {O k : Type u} [CommRing O] [Field k]
variable {Γ : Type u} [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]

omit [Module.Finite k Γ] in
/-- Abstract conjugation invariance of `poweredTrace` on `CyclicForms` along a `BimodEquiv`,
kept parametric in `Y₁, Y₂` to avoid unfolding `BimodPow` during typechecking. -/
private theorem poweredTrace_cyclicForms_conj
    (red : PrimePowerReduction p r O k)
    {Y₁ Y₂ : Type u}
    [AddCommGroup Y₁] [Module k Y₁] [Module Γ Y₁] [Module Γᵐᵒᵖ Y₁]
    [SMulCommClass Γ Γᵐᵒᵖ Y₁] [IsScalarTower k Γ Y₁] [IsScalarTower k Γᵐᵒᵖ Y₁] [Module.Finite k Y₁]
    [AddCommGroup Y₂] [Module k Y₂] [Module Γ Y₂] [Module Γᵐᵒᵖ Y₂]
    [SMulCommClass Γ Γᵐᵒᵖ Y₂] [IsScalarTower k Γ Y₂] [IsScalarTower k Γᵐᵒᵖ Y₂] [Module.Finite k Y₂]
    (e : BimodEquiv Γ Y₂ Y₁)
    (T₁ : CyclicForms k Γ Y₁ →ₗ[k] CyclicForms k Γ Y₁)
    (T₂ : CyclicForms k Γ Y₂ →ₗ[k] CyclicForms k Γ Y₂)
    (hconj : T₂.comp (CyclicForms.pullback e.toBimodHom) =
      (CyclicForms.pullback e.toBimodHom).comp T₁) :
    poweredTrace (V := ↥(CyclicForms k Γ Y₁)) red T₁ =
      poweredTrace (V := ↥(CyclicForms k Γ Y₂)) red T₂ := by
  let eH : CyclicForms k Γ Y₁ ≃ₗ[k] CyclicForms k Γ Y₂ :=
    LinearEquiv.ofLinearMap
      (CyclicForms.pullback e.toBimodHom)
      (CyclicForms.pullback e.symm.toBimodHom)
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun z => congrArg φ.1 (e.left_inv z)))
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => congrArg φ.1 (e.right_inv w)))
  have hT2 : T₂ = (eH.toLinearMap.comp T₁).comp eH.symm.toLinearMap := by
    apply LinearMap.ext; intro φ
    have h1 := LinearMap.congr_fun hconj (eH.symm φ)
    change T₂ (eH (eH.symm φ)) = eH (T₁ (eH.symm φ)) at h1
    rwa [eH.apply_symm_apply] at h1
  rw [hT2]
  exact (poweredTrace_conj red eH T₁).symm

omit [Module.Finite k Γ] in
/-- Abstract conjugation invariance of `poweredTrace` on `chSubCyclic` along a `BimodEquiv`,
kept parametric in `Y₁, Y₂` to avoid unfolding `BimodPow` during typechecking. -/
private theorem poweredTrace_chSubCyclic_conj
    (red : PrimePowerReduction p r O k)
    {Y₁ Y₂ : Type u}
    [AddCommGroup Y₁] [Module k Y₁] [Module Γ Y₁] [Module Γᵐᵒᵖ Y₁]
    [SMulCommClass Γ Γᵐᵒᵖ Y₁] [IsScalarTower k Γ Y₁] [IsScalarTower k Γᵐᵒᵖ Y₁] [Module.Finite k Y₁]
    [AddCommGroup Y₂] [Module k Y₂] [Module Γ Y₂] [Module Γᵐᵒᵖ Y₂]
    [SMulCommClass Γ Γᵐᵒᵖ Y₂] [IsScalarTower k Γ Y₂] [IsScalarTower k Γᵐᵒᵖ Y₂] [Module.Finite k Y₂]
    (e : BimodEquiv Γ Y₂ Y₁)
    (T₁ : CyclicForms k Γ Y₁ →ₗ[k] CyclicForms k Γ Y₁)
    (hT₁ : ∀ φ ∈ chSubCyclic k Γ Y₁, T₁ φ ∈ chSubCyclic k Γ Y₁)
    (T₂ : CyclicForms k Γ Y₂ →ₗ[k] CyclicForms k Γ Y₂)
    (hT₂ : ∀ φ ∈ chSubCyclic k Γ Y₂, T₂ φ ∈ chSubCyclic k Γ Y₂)
    (hconj : T₂.comp (CyclicForms.pullback e.toBimodHom) =
      (CyclicForms.pullback e.toBimodHom).comp T₁) :
    poweredTrace (V := ↥(chSubCyclic k Γ Y₂)) red (T₂.restrict hT₂) =
      poweredTrace (V := ↥(chSubCyclic k Γ Y₁)) red (T₁.restrict hT₁) := by
  let eCh : chSubCyclic k Γ Y₁ ≃ₗ[k] chSubCyclic k Γ Y₂ :=
    LinearEquiv.ofLinearMap
      ((CyclicForms.pullback e.toBimodHom).restrict (fun _ h => pullback_mem_chSubCyclic _ h))
      ((CyclicForms.pullback e.symm.toBimodHom).restrict (fun _ h => pullback_mem_chSubCyclic _ h))
      (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun z => congrArg φ.1 (e.left_inv z))))
      (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun w => congrArg φ.1 (e.right_inv w))))
  have hT2 : T₂.restrict hT₂ = (eCh.toLinearMap.comp (T₁.restrict hT₁)).comp eCh.symm.toLinearMap := by
    apply LinearMap.ext; intro φ; apply Subtype.ext
    have h1 := LinearMap.congr_fun hconj (eCh.symm φ).1
    change T₂ (eCh (eCh.symm φ)).1 = (eCh ((T₁.restrict hT₁) (eCh.symm φ))).1 at h1
    rwa [eCh.apply_symm_apply] at h1
  rw [hT2]
  exact poweredTrace_conj red eCh (T₁.restrict hT₁)

/-- Abstract invariant-subspace difference lemma for `poweredTrace`. -/
private theorem poweredTrace_sub_restrict_eq_of_add_mem
    (red : PrimePowerReduction p r O k)
    (V₁ V₂ : Type u) [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    (S₁ : Submodule k V₁) (S₂ : Submodule k V₂)
    (T₁ T₁' gT₁ : V₁ →ₗ[k] V₁) (R₁ R₁' gR₁ : V₂ →ₗ[k] V₂)
    (hT_eq : T₁' = T₁ + gT₁) (hR_eq : R₁' = R₁ + gR₁)
    (hT₁ : ∀ x ∈ S₁, T₁ x ∈ S₁) (hT₁' : ∀ x ∈ S₁, T₁' x ∈ S₁)
    (hgT₁ : ∀ x, gT₁ x ∈ S₁)
    (hR₁ : ∀ x ∈ S₂, R₁ x ∈ S₂) (hR₁' : ∀ x ∈ S₂, R₁' x ∈ S₂)
    (hgR₁ : ∀ x, gR₁ x ∈ S₂)
    (hH : poweredTrace red T₁' - poweredTrace red R₁' = poweredTrace red T₁ - poweredTrace red R₁) :
    poweredTrace red (T₁'.restrict hT₁') - poweredTrace red (R₁'.restrict hR₁') =
      poweredTrace red (T₁.restrict hT₁) - poweredTrace red (R₁.restrict hR₁) := by
  have h1 := poweredTrace_invariant_subspace red T₁' S₁ hT₁'
  have h2 := poweredTrace_invariant_subspace red T₁ S₁ hT₁
  have h3 := poweredTrace_invariant_subspace red R₁' S₂ hR₁'
  have h4 := poweredTrace_invariant_subspace red R₁ S₂ hR₁
  have hQT : S₁.mapQ S₁ T₁' (fun x hx => Submodule.mem_comap.mpr (hT₁' x hx)) =
      S₁.mapQ S₁ T₁ (fun x hx => Submodule.mem_comap.mpr (hT₁ x hx)) := by
    apply Submodule.linearMap_qext; apply LinearMap.ext; intro x
    change S₁.mkQ (T₁' x) = S₁.mkQ (T₁ x)
    rw [hT_eq, LinearMap.add_apply, map_add]
    simp only [Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero S₁).mpr (hgT₁ x), add_zero]
  have hQR : S₂.mapQ S₂ R₁' (fun x hx => Submodule.mem_comap.mpr (hR₁' x hx)) =
      S₂.mapQ S₂ R₁ (fun x hx => Submodule.mem_comap.mpr (hR₁ x hx)) := by
    apply Submodule.linearMap_qext; apply LinearMap.ext; intro x
    change S₂.mkQ (R₁' x) = S₂.mkQ (R₁ x)
    rw [hR_eq, LinearMap.add_apply, map_add]
    simp only [Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero S₂).mpr (hgR₁ x), add_zero]
  rw [h1, h2, h3, h4, hQT, hQR] at hH
  linear_combination hH

/-- Abstract rectangular cyclicity on `chSubCyclic` subspaces. -/
private theorem poweredTrace_restrict_comp_comm
    (red : PrimePowerReduction p r O k)
    (V W : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (SV : Submodule k V) (SW : Submodule k W)
    (A : V →ₗ[k] W) (hA : ∀ x ∈ SV, A x ∈ SW)
    (B : W →ₗ[k] V) (hB : ∀ y ∈ SW, B y ∈ SV)
    (T₁ : W →ₗ[k] W) (hT₁ : ∀ y ∈ SW, T₁ y ∈ SW) (h1 : T₁ = A.comp B)
    (T₂ : V →ₗ[k] V) (hT₂ : ∀ x ∈ SV, T₂ x ∈ SV) (h2 : T₂ = B.comp A) :
    poweredTrace red (T₁.restrict hT₁) = poweredTrace red (T₂.restrict hT₂) := by
  let AR : SV →ₗ[k] SW := A.restrict (fun x hx => hA x hx)
  let BR : SW →ₗ[k] SV := B.restrict (fun y hy => hB y hy)
  have hR1 : T₁.restrict hT₁ = AR.comp BR := by
    apply LinearMap.ext; intro ⟨y, hy⟩; apply Subtype.ext
    exact LinearMap.congr_fun h1 y
  have hR2 : T₂.restrict hT₂ = BR.comp AR := by
    apply LinearMap.ext; intro ⟨x, hx⟩; apply Subtype.ext
    exact LinearMap.congr_fun h2 x
  rw [hR1, hR2, poweredTrace_comp_comm red BR AR]

/-- Standalone conjugation step for block-compressed `rotPowOp`, avoiding `subst` in a large context. -/
private theorem poweredTrace_blockComp_rotPowOp_eq
    {u : ℕ} {O' : Type u} [CommRing O'] (red : PrimePowerReduction p u O' k)
    {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (d' q' m' n : ℕ) (hm : m' = q') (hn : (d' + 1) * (q' + 1) = n)
    (word : Fin (d' + 1) → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) :
    poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (n - 1 + 1)) X))) red
        ((List.finRange (d' + 1)).foldl (fun acc i => (rotPowOp (n - 1) (word i)).comp acc) LinearMap.id) =
      poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ (BimodPow k Γ B (d' + 1)) (m' + 1)) X))) red
        (rotPowOp m' (blockComp (d' + 1) word)) := by
  subst hm; subst hn
  have h1 : (d' + 1) * (m' + 1) - 1 + 1 = (d' + 1) * (m' + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos d') (Nat.succ_pos m'))
  let eCast : BimodEquiv Γ (BimodPow k Γ B ((d' + 1) * (m' + 1)))
      (BimodPow k Γ B ((d' + 1) * (m' + 1) - 1 + 1)) :=
    bimodPowCast h1.symm
  let e : BimodEquiv Γ (BalancedTensor k Γ (BimodPow k Γ (BimodPow k Γ B (d' + 1)) (m' + 1)) X)
      (BalancedTensor k Γ (BimodPow k Γ B ((d' + 1) * (m' + 1) - 1 + 1)) X) :=
    bimodTensorEquiv ((BimodPow.powMulEquiv k Γ B (d' + 1) (m' + 1)).trans eCast) (BimodEquiv.refl X)
  exact poweredTrace_cyclicForms_conj red e _ _ (rotPowOp_blockComp_conj (k := k) (Γ := Γ) d' m' word)

/-- Shift action of `Multiplicative (ZMod n)` on nonempty subsets of `ZMod n`. -/
@[instance_reducible]
private def shiftSetAction (n : ℕ) :
    MulAction (Multiplicative (ZMod n)) { S : Finset (ZMod n) // S.Nonempty } where
  smul a S := ⟨S.1.image (fun j => j - Multiplicative.toAdd a), S.2.image _⟩
  one_smul := fun ⟨S, hS⟩ => Subtype.ext (by
    ext j
    change j ∈ S.image (fun i => i - Multiplicative.toAdd (1 : Multiplicative (ZMod n))) ↔ j ∈ S
    simp)
  mul_smul := fun a₁ a₂ ⟨S, hS⟩ => Subtype.ext (by
    ext j
    change j ∈ S.image (fun i => i - Multiplicative.toAdd (a₁ * a₂)) ↔
      j ∈ (S.image (fun i => i - Multiplicative.toAdd a₂)).image (fun i => i - Multiplicative.toAdd a₁)
    simp only [Finset.mem_image, toAdd_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - Multiplicative.toAdd a₂, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩)

/-- Pure matrix orbit-decomposition lemma for `tr((A + B)^(p^r)) - tr(A^(p^r))`,
kept separate from bimodule types for fast elaboration. -/
private theorem trace_add_pow_sub_eq_of_orbit_eq
    (p r : ℕ) [Fact p.Prime] {O : Type u} [CommRing O]
    {d₁ d₂ : ℕ} (AT BT : Matrix (Fin d₁) (Fin d₁) O) (AR BR : Matrix (Fin d₂) (Fin d₂) O)
    (horb_match : ∀ (S₀ : Finset (ZMod (p ^ r))), S₀.Nonempty →
      ∀ (u d qPow : ℕ), u ≤ r → d = p ^ (r - u) → qPow = p ^ u →
        (∀ j : ZMod (p ^ r), j + (d : ZMod (p ^ r)) ∈ S₀ ↔ j ∈ S₀) →
        ((p : O) ^ (r - u)) * Matrix.trace (((List.finRange d).foldl
          (fun acc (i : Fin d) => (if (i.val : ZMod (p ^ r)) ∈ S₀ then BT else AT) * acc) 1) ^ qPow) =
        ((p : O) ^ (r - u)) * Matrix.trace (((List.finRange d).foldl
          (fun acc (i : Fin d) => (if (i.val : ZMod (p ^ r)) ∈ S₀ then BR else AR) * acc) 1) ^ qPow)) :
    Matrix.trace ((AT + BT) ^ (p ^ r)) - Matrix.trace (AT ^ (p ^ r)) =
      Matrix.trace ((AR + BR) ^ (p ^ r)) - Matrix.trace (AR ^ (p ^ r)) := by
  classical
  have hp : p.Prime := Fact.out
  let n := p ^ r
  have hn_pos : 0 < n := pow_pos hp.pos r
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hexp : ∀ {d₀ : ℕ} (A B : Matrix (Fin d₀) (Fin d₀) O),
      Matrix.trace ((A + B) ^ n) - Matrix.trace (A ^ n) =
        ∑ S : { S : Finset (ZMod n) // S.Nonempty },
          Matrix.trace (cyclicProd (fun j => if j ∈ S.1 then B else A)) := by
    intro d₀ A B
    rw [← cyclicProd_const (A + B), ← cyclicProd_const A, cyclicProd_add, Matrix.trace_sum]
    have hsplit : (Finset.univ : Finset (Finset (ZMod n))) =
        insert ∅ ((Finset.univ : Finset (Finset (ZMod n))).filter Finset.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        ← Finset.ne_empty_iff_nonempty, true_iff]
      exact em (S = ∅)
    conv_lhs => rw [hsplit, Finset.sum_insert (by simp)]
    have hempty : (fun j : ZMod n => if j ∈ (∅ : Finset (ZMod n)) then B else A) = fun _ => A := by
      funext j; simp
    rw [hempty, add_sub_cancel_left]
    exact Finset.sum_subtype (p := fun S : Finset (ZMod n) => S.Nonempty)
      (Finset.univ.filter Finset.Nonempty) (fun S => by simp)
      (fun S => Matrix.trace (cyclicProd (fun j => if j ∈ S then B else A)))
  rw [hexp AT BT, hexp AR BR]
  let Xset := { S : Finset (ZMod n) // S.Nonempty }
  let shiftSet (a : ZMod n) (S : Finset (ZMod n)) : Finset (ZMod n) := S.image (fun j => j - a)
  have hshift_mem : ∀ a S j, j ∈ shiftSet a S ↔ j + a ∈ S := fun a S j => by
    simp only [shiftSet, Finset.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨j + a, h, by simp⟩⟩
  let G := Multiplicative (ZMod n)
  let _ : MulAction G Xset := shiftSetAction n
  let orbRel := MulAction.orbitRel G Xset
  have : DecidableEq (Quotient orbRel) := Classical.decEq _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk orbRel) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk orbRel) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h S₀ =>
    have hconst_pt : ∀ {d₀ : ℕ} (A B : Matrix (Fin d₀) (Fin d₀) O) (S : Xset),
        Quotient.mk orbRel S = Quotient.mk orbRel S₀ →
          Matrix.trace (cyclicProd (fun j : ZMod n => if j ∈ S.1 then B else A)) =
            Matrix.trace (cyclicProd (fun j : ZMod n => if j ∈ S₀.1 then B else A)) := by
      intro d₀ A B S hS
      obtain ⟨a, rfl⟩ : orbRel.r S S₀ := Quotient.exact hS
      let M₀ : ZMod n → Matrix (Fin d₀) (Fin d₀) O := fun i => if i ∈ S₀.1 then B else A
      have hfun : (fun j : ZMod n => if j ∈ (a • S₀).1 then B else A) =
          fun j => M₀ (j + ((Multiplicative.toAdd a).val : ZMod n)) := by
        funext j
        have : j ∈ (a • S₀).1 ↔ j + ((Multiplicative.toAdd a).val : ZMod n) ∈ S₀.1 := by
          change j ∈ shiftSet (Multiplicative.toAdd a) S₀.1 ↔ _
          rw [hshift_mem, ZMod.natCast_zmod_val]
        simp only [M₀, this]
      rw [hfun]
      exact trace_cyclicProd_shift_add hn_pos M₀ (Multiplicative.toAdd a).val
    rw [Finset.sum_congr rfl fun S hS => hconst_pt AT BT S (Finset.mem_filter.mp hS).2,
      Finset.sum_congr rfl fun S hS => hconst_pt AR BR S (Finset.mem_filter.mp hS).2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_fiber : (Finset.univ.filter (fun y : Xset => Quotient.mk orbRel y = Quotient.mk orbRel S₀)).card =
        Fintype.card (MulAction.orbit G S₀) := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      refine Equiv.subtypeEquivRight fun y => ?_
      change Quotient.mk orbRel y = Quotient.mk orbRel S₀ ↔ orbRel.r y S₀
      exact Quotient.eq (r := orbRel)
    rw [hcard_fiber]
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G S₀
    have hcardG : Fintype.card G = p ^ r :=
      (Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod (p ^ r))).trans (ZMod.card (p ^ r))
    rw [hcardG] at horb
    have hstab_dvd : Fintype.card (MulAction.stabilizer G S₀) ∣ p ^ r :=
      ⟨Fintype.card (MulAction.orbit G S₀), by linarith⟩
    obtain ⟨u, hu_le, hu_eq⟩ := (Nat.dvd_prime_pow hp).mp hstab_dvd
    have horb_eq : Fintype.card (MulAction.orbit G S₀) = p ^ (r - u) := by
      rw [hu_eq] at horb
      have h1 : Fintype.card (MulAction.orbit G S₀) * p ^ u = p ^ (r - u) * p ^ u := by
        rw [horb, ← pow_add, Nat.sub_add_cancel hu_le]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos u) h1
    rw [horb_eq, Nat.cast_pow]
    let d := p ^ (r - u)
    let qPow := p ^ u
    have hd_pos : 0 < d := pow_pos hp.pos (r - u)
    have hq_pos : 0 < qPow := pow_pos hp.pos u
    have hdq : d * qPow = n := by rw [← pow_add, Nat.sub_add_cancel hu_le]
    have hper : ∀ j : ZMod n, j + (d : ZMod n) ∈ S₀.1 ↔ j ∈ S₀.1 := by
      let H := MulAction.stabilizer G S₀
      let K : Subgroup G :=
        { carrier := {x | (qPow : ℕ) • Multiplicative.toAdd x = 0}
          mul_mem' := fun {x y} hx hy => by
            change qPow • (Multiplicative.toAdd x + Multiplicative.toAdd y) = 0
            rw [smul_add, hx, hy, add_zero]
          one_mem' := by change qPow • (0 : ZMod n) = 0; simp
          inv_mem' := fun {x} hx => by
            change qPow • (-Multiplicative.toAdd x) = 0
            rw [smul_neg, hx, neg_zero] }
      have hH_le_K : H ≤ K := fun x hx => by
        have hpow : (⟨x, hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
        rw [hu_eq] at hpow
        have hval : x ^ qPow = 1 := congrArg Subtype.val hpow
        have hadd : Multiplicative.toAdd (x ^ qPow) = Multiplicative.toAdd (1 : G) :=
          congrArg Multiplicative.toAdd hval
        change qPow • Multiplicative.toAdd x = 0
        rwa [toAdd_pow, toAdd_one] at hadd
      have hcardK : Fintype.card K = qPow := by
        let eK : Fin qPow ≃ K :=
          { toFun := fun t => ⟨Multiplicative.ofAdd ((t.val * d : ℕ) : ZMod n), by
              change qPow • ((t.val * d : ℕ) : ZMod n) = 0
              rw [nsmul_eq_mul, ← Nat.cast_mul]
              have hmul : qPow * (t.val * d) = t.val * n := by rw [← hdq]; ring
              rw [hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
            invFun := fun ⟨x, hx⟩ =>
              ⟨(Multiplicative.toAdd x).val / d, by
                have hlt : (Multiplicative.toAdd x).val < d * qPow := hdq.symm ▸ ZMod.val_lt _
                exact Nat.div_lt_of_lt_mul (by linarith)⟩
            left_inv := fun t => by
              apply Fin.ext
              have hlt : t.val * d < n := by
                rw [← hdq]
                exact (Nat.mul_comm t.val d ▸ Nat.mul_lt_mul_of_pos_left t.isLt hd_pos)
              change (((t.val * d : ℕ) : ZMod n)).val / d = t.val
              rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hd_pos]
            right_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              apply Multiplicative.toAdd.injective
              change (((Multiplicative.toAdd x).val / d * d : ℕ) : ZMod n) = Multiplicative.toAdd x
              have h0 : (qPow * (Multiplicative.toAdd x).val : ZMod n) = 0 := by
                have h1 : qPow • Multiplicative.toAdd x = 0 := hx
                rw [nsmul_eq_mul] at h1
                rwa [ZMod.natCast_zmod_val]
              have hdvd : n ∣ qPow * (Multiplicative.toAdd x).val := by
                rw [← ZMod.natCast_eq_zero_iff]
                simpa [Nat.cast_mul] using h0
              have hd_dvd : d ∣ (Multiplicative.toAdd x).val := by
                have hdvd' : qPow * d ∣ qPow * (Multiplicative.toAdd x).val := by
                  rwa [Nat.mul_comm, hdq]
                exact Nat.dvd_of_mul_dvd_mul_left hq_pos hdvd'
              rw [Nat.div_mul_cancel hd_dvd, ZMod.natCast_zmod_val] }
        exact (Fintype.card_congr eK.symm).trans (Fintype.card_fin qPow)
      have hH_eq_K : H = K := by
        apply SetLike.ext; intro x
        have hcard_K' : Fintype.card ↥(K : Set G) = qPow := by convert hcardK
        have hcard_H' : Fintype.card ↥(H : Set G) = qPow := by convert hu_eq
        have hfin : (H : Set G).toFinset = (K : Set G).toFinset :=
          Finset.eq_of_subset_of_card_le (fun y hy => by
            simp only [Set.mem_toFinset, SetLike.mem_coe] at hy ⊢; exact hH_le_K hy)
            (by rw [Set.toFinset_card, Set.toFinset_card, hcard_K', hcard_H'])
        have hmem := Finset.ext_iff.mp hfin x
        simpa using hmem
      have hd_mem_K : Multiplicative.ofAdd (d : ZMod n) ∈ K := by
        change qPow • (d : ZMod n) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm, hdq, ZMod.natCast_self]
      have hd_mem_H : Multiplicative.ofAdd (d : ZMod n) ∈ H := hH_eq_K ▸ hd_mem_K
      have hfix : shiftSet (d : ZMod n) S₀.1 = S₀.1 := congrArg Subtype.val hd_mem_H
      intro j
      rw [← hshift_mem (d : ZMod n) S₀.1 j, hfix]
    have hcyclic_periodic : ∀ {d₀ : ℕ} (M : ZMod n → Matrix (Fin d₀) (Fin d₀) O),
        (∀ j, M (j + (d : ZMod n)) = M j) →
        cyclicProd M = ((List.finRange d).foldl (fun acc (i : Fin d) => M (i.val : ZMod n) * acc) 1) ^ qPow := by
      intro d₀ M hM
      let blk := (List.finRange d).foldl (fun acc (i : Fin d) => M (i.val : ZMod n) * acc) 1
      have hM_mul : ∀ (k₀ : ℕ) (j : ZMod n), M (j + ((k₀ * d : ℕ) : ZMod n)) = M j := fun k₀ => by
        induction k₀ with
        | zero => intro j; simp
        | succ k₀ ih =>
          intro j
          have h1 : j + (((k₀ + 1) * d : ℕ) : ZMod n) = (j + ((k₀ * d : ℕ) : ZMod n)) + (d : ZMod n) := by
            push_cast; ring
          rw [h1, hM, ih]
      have hfold_mul_right : ∀ {α : Type} (F : α → Matrix (Fin d₀) (Fin d₀) O) (l : List α) (A B : Matrix (Fin d₀) (Fin d₀) O),
          l.foldl (fun acc x => F x * acc) (A * B) = l.foldl (fun acc x => F x * acc) A * B := by
        intro α F l
        induction l with
        | nil => intro _ _; rfl
        | cons x rest ihr => intro A B; simp only [List.foldl_cons, ← Matrix.mul_assoc]; exact ihr _ _
      have hpart : ∀ (t : ℕ) (ht : t ≤ qPow),
          ((List.finRange (t * d)).map (Fin.castLE (by rw [← hdq]; exact Nat.mul_comm d qPow ▸ Nat.mul_le_mul_right d ht))).foldl
            (fun acc (i : Fin n) => M (i.val : ZMod n) * acc) 1 = blk ^ t := by
        intro t
        induction t with
        | zero =>
          intro _
          have hnil : List.finRange (0 * d) = [] := List.eq_nil_of_length_eq_zero (by simp)
          rw [hnil]; simp
        | succ t ih =>
          intro ht
          have hsplit : List.finRange ((t + 1) * d) =
              (List.finRange (t * d)).map (fun i => (⟨i.val, by have := i.isLt; nlinarith⟩ : Fin ((t + 1) * d))) ++
              (List.finRange d).map (fun i => (⟨t * d + i.val, by have := i.isLt; nlinarith⟩ : Fin ((t + 1) * d))) := by
            apply List.ext_getElem
            · simp [Nat.add_mul]
            · intro k hk1 hk2
              simp only [List.getElem_finRange, List.getElem_append, List.length_map,
                List.length_finRange, List.getElem_map]
              split_ifs with hlt
              · rfl
              · apply Fin.ext; simp; omega
          rw [hsplit, List.map_append, List.foldl_append, List.map_map, List.map_map]
          have h1 : (List.finRange (t * d)).map
                (Fin.castLE (m := n) (by rw [← hdq]; exact Nat.mul_comm d qPow ▸ Nat.mul_le_mul_right d ht) ∘
                  fun i => (⟨i.val, by have := i.isLt; nlinarith⟩ : Fin ((t + 1) * d))) =
              (List.finRange (t * d)).map
                (Fin.castLE (m := n) (by rw [← hdq]; exact Nat.mul_comm d qPow ▸ Nat.mul_le_mul_right d (Nat.le_of_succ_le ht))) := rfl
          rw [h1, ih (Nat.le_of_succ_le ht), pow_succ']
          have h2 := hfold_mul_right (fun (i : Fin d) => M (i.val : ZMod n)) (List.finRange d) 1 (blk ^ t)
          rw [Matrix.one_mul] at h2
          rw [← h2, List.foldl_map]
          have hcongr : ∀ (l : List (Fin d)) (init : Matrix (Fin d₀) (Fin d₀) O),
              l.foldl (fun acc (i : Fin d) => M (((t * d + i.val : ℕ) : ZMod n)) * acc) init =
              l.foldl (fun acc (i : Fin d) => M (i.val : ZMod n) * acc) init := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons i rest ihr =>
              intro init
              simp only [List.foldl_cons]
              have hval : ((t * d + i.val : ℕ) : ZMod n) = (i.val : ZMod n) + ((t * d : ℕ) : ZMod n) := by
                push_cast; ring
              rw [hval, hM_mul t]
              exact ihr _
          exact hcongr (List.finRange d) (blk ^ t)
      have hfull := hpart qPow le_rfl
      have hmap_eq : (List.finRange (qPow * d)).map
            (Fin.castLE (by rw [← hdq]; exact Nat.mul_comm d qPow ▸ le_rfl)) =
          List.finRange n := by
        apply List.ext_getElem
        · simp [← hdq, Nat.mul_comm]
        · intro k hk1 hk2; apply Fin.ext; simp
      unfold cyclicProd
      rw [← hmap_eq]
      exact hfull
    have hperT : ∀ j : ZMod n, (if j + (d : ZMod n) ∈ S₀.1 then BT else AT) = (if j ∈ S₀.1 then BT else AT) :=
      fun j => by simp only [hper j]
    have hperR : ∀ j : ZMod n, (if j + (d : ZMod n) ∈ S₀.1 then BR else AR) = (if j ∈ S₀.1 then BR else AR) :=
      fun j => by simp only [hper j]
    rw [hcyclic_periodic _ hperT, hcyclic_periodic _ hperR]
    exact horb_match S₀.1 S₀.2 u d qPow hu_le rfl rfl hper

/-- In any ring with `p • x = 0` for all `x`, `(a - 1) ^ (p ^ r) = a ^ (p ^ r) - 1`. -/
private theorem sub_one_pow_prime_pow {R : Type*} [Ring R]
    (p : ℕ) [Fact p.Prime] (hp0 : ∀ x : R, p • x = 0) (r : ℕ) (a : R) :
    (a - 1) ^ (p ^ r) = a ^ (p ^ r) - 1 := by
  have hsub_pow_p : ∀ x : R, (x - 1) ^ p = x ^ p - 1 := by
    intro x
    have hp_cast : (p : R) = 0 := by rw [← nsmul_one, hp0 1]
    have hcomm : Commute x (-1 : R) := (Commute.one_right x).neg_right
    rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, mul_one]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hneg1 : (-1 : R) ^ p = -1 := by
        by_cases hp2 : p = 2
        · subst hp2
          rw [neg_one_sq]
          symm
          apply neg_eq_iff_add_eq_zero.mpr
          simpa [two_smul] using hp0 (1 : R)
        · exact ((Fact.out : p.Prime).odd_of_ne_two hp2).neg_one_pow
      rw [hneg1, add_comm, sub_eq_add_neg]
    · intro j hj hne0
      have hlt : j < p := Finset.mem_range.mp hj
      obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self (Fact.out : p.Prime) hne0 hlt
      rw [hq, Nat.cast_mul, hp_cast, zero_mul, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr hp_pos) h0
  induction r generalizing a with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_mul, hsub_pow_p a, ih (a ^ p), ← pow_mul, ← pow_succ']

set_option maxHeartbeats 1600000 in
/-- **Powered stable invariance on `CyclicForms`**: if `g : B ⊗ X → X ⊗ B` factors through a
projective bimodule, then for every `f : B ⊗ X → X ⊗ B`,
`poweredTrace red (T_{f+g}) - poweredTrace red (R_n(f+g)) = poweredTrace red (T_f) - poweredTrace red (R_n(f))`. -/
theorem poweredTrace_sub_eq_of_add_factorsThroughProj
    (red : PrimePowerReduction p r O k)
    {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B))
    (hg : FactorsThroughProjectiveBimodule k Γ g) :
    poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp (f.add g)) -
        poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X)))
          red (rotPowOp (p ^ r - 1) (f.add g)) =
      poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp f) -
        poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X)))
          red (rotPowOp (p ^ r - 1) f) := by
  classical
  have hp : p.Prime := Fact.out
  let n := p ^ r
  have hn_pos : 0 < n := pow_pos hp.pos r
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hm_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
  -- Pick bases and matrix lifts for `T_f`, `T_g` on `H(X)` and `R_n(f)`, `R_n(g)` on `H(B^n ⊗ X)`.
  let bH := Module.finBasis k (CyclicForms k Γ X)
  let bR := Module.finBasis k (CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (n - 1 + 1)) X))
  let AT := liftMatrix red (LinearMap.toMatrix bH bH (transferOp f))
  let BT := liftMatrix red (LinearMap.toMatrix bH bH (transferOp g))
  let AR := liftMatrix red (LinearMap.toMatrix bR bR (rotPowOp (n - 1) f))
  let BR := liftMatrix red (LinearMap.toMatrix bR bR (rotPowOp (n - 1) g))
  have hABT : (AT + BT).map red.toRingHom = LinearMap.toMatrix bH bH (transferOp (f.add g)) := by
    rw [transferOp_add, map_add, ← map_liftMatrix red (LinearMap.toMatrix bH bH (transferOp f)),
      ← map_liftMatrix red (LinearMap.toMatrix bH bH (transferOp g))]
    ext i j; simp [AT, BT]
  have hABR : (AR + BR).map red.toRingHom = LinearMap.toMatrix bR bR (rotPowOp (n - 1) (f.add g)) := by
    rw [rotPowOp_add, map_add, ← map_liftMatrix red (LinearMap.toMatrix bR bR (rotPowOp (n - 1) f)),
      ← map_liftMatrix red (LinearMap.toMatrix bR bR (rotPowOp (n - 1) g))]
    ext i j; simp [AR, BR]
  -- Rearrange to `(tr((AT+BT)^n) - tr(AT^n)) = (tr((AR+BR)^n) - tr(AR^n))`!
  suffices hdiff :
      poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp (f.add g)) -
          poweredTrace (V := ↥(CyclicForms k Γ X)) red (transferOp f) =
        poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (n - 1 + 1)) X)))
            red (rotPowOp (n - 1) (f.add g)) -
          poweredTrace (V := ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (n - 1 + 1)) X)))
            red (rotPowOp (n - 1) f) by
    linear_combination hdiff
  rw [poweredTrace_eq_trace_pow red bH _ (AT + BT) hABT,
    poweredTrace_eq_trace_pow red bH _ AT (map_liftMatrix red _),
    poweredTrace_eq_trace_pow red bR _ (AR + BR) hABR,
    poweredTrace_eq_trace_pow red bR _ AR (map_liftMatrix red _)]
  refine trace_add_pow_sub_eq_of_orbit_eq p r AT BT AR BR fun S₀ hS₀ u d qPow hu_le hd hq hper => ?_
  have hd_pos : 0 < d := hd ▸ pow_pos hp.pos (r - u)
  have hq_pos : 0 < qPow := hq ▸ pow_pos hp.pos u
  have hdq : d * qPow = n := by rw [hd, hq, ← pow_add, Nat.sub_add_cancel hu_le]
  -- Build the `d`-letter word `word : Fin d → BimodHom (B ⊗ X) (X ⊗ B)` and its `blockComp d word`!
  let word : Fin d → BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B) :=
    fun i => if (i.val : ZMod n) ∈ S₀ then g else f
  have hword_has_g : ∃ i : Fin d, FactorsThroughProjectiveBimodule k Γ (word i) := by
    obtain ⟨j₀, hj₀⟩ := hS₀
    let i₀ : Fin d := ⟨j₀.val % d, Nat.mod_lt _ hd_pos⟩
    refine ⟨i₀, ?_⟩
    have hmem : (i₀.val : ZMod n) ∈ S₀ := by
      have hstep : ∀ t : ℕ, (i₀.val : ZMod n) + ((t * d : ℕ) : ZMod n) ∈ S₀ ↔ (i₀.val : ZMod n) ∈ S₀ := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 : (i₀.val : ZMod n) + (((t + 1) * d : ℕ) : ZMod n) =
              ((i₀.val : ZMod n) + ((t * d : ℕ) : ZMod n)) + (d : ZMod n) := by push_cast; ring
          rw [h1, hper, ih]
      rw [← hstep (j₀.val / d)]
      have hdiv : ((i₀.val : ZMod n) + (((j₀.val / d) * d : ℕ) : ZMod n)) = j₀ := by
        have : i₀.val + (j₀.val / d) * d = j₀.val := by
          change j₀.val % d + (j₀.val / d) * d = j₀.val
          rw [Nat.mul_comm, Nat.mod_add_div]
        rw [← Nat.cast_add, this, ZMod.natCast_zmod_val]
      rwa [hdiv]
    simpa [word, hmem] using hg
  let F := blockComp d word
  have hF_proj : FactorsThroughProjectiveBimodule k Γ F :=
    blockComp_factorsThroughProj d word hword_has_g
  -- Apply `PrimePowerReduction.mul_pow_eq_of_quotient_eq` to reduce modulo `p^{u+1}`!
  rw [hq]
  apply red.mul_pow_eq_of_quotient_eq hu_le
  -- Identify the reduced block products with `transferOp F` and `rotPowOp (qPow - 1) F`!
  let blkT := (List.finRange d).foldl
    (fun acc (i : Fin d) => (if (i.val : ZMod n) ∈ S₀ then BT else AT) * acc) 1
  let blkR := (List.finRange d).foldl
    (fun acc (i : Fin d) => (if (i.val : ZMod n) ∈ S₀ then BR else AR) * acc) 1
  have hblkT_red : blkT.map red.toRingHom = LinearMap.toMatrix bH bH (transferOp F) := by
    rw [transferOp_blockComp d word]
    have hfold : ∀ (l : List (Fin d)),
        (l.foldl (fun acc (i : Fin d) => (if (i.val : ZMod n) ∈ S₀ then BT else AT) * acc) 1).map red.toRingHom =
        LinearMap.toMatrix bH bH (l.foldl (fun acc i => (transferOp (word i)).comp acc) LinearMap.id) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        simp only [List.foldl_nil, LinearMap.toMatrix_id]
        ext i j; simp [Matrix.one_apply, apply_ite red.toRingHom]
      | append_singleton l i ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, LinearMap.toMatrix_comp bH bH bH]
        have hmul : ∀ (A₁ A₂ : Matrix (Fin (Module.finrank k (CyclicForms k Γ X))) (Fin (Module.finrank k (CyclicForms k Γ X))) O),
            (A₁ * A₂).map red.toRingHom = A₁.map red.toRingHom * A₂.map red.toRingHom := fun A₁ A₂ => by
          ext u₁ u₂; simp [Matrix.mul_apply, map_sum, map_mul]
        rw [hmul, ih]
        congr 1
        by_cases hi : (i.val : ZMod n) ∈ S₀
        · simp only [hi, ↓reduceIte, word]; exact map_liftMatrix red _
        · simp only [hi, ↓reduceIte, word]; exact map_liftMatrix red _
    exact hfold (List.finRange d)
  have hblkR_red : blkR.map red.toRingHom =
      LinearMap.toMatrix bR bR ((List.finRange d).foldl (fun acc i => (rotPowOp (n - 1) (word i)).comp acc) LinearMap.id) := by
    have hmul : ∀ {d₀ : ℕ} (A₁ A₂ : Matrix (Fin d₀) (Fin d₀) O),
        (A₁ * A₂).map red.toRingHom = A₁.map red.toRingHom * A₂.map red.toRingHom := fun A₁ A₂ => by
      ext u₁ u₂; simp [Matrix.mul_apply, map_sum, map_mul]
    have hfold : ∀ (l : List (Fin d)),
        (l.foldl (fun acc (i : Fin d) => (if (i.val : ZMod n) ∈ S₀ then BR else AR) * acc) 1).map red.toRingHom =
        LinearMap.toMatrix bR bR (l.foldl (fun acc i => (rotPowOp (n - 1) (word i)).comp acc) LinearMap.id) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        simp only [List.foldl_nil, LinearMap.toMatrix_id]
        ext i j; simp [Matrix.one_apply, apply_ite red.toRingHom]
      | append_singleton l i ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, LinearMap.toMatrix_comp bR bR bR]
        rw [hmul, ih]
        congr 1
        by_cases hi : (i.val : ZMod n) ∈ S₀
        · simp only [hi, ↓reduceIte, word]; exact map_liftMatrix red _
        · simp only [hi, ↓reduceIte, word]; exact map_liftMatrix red _
    exact hfold (List.finRange d)
  rw [red.mk_trace_pow_eq_poweredTrace hu_le bH (transferOp F) blkT hblkT_red,
    red.mk_trace_pow_eq_poweredTrace hu_le bR _ blkR hblkR_red]
  -- Conjugate the RHS via `poweredTrace_blockComp_rotPowOp_eq` to `rotPowOp (p ^ u - 1) F`!
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
  subst hd'
  have hdq' : (d' + 1) * (q' + 1) = n := by rw [← Nat.succ_eq_add_one q', ← hq']; exact hdq
  rw [poweredTrace_blockComp_rotPowOp_eq (red.quotient u hu_le) d' q' (p ^ u - 1) n (by omega) hdq' word]
  have : Module.Projective Γᵐᵒᵖ (BimodPow k Γ B d'.succ) := BimodPow.instProjectiveRight k Γ B d'.succ
  exact poweredTrace_transferOp_eq_rotPowOp_of_factorsThroughProj (red.quotient u hu_le) hF_proj

/-- The powered trace difference on character subspaces `chSubCyclic`:
`lambdaCh red f = poweredTrace red (transferOp f | Ch(X)) - poweredTrace red (rotPowOp (p^r - 1) f | Ch(B^{p^r} ⊗ X))`. -/
noncomputable def lambdaCh (red : PrimePowerReduction p r O k)
    {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) : O :=
  poweredTrace (V := ↥(chSubCyclic k Γ X)) red
      ((transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h)) -
    poweredTrace (V := ↥(chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X))) red
      ((rotPowOp (p ^ r - 1) f).restrict (fun _ h => rotPowOp_mem_chSubCyclic (p ^ r - 1) f h))

/-- **Stable invariance of `lambdaCh`**: if `f` and `g` are stably equal modulo projective
bimodules, then `lambdaCh red f = lambdaCh red g` in `O`! -/
theorem lambdaCh_eq_of_stablyEq (red : PrimePowerReduction p r O k)
    {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    {f₁ f₂ : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)}
    (h : StablyEq k Γ f₁ f₂) :
    lambdaCh red f₁ = lambdaCh red f₂ := by
  let g := BimodHom.sub f₁ f₂
  have hg : FactorsThroughProjectiveBimodule k Γ g := h
  have hf1 : f₁ = f₂.add g := by ext z; change f₁.toFun z = f₂.toFun z + (f₁.toFun z - f₂.toFun z); abel
  rw [hf1]
  unfold lambdaCh
  exact poweredTrace_sub_restrict_eq_of_add_mem red
    ↥(CyclicForms k Γ X)
    ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X))
    (chSubCyclic k Γ X)
    (chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (p ^ r - 1 + 1)) X))
    (transferOp f₂) (transferOp (f₂.add g)) (transferOp g)
    (rotPowOp (p ^ r - 1) f₂) (rotPowOp (p ^ r - 1) (f₂.add g)) (rotPowOp (p ^ r - 1) g)
    (transferOp_add f₂ g) (rotPowOp_add (p ^ r - 1) f₂ g)
    (fun _ hx => transferOp_mem_chSubCyclic _ hx)
    (fun _ hx => transferOp_mem_chSubCyclic _ hx)
    (transferOp_factorsThroughProj_mem_chSubCyclic hg)
    (fun _ hx => rotPowOp_mem_chSubCyclic _ _ hx)
    (fun _ hx => rotPowOp_mem_chSubCyclic _ _ hx)
    (rotPowOp_factorsThroughProj_mem_chSubCyclic (p ^ r - 1) hg)
    (poweredTrace_sub_eq_of_add_factorsThroughProj red f₂ g hg)

/-- **Cyclicity of `lambdaCh`**: for `g : X → Y` and `v : B ⊗ Y → X ⊗ B`,
`lambdaCh red ((g ⊗ 1_B) ∘ v) = lambdaCh red (v ∘ (1_B ⊗ g))`. -/
theorem lambdaCh_cyclicity (red : PrimePowerReduction p r O k)
    {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [Module.Finite k Y]
    (g : BimodHom Γ X Y)
    (v : BimodHom Γ (BalancedTensor k Γ B Y) (BalancedTensor k Γ X B)) :
    lambdaCh red ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v) =
      lambdaCh red (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) := by
  let m := p ^ r - 1
  have hT1 : transferOp ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v) =
      (transferOp v).comp (CyclicForms.pullback g) := by
    have hnat := transferOp_natural v (BimodHom.id Y) g
    have h2 : CyclicForms.pullback (BimodHom.id Y) = (LinearMap.id : CyclicForms k Γ Y →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro y; rfl
    have hcomp_id : v.comp (BimodHom.id (BalancedTensor k Γ B Y)) = v := rfl
    rwa [bimodTensorMap_id_id, hcomp_id, h2, LinearMap.id_comp] at hnat
  have hT2 : transferOp (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
      (CyclicForms.pullback g).comp (transferOp v) := by
    have hnat := transferOp_natural v g (BimodHom.id X)
    have h2 : CyclicForms.pullback (BimodHom.id X) = (LinearMap.id : CyclicForms k Γ X →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x; rfl
    have hcomp_id : (BimodHom.id (BalancedTensor k Γ X B)).comp
        (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
        v.comp (bimodTensorMap (k := k) (BimodHom.id B) g) := rfl
    rwa [bimodTensorMap_id_id, hcomp_id, h2, LinearMap.comp_id] at hnat
  have hR1 : rotPowOp m ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v) =
      (rotPowOp m v).comp
        (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) g)) := by
    have hnat := rotPowOp_natural m v (BimodHom.id Y) g
    have h3 : CyclicForms.pullback (BimodHom.id (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y)) =
        (LinearMap.id : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y) →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z; rfl
    have hcomp_id : v.comp (BimodHom.id (BalancedTensor k Γ B Y)) = v := rfl
    rwa [bimodTensorMap_id_id (k := k) (Γ := Γ) (X := B) (Y := Y), hcomp_id,
      bimodTensorMap_id_id (k := k) (Γ := Γ) (X := BimodPow k Γ B (m + 1)) (Y := Y),
      h3, LinearMap.id_comp] at hnat
  have hR2 : rotPowOp m (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
      (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) g)).comp
        (rotPowOp m v) := by
    have hnat := rotPowOp_natural m v g (BimodHom.id X)
    have h3 : CyclicForms.pullback (BimodHom.id (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X)) =
        (LinearMap.id : CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X) →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z; rfl
    have hcomp_id : (BimodHom.id (BalancedTensor k Γ X B)).comp
        (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
        v.comp (bimodTensorMap (k := k) (BimodHom.id B) g) := rfl
    rwa [bimodTensorMap_id_id (k := k) (Γ := Γ) (X := X) (Y := B), hcomp_id,
      bimodTensorMap_id_id (k := k) (Γ := Γ) (X := BimodPow k Γ B (m + 1)) (Y := X),
      h3, LinearMap.comp_id] at hnat
  unfold lambdaCh
  have hEqT := poweredTrace_restrict_comp_comm red
    ↥(CyclicForms k Γ X) ↥(CyclicForms k Γ Y)
    (chSubCyclic k Γ X) (chSubCyclic k Γ Y)
    (transferOp v) (fun _ h => transferOp_mem_chSubCyclic v h)
    (CyclicForms.pullback g) (fun _ h => pullback_mem_chSubCyclic g h)
    _ (fun _ h => transferOp_mem_chSubCyclic _ h) hT1
    _ (fun _ h => transferOp_mem_chSubCyclic _ h) hT2
  have hEqR := poweredTrace_restrict_comp_comm red
    ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X))
    ↥(CyclicForms k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y))
    (chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) X))
    (chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Y))
    (rotPowOp m v) (fun _ h => rotPowOp_mem_chSubCyclic m v h)
    (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id (BimodPow k Γ B (m + 1))) g))
      (fun _ h => pullback_mem_chSubCyclic _ h)
    _ (fun _ h => rotPowOp_mem_chSubCyclic m _ h) hR1
    _ (fun _ h => rotPowOp_mem_chSubCyclic m _ h) hR2
  exact congrArg₂ (· - ·) hEqT hEqR

/-! ### 4. The All-Characteristic Powered Character Formula -/

set_option maxHeartbeats 400000 in
/-- **All-characteristic Powered Character Formula**:
for any split finite-dimensional `k`-algebra `Γ` of characteristic `p > 0`, `red : PrimePowerReduction p r O k`,
`n = p^r`, and stably idempotent biprojective bimodule `(B, ε, εL, εR)`:
```
((Matrix.trace ((D.leftMatrix B) ^ n) : ℤ) : O) =
  (finrank k (chSubCyclic k Γ B) : O) +
  (finrank k (chSubCyclic k Γ (BimodPow k Γ B n)) : O) -
  poweredTrace red ((cyclicRot n).toLinearMap.restrict ...)
```
-/
theorem powered_char_formula [CharP k p] (red : PrimePowerReduction p r O k)
    (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    let n := p ^ r
    ((Matrix.trace ((D.leftMatrix B) ^ n) : ℤ) : O) =
      (Module.finrank k (chSubCyclic k Γ B) : O) +
        (Module.finrank k (chSubCyclic k Γ (BimodPow k Γ B (n - 1 + 1))) : O) -
        poweredTrace (V := ↥(chSubCyclic k Γ (BimodPow k Γ B (n - 1 + 1 + 1)))) red
          ((cyclicRot (k := k) (Γ := Γ) (B := B) (n - 1 + 1)).toLinearMap.restrict
            (fun _ h => cyclicRot_mem_chSubCyclic (n - 1 + 1) h)) := by
  intro n
  have hn : 1 ≤ n := Nat.one_le_pow r p (Fact.out : p.Prime).pos
  let m := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨_, Δ, hεLΔ, _, _, hΔεR⟩ :=
    exists_common_stable_inverse (k := k) (Γ := Γ) ε εL εR hεL hεR hIsoL hIsoR
  let eRid := bimodRid (k := k) (Γ := Γ) (X := B)
  let eLid := bimodLid (k := k) (Γ := Γ) (X := B)
  let v : BimodHom Γ (BalancedTensor k Γ B Γ) (BalancedTensor k Γ B B) :=
    Δ.comp eRid.toBimodHom
  have h1 : StablyEq k Γ ((bimodTensorMap (k := k) ε (BimodHom.id B)).comp v)
      (bimodUnitSwap (k := k) (Γ := Γ) B) := by
    have hcomp1 : (bimodTensorMap (k := k) ε (BimodHom.id B)).comp v =
        (eLid.symm.toBimodHom.comp (εL.comp Δ)).comp eRid.toBimodHom := by
      ext z
      induction z using balancedTensor_inductionOn with
      | tmul b r₀ =>
        have hstep : ∀ w : BalancedTensor k Γ B B,
            (bimodTensorMap (k := k) ε (BimodHom.id B)).toFun w =
              eLid.symm.toFun (εL.toFun w) := fun w => by
          induction w using balancedTensor_inductionOn with
          | tmul x y =>
            change BalancedTensor.tmul (ε.toFun x) y = BalancedTensor.tmul (1 : Γ) (εL.toFun (BalancedTensor.tmul x y))
            rw [hεL, ← tmul_balanced]; congr 1; simp
          | add w₁ w₂ hw₁ hw₂ => rw [(bimodTensorMap _ _).map_add', εL.map_add', eLid.symm.map_add', hw₁, hw₂]
        exact hstep _
      | add z₁ z₂ hz₁ hz₂ =>
        rw [((bimodTensorMap ε _).comp v).map_add', ((eLid.symm.toBimodHom.comp _).comp _).map_add', hz₁, hz₂]
    have hcomp2 : bimodUnitSwap (k := k) (Γ := Γ) B =
        (eLid.symm.toBimodHom.comp (BimodHom.id B)).comp eRid.toBimodHom := rfl
    rw [hcomp1, hcomp2]
    exact stablyEq_comp_right (k := k) (stablyEq_comp_left (k := k) eLid.symm.toBimodHom hεLΔ)
      eRid.toBimodHom
  have h2 : StablyEq k Γ (v.comp (bimodTensorMap (k := k) (BimodHom.id B) ε))
      (BimodHom.id (BalancedTensor k Γ B B)) := by
    have hcomp : v.comp (bimodTensorMap (k := k) (BimodHom.id B) ε) = Δ.comp εR := by
      ext z
      induction z using balancedTensor_inductionOn with
      | tmul x y =>
        change Δ.toFun (MulOpposite.op (ε.toFun y) • x) = Δ.toFun (εR.toFun (BalancedTensor.tmul x y))
        rw [hεR]
      | add z₁ z₂ hz₁ hz₂ => rw [(v.comp _).map_add', (Δ.comp εR).map_add', hz₁, hz₂]
    rw [hcomp]
    exact hΔεR
  have hlam : lambdaCh red (bimodUnitSwap (k := k) (Γ := Γ) B) =
      lambdaCh red (BimodHom.id (BalancedTensor k Γ B B)) :=
    (lambdaCh_eq_of_stablyEq red h1).symm.trans
      ((lambdaCh_cyclicity red ε v).trans (lambdaCh_eq_of_stablyEq red h2))
  -- Evaluate the four powered traces in `hlam`!
  -- 1. `poweredTrace red (transferOp (bimodUnitSwap B) | Ch(Γ)) = ((tr((D.leftMatrix B)^n) : ℤ) : O)`.
  have hT_unit : poweredTrace red ((transferOp (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h)) =
      ((Matrix.trace ((D.leftMatrix B) ^ n) : ℤ) : O) := by
    let A : Matrix (Fin D.m) (Fin D.m) O := (Matrix.transpose (D.leftMatrix B)).map Int.cast
    have hA : A.map red.toRingHom = LinearMap.toMatrix (chGammaBasis D) (chGammaBasis D)
        ((transferOp (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict (fun _ h => transferOp_mem_chSubCyclic _ h)) := by
      rw [toMatrix_transferOp_unitSwap D]
      ext i j; simp [A]
    rw [poweredTrace_eq_trace_pow red (chGammaBasis D) _ A hA]
    have hpow : A ^ n = (Matrix.transpose ((D.leftMatrix B) ^ n)).map Int.cast := by
      rw [Matrix.transpose_pow]
      exact (map_pow ((Int.castRingHom O).mapMatrix) (Matrix.transpose (D.leftMatrix B)) n).symm
    rw [hpow]
    unfold Matrix.trace Matrix.diag
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => rfl
  -- 2. `poweredTrace red (rotPowOp m (bimodUnitSwap B) | Ch(B^n ⊗ Γ)) = finrank k (Ch(B^n))`.
  have hR_unit : poweredTrace (V := ↥(chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) Γ))) red
        ((rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict
          (fun _ h => rotPowOp_mem_chSubCyclic m _ h)) =
      (Module.finrank k (chSubCyclic k Γ (BimodPow k Γ B (m + 1))) : O) := by
    let eRidP := bimodRid (k := k) (Γ := Γ) (X := BimodPow k Γ B (m + 1))
    let rotM := (cyclicRot (k := k) (Γ := Γ) (B := B) m).toLinearMap.restrict (fun _ h => cyclicRot_mem_chSubCyclic m h)
    rw [poweredTrace_chSubCyclic_conj red eRidP
      (cyclicRot (k := k) (Γ := Γ) (B := B) m).toLinearMap (fun _ h => cyclicRot_mem_chSubCyclic m h)
      (rotPowOp m (bimodUnitSwap (k := k) (Γ := Γ) B)) (fun _ h => rotPowOp_mem_chSubCyclic m _ h)
      (rotPowOp_unitSwap_conj (k := k) (Γ := Γ) (B := B) m)]
    -- Show `(rotM - 1) ^ (p ^ r) = 0` in `CharP k p` since `rotM ^ (p ^ r) = 1`!
    have hrot_pow : rotM ^ (p ^ r) = 1 := by
      have hpow_val : ∀ (t : ℕ) (φ : chSubCyclic k Γ (BimodPow k Γ B (m + 1))),
          ((rotM ^ t) φ).1 = (((cyclicRot (k := k) (Γ := Γ) (B := B) m).toLinearMap ^ t) φ.1) := fun t φ => by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          exact congrArg (cyclicRot m) ih
      apply LinearMap.ext; intro φ; apply Subtype.ext
      have hm_pr : m + 1 = p ^ r := hm_succ
      rw [hpow_val (p ^ r) φ, ← hm_pr, cyclicRot_pow_eq_one m]
      rfl
    have hunip : (rotM - LinearMap.id) ^ (p ^ r) = 0 := by
      have hp_end : ∀ f : Module.End k (chSubCyclic k Γ (BimodPow k Γ B (m + 1))), p • f = 0 := by
        intro f
        rw [← Nat.cast_smul_eq_nsmul k p f, CharP.cast_eq_zero k p, zero_smul]
      change (rotM - 1) ^ (p ^ r) = 0
      rw [sub_one_pow_prime_pow p hp_end r rotM, hrot_pow, sub_self]
    exact poweredTrace_eq_finrank_of_sub_id_pow_eq_zero red rotM hunip
  -- 3. `poweredTrace red (transferOp (id (B ⊗ B)) | Ch(B)) = finrank k (Ch(B))`.
  have hT_id : poweredTrace red ((transferOp (BimodHom.id (BalancedTensor k Γ B B))).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h)) =
      (Module.finrank k (chSubCyclic k Γ B) : O) := by
    have heq : (transferOp (BimodHom.id (BalancedTensor k Γ B B))).restrict
          (fun _ h => transferOp_mem_chSubCyclic _ h) = LinearMap.id := by
      apply LinearMap.ext; intro ⟨φ, _⟩; apply Subtype.ext
      exact LinearMap.congr_fun (transferOp_id_BB (k := k) (Γ := Γ) (B := B)) φ
    rw [heq]
    have h0 : ((LinearMap.id : chSubCyclic k Γ B →ₗ[k] chSubCyclic k Γ B) - LinearMap.id) ^ (p ^ r) = 0 := by
      rw [sub_self, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
    exact poweredTrace_eq_finrank_of_sub_id_pow_eq_zero red LinearMap.id h0
  -- 4. `poweredTrace red (rotPowOp m (id (B ⊗ B)) | Ch(B^n ⊗ B)) = poweredTrace red (cyclicRot (m + 1) | Ch(B^{n+1}))`.
  have hR_id : poweredTrace (V := ↥(chSubCyclic k Γ (BalancedTensor k Γ (BimodPow k Γ B (m + 1)) B))) red
        ((rotPowOp m (BimodHom.id (BalancedTensor k Γ B B))).restrict
          (fun _ h => rotPowOp_mem_chSubCyclic m _ h)) =
      poweredTrace (V := ↥(chSubCyclic k Γ (BimodPow k Γ B (m + 1 + 1)))) red
        ((cyclicRot (k := k) (Γ := Γ) (B := B) (m + 1)).toLinearMap.restrict
          (fun _ h => cyclicRot_mem_chSubCyclic (m + 1) h)) := by
    refine poweredTrace_chSubCyclic_conj
      (Y₁ := BimodPow k Γ B (m + 1 + 1))
      (Y₂ := BalancedTensor k Γ (BimodPow k Γ B (m + 1)) B) red
      (BimodEquiv.refl (BimodPow k Γ B (m + 1 + 1)))
      (cyclicRot (k := k) (Γ := Γ) (B := B) (m + 1)).toLinearMap
      (fun _ h => cyclicRot_mem_chSubCyclic (m + 1) h)
      (rotPowOp m (BimodHom.id (BalancedTensor k Γ B B)))
      (fun _ h => rotPowOp_mem_chSubCyclic m _ h) ?_
    apply LinearMap.ext; intro φ
    exact LinearMap.congr_fun (rotPowOp_id_BB (k := k) (Γ := Γ) (B := B) m) φ
  unfold lambdaCh at hlam
  rw [hT_unit, hR_unit, hT_id, hR_id] at hlam
  linear_combination hlam

end PoweredStableInvariance

end ExactCategoriesProjectiveInjective.Bimodule
