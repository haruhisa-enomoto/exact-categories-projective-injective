/-
Copyright (c) 2026 Resolving subcategory counting formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TauCeti.RingTheory.Jacobson.BaseChange
public import ExactCategoriesProjectiveInjective.Bimodule.ProjectiveTrace
public import ExactCategoriesProjectiveInjective.Bimodule.StableTrace

/-!
# Base change of split algebras and bimodules

Given a field extension `K / k`, a split finite-dimensional `k`-algebra `Γ` with `SplitData k Γ`,
and a finite-dimensional `Γ`-bimodule `B`:

* `SplitData.baseChange D K : SplitData K (K ⊗[k] Γ)` lifts the split Wedderburn–Artin data to
  `K ⊗[k] Γ` using `TauCeti.jacobson_tensorProduct_eq_ker_map_quotient_of_isSemisimpleRing`
  (valid over *every* field `k`, without perfection hypotheses, because `Γ ⧸ J(Γ)` is a product
  of matrix algebras over `k`).
* `BimodBaseChange k K B` wraps `K ⊗[k] B` as a `(K ⊗[k] Γ)`-bimodule, preserving finiteness,
  left/right projectivity, `BalancedTensor`, `FreeBimod`, `IsStablyIso`, and both integer
  transition matrices `leftMatrix` and `rightMatrix`.
-/

@[expose] public section

open scoped TensorProduct Matrix
open scoped ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u

section MatrixBaseChange

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Base change of a finite product of matrix algebras:
`K ⊗[k] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K`. -/
noncomputable def piMatrixBaseChangeAlgEquiv {m : ℕ} (d : Fin m → ℕ) :
    (K ⊗[k] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k)) ≃ₐ[K]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) := by
  let fL : K →ₐ[k] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) :=
    { toFun := fun c i => c • (1 : Matrix (Fin (d i)) (Fin (d i)) K)
      map_one' := by funext i; simp
      map_mul' := fun c₁ c₂ => by funext i; ext r s; simp [Matrix.mul_apply, Matrix.one_apply]
      map_zero' := by funext i; simp
      map_add' := fun c₁ c₂ => by funext i; simp [add_smul]
      commutes' := fun a => by
        funext i
        ext r s
        simp [Algebra.algebraMap_eq_smul_one] }
  let fR : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k) →ₐ[k]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) :=
    { toFun := fun M i => (M i).map (algebraMap k K)
      map_one' := by
        funext i; ext r s
        simp [Matrix.one_apply, apply_ite (algebraMap k K)]
      map_mul' := fun M N => by
        funext i; ext r s
        simp [Matrix.mul_apply, map_sum, map_mul]
      map_zero' := by funext i; ext r s; simp
      map_add' := fun M N => by funext i; ext r s; simp
      commutes' := fun a => by
        funext i; ext r s
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite (algebraMap k K)] }
  let toAlg : (K ⊗[k] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k)) →ₐ[k]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) :=
    Algebra.TensorProduct.lift fL fR fun c M => by
      funext i; ext r s
      simp [fL, fR, Matrix.mul_apply, Matrix.one_apply, mul_comm]
  let invFun : (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) →
      (K ⊗[k] (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k)) := fun N =>
    ∑ i : Fin m, ∑ r : Fin (d i), ∑ s : Fin (d i),
      (N i r s) ⊗ₜ[k] (Pi.single i (Matrix.single r s (1 : k)) :
        ∀ j : Fin m, Matrix (Fin (d j)) (Fin (d j)) k)
  have hleft : ∀ x, invFun (toAlg x) = x := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul c M =>
      have hM : M = ∑ i : Fin m, ∑ r : Fin (d i), ∑ s : Fin (d i),
          M i r s • (Pi.single i (Matrix.single r s (1 : k)) :
            ∀ j : Fin m, Matrix (Fin (d j)) (Fin (d j)) k) := by
        funext j; ext r₀ s₀
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]
          rw [Finset.sum_eq_single r₀]
          · rw [Finset.sum_eq_single s₀]
            · simp
            · intro s _ hs; simp [hs]
            · intro h; exact absurd (Finset.mem_univ s₀) h
          · intro r _ hr
            apply Finset.sum_eq_zero; intro s _; simp [hr]
          · intro h; exact absurd (Finset.mem_univ r₀) h
        · intro i _ hij
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro s _
          simp [Pi.single_eq_of_ne hij.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_rhs => rw [hM]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, invFun]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hval : toAlg (c ⊗ₜ[k] M) i r s = c * algebraMap k K (M i r s) := by
        change (fL c i * fR M i) r s = _
        simp [fL, fR, Matrix.mul_apply, Matrix.one_apply]
      rw [hval, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      simp only [map_add, invFun, Pi.add_apply, Matrix.add_apply, TensorProduct.add_tmul,
        Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
  have hright : ∀ N, toAlg (invFun N) = N := fun N => by
    funext j; ext r₀ s₀
    simp only [invFun, map_sum, Finset.sum_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single r₀]
      · rw [Finset.sum_eq_single s₀]
        · change (fL (N j r₀ s₀) j * fR (Pi.single j (Matrix.single r₀ s₀ (1 : k))) j) r₀ s₀ = N j r₀ s₀
          simp [fL, fR, Matrix.mul_apply, Matrix.one_apply, Matrix.single_apply]
        · intro s _ hs
          change (fL (N j r₀ s) j * fR (Pi.single j (Matrix.single r₀ s (1 : k))) j) r₀ s₀ = 0
          simp [fL, fR, Matrix.mul_apply, Matrix.one_apply, hs]
        · intro h; exact absurd (Finset.mem_univ s₀) h
      · intro r _ hr
        apply Finset.sum_eq_zero; intro s _
        change (fL (N j r s) j * fR (Pi.single j (Matrix.single r s (1 : k))) j) r₀ s₀ = 0
        simp only [fL, fR, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Pi.single_eq_same, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        apply Finset.sum_eq_zero; intro x _
        by_cases hx : r₀ = x
        · subst hx; simp [hr]
        · simp [hx]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · intro i _ hij
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro s _
      change (fL (N i r s) j * fR (Pi.single i (Matrix.single r s (1 : k))) j) r₀ s₀ = 0
      simp [fL, fR, Pi.single_eq_of_ne hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact AlgEquiv.ofCommutes
    { toFun := toAlg
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := toAlg.map_mul
      map_add' := toAlg.map_add }
    (fun c => by
      change toAlg (c ⊗ₜ[k] 1) = algebraMap K (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) c
      funext i
      ext r s
      change (fL c i * fR 1 i) r s = _
      simp [fL, fR, Matrix.mul_apply, Matrix.one_apply, Algebra.algebraMap_eq_smul_one])

theorem piMatrixBaseChangeAlgEquiv_tmul {m : ℕ} (d : Fin m → ℕ)
    (c : K) (M : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k) (i : Fin m) :
    piMatrixBaseChangeAlgEquiv k K d (c ⊗ₜ[k] M) i = c • (M i).map (algebraMap k K) := by
  ext r s
  change ((c • (1 : Matrix (Fin (d i)) (Fin (d i)) K)) * (M i).map (algebraMap k K)) r s = _
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- An idempotent matrix of rank `1` over `k` remains rank `1` after mapping entries to `K`. -/
theorem rank_one_map_of_idem {d : ℕ} (M : Matrix (Fin d) (Fin d) k)
    (hM : M * M = M) (hrank : Module.finrank k (LinearMap.range M.mulVecLin) = 1) :
    Module.finrank K (LinearMap.range (M.map (algebraMap k K)).mulVecLin) = 1 := by
  obtain ⟨v, ⟨v₀, hv₀⟩, hv_ne⟩ : ∃ v ∈ LinearMap.range M.mulVecLin, v ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton (LinearMap.range M.mulVecLin) :=
      ⟨fun u w => Subtype.ext (by rw [hall u.1 u.2, hall w.1 w.2])⟩
    have h0 : Module.finrank k (LinearMap.range M.mulVecLin) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hMv : M.mulVec v = v := by
    rw [← hv₀]; change M.mulVec (M.mulVec v₀) = M.mulVec v₀
    rw [Matrix.mulVec_mulVec, hM]
  have hspan : Submodule.span k {v} = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v₀, hv₀⟩)
      ((finrank_span_singleton hv_ne).trans hrank.symm)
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
    · exact absurd h0 hv_ne
  let vK : Fin d → K := fun r => algebraMap k K (v r)
  let uK : Fin d → K := fun s => algebraMap k K (u s)
  have hMK : M.map (algebraMap k K) = Matrix.vecMulVec vK uK := by
    rw [hM_eq]; ext r s; simp [Matrix.vecMulVec_apply, vK, uK]
  have huvK : dotProduct uK vK = 1 := by
    change ∑ r, algebraMap k K (u r) * algebraMap k K (v r) = 1
    simp_rw [← map_mul, ← map_sum]
    exact (congrArg (algebraMap k K) huv).trans (map_one _)
  have hvK_ne : vK ≠ 0 := fun h => by
    have : dotProduct uK vK = 0 := by rw [h, dotProduct_zero]
    rw [huvK] at this; exact one_ne_zero this
  have hrange : LinearMap.range (M.map (algebraMap k K)).mulVecLin = Submodule.span K {vK} := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      change (M.map (algebraMap k K)).mulVec w ∈ Submodule.span K {vK}
      rw [hMK]
      refine Submodule.mem_span_singleton.mpr ⟨dotProduct uK w, ?_⟩
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      rw [mul_comm]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨vK, ?_⟩
      change (M.map (algebraMap k K)).mulVec vK = vK
      rw [hMK]
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      change vK r * (uK ⬝ᵥ vK) = vK r
      rw [huvK, mul_one]
  rw [hrange, finrank_span_singleton hvK_ne]

end MatrixBaseChange

section SplitDataBaseChange

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

theorem isSemisimpleRing_baseChange_quotient [Module.Finite k Γ] (D : SplitData k Γ)
    (K : Type u) [Field K] [Algebra k K] :
    IsSemisimpleRing (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) := by
  let e1k := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) D.wed
  let eQuoRing : (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) ≃+*
      (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) :=
    e1k.toRingEquiv.trans (piMatrixBaseChangeAlgEquiv k K D.d).toRingEquiv
  have : ∀ i : Fin D.m, IsSemisimpleRing (Matrix (Fin (D.d i)) (Fin (D.d i)) K) := fun i => by
    have : IsArtinianRing (Matrix (Fin (D.d i)) (Fin (D.d i)) K) := IsArtinianRing.of_finite K _
    exact inferInstance
  have : IsSemisimpleRing (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) := inferInstance
  exact eQuoRing.symm.isSemisimpleRing

/-- Helper constructing the `K`-algebra Wedderburn–Artin equivalence for `K ⊗[k] Γ`. -/
noncomputable def SplitData.baseChangeWed [Module.Finite k Γ] (D : SplitData k Γ)
    (K : Type u) [Field K] [Algebra k K] :
    ((K ⊗[k] Γ) ⧸ Ring.jacobson (K ⊗[k] Γ)) ≃ₐ[K]
      (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) := by
  haveI : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  haveI : IsSemiprimaryRing Γ := inferInstance
  haveI : IsSemisimpleRing (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) :=
    isSemisimpleRing_baseChange_quotient D K
  let e1k := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[k] K) D.wed
  let e1 : (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) ≃ₐ[K]
      (K ⊗[k] (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) k)) :=
    AlgEquiv.ofCommutes e1k.toRingEquiv fun c => by
      change e1k (c ⊗ₜ[k] 1) = c ⊗ₜ[k] 1; simp [e1k]
  let eQuo : (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) ≃ₐ[K]
      (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) :=
    e1.trans (piMatrixBaseChangeAlgEquiv k K D.d)
  let φ : (K ⊗[k] Γ) →ₐ[k] (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) :=
    Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k (Ring.jacobson Γ))
  let φK : (K ⊗[k] Γ) →ₐ[K] (K ⊗[k] (Γ ⧸ Ring.jacobson Γ)) :=
    { toFun := φ
      map_one' := φ.map_one
      map_mul' := φ.map_mul
      map_zero' := φ.map_zero
      map_add' := φ.map_add
      commutes' := fun c => by
        change φ (c ⊗ₜ[k] 1) = c ⊗ₜ[k] 1
        simp [φ] }
  let ψ : (K ⊗[k] Γ) →ₐ[K] (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) :=
    eQuo.toAlgHom.comp φK
  have hJ : Ring.jacobson (K ⊗[k] Γ) = RingHom.ker φK :=
    (TauCeti.jacobson_tensorProduct_eq_ker_map_quotient_of_isSemisimpleRing (k := k) (A := Γ) K).trans
      (by ext x; rfl)
  have hker : ∀ x ∈ Ring.jacobson (K ⊗[k] Γ), ψ x = 0 := fun x hx => by
    rw [hJ] at hx
    change eQuo (φK x) = 0
    have h0 : φK x = 0 := hx
    rw [h0, map_zero]
  let liftΨ : ((K ⊗[k] Γ) ⧸ Ring.jacobson (K ⊗[k] Γ)) →ₐ[K]
      (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) K) :=
    Ideal.Quotient.liftₐ (Ring.jacobson (K ⊗[k] Γ)) ψ hker
  have hinj : Function.Injective liftΨ := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [Ideal.Quotient.eq]
    rw [hJ]
    change φK (x₁ - x₂) = 0
    apply eQuo.injective
    rw [map_zero, map_sub, map_sub]
    exact sub_eq_zero.mpr hq
  have hsurj : Function.Surjective liftΨ := fun y => by
    have hφ_surj : Function.Surjective φ :=
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
        (Ideal.Quotient.mkₐ_surjective k _)
    obtain ⟨x, hx⟩ := hφ_surj (eQuo.symm y)
    refine ⟨Ideal.Quotient.mk (Ring.jacobson (K ⊗[k] Γ)) x, ?_⟩
    change eQuo (φ x) = y
    rw [hx, eQuo.apply_symm_apply]
  exact AlgEquiv.ofBijective liftΨ ⟨hinj, hsurj⟩

theorem SplitData.baseChangeWed_mk [Module.Finite k Γ] (D : SplitData k Γ)
    (K : Type u) [Field K] [Algebra k K] (c : K) (x : Γ) (j : Fin D.m) :
    D.baseChangeWed K (Ideal.Quotient.mk (Ring.jacobson (K ⊗[k] Γ)) (c ⊗ₜ[k] x)) j =
      c • (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x) j).map (algebraMap k K) := by
  unfold SplitData.baseChangeWed
  dsimp only
  change piMatrixBaseChangeAlgEquiv k K D.d (c ⊗ₜ[k] D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x)) j = _
  exact piMatrixBaseChangeAlgEquiv_tmul k K D.d c _ j

/-- Base change of split Wedderburn–Artin data along any field extension `K / k`. -/
noncomputable def SplitData.baseChange [Module.Finite k Γ] (D : SplitData k Γ)
    (K : Type u) [Field K] [Algebra k K] : SplitData K (K ⊗[k] Γ) where
  m := D.m
  d := D.d
  wed := D.baseChangeWed K
  p i := (1 : K) ⊗ₜ[k] D.p i
  p_idem i := by
    change ((1 : K) ⊗ₜ[k] D.p i) * ((1 : K) ⊗ₜ[k] D.p i) = (1 : K) ⊗ₜ[k] D.p i
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, (D.p_idem i).eq]
  p_ortho i j hij := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, D.p_ortho i j hij, TensorProduct.tmul_zero]
  p_block_ne i j hij := by
    rw [D.baseChangeWed_mk K, one_smul, D.p_block_ne i j hij, Matrix.map_zero _ (map_zero _)]
  p_rank_col i := by
    rw [D.baseChangeWed_mk K, one_smul]
    have hM : D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i *
        D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i =
        D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i := by
      have := congrFun (congrArg (fun x => D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x)) (D.p_idem i).eq) i
      simpa [map_mul] using this
    exact rank_one_map_of_idem k K _ hM (D.p_rank_col i)
  p_rank_row i := by
    rw [D.baseChangeWed_mk K, one_smul]
    have hM : (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i)ᵀ *
        (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i)ᵀ =
        (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i)ᵀ := by
      rw [← Matrix.transpose_mul]
      have := congrFun (congrArg (fun x => D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x)) (D.p_idem i).eq) i
      have hmul : D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i *
          D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i =
          D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i := by
        simpa [map_mul] using this
      rw [hmul]
    rw [← Matrix.transpose_map]
    exact rank_one_map_of_idem k K _ hM (D.p_rank_row i)
  p_trace i := by
    rw [D.baseChangeWed_mk K, one_smul]
    change ∑ r : Fin (D.d i), algebraMap k K (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i r r) = 1
    rw [← map_sum]
    have htr := D.p_trace i
    change ∑ r : Fin (D.d i), D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i r r = 1 at htr
    rw [htr, map_one]

theorem SplitData.baseChange_wed_mk [Module.Finite k Γ] (D : SplitData k Γ)
    (K : Type u) [Field K] [Algebra k K] (c : K) (x : Γ) (j : Fin D.m) :
    (D.baseChange K).wed (Ideal.Quotient.mk (Ring.jacobson (K ⊗[k] Γ)) (c ⊗ₜ[k] x)) j =
      c • (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x) j).map (algebraMap k K) :=
  D.baseChangeWed_mk K c x j

end SplitDataBaseChange

section BimodBaseChange

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Base change `K ⊗[k] B` of a `k`-module (and `Γ`-bimodule) `B`, wrapped as a clean top-level
structure to keep typeclass resolution fast and diamond-free. -/
structure BimodBaseChange (B : Type u) [AddCommGroup B] [Module k B] where
  val : K ⊗[k] B

namespace BimodBaseChange

variable {k K}

@[ext] theorem ext {B : Type u} [AddCommGroup B] [Module k B]
    {x y : BimodBaseChange k K B} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h

instance {B : Type u} [AddCommGroup B] [Module k B] : AddCommGroup (BimodBaseChange k K B) where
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

instance {B : Type u} [AddCommGroup B] [Module k B] : Module K (BimodBaseChange k K B) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul K x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul K x.val)

/-- Underlying `K`-linear equivalence `BimodBaseChange k K B ≃ₗ[K] K ⊗[k] B`. -/
def equiv {B : Type u} [AddCommGroup B] [Module k B] :
    BimodBaseChange k K B ≃ₗ[K] (K ⊗[k] B) where
  toFun := BimodBaseChange.val
  invFun := BimodBaseChange.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance {B : Type u} [AddCommGroup B] [Module k B] [Module.Finite k B] :
    Module.Finite K (BimodBaseChange k K B) :=
  Module.Finite.equiv (equiv (k := k) (K := K) (B := B)).symm

/-- `k`-linear left action map `(K ⊗[k] Γ) →ₗ[k] Module.End K (K ⊗[k] B)`. -/
noncomputable def leftActionLin {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B] :
    (K ⊗[k] Γ) →ₗ[k] Module.End K (K ⊗[k] B) :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun r =>
            { toFun := fun w => TensorProduct.map (LinearMap.mulLeft k c)
                { toFun := fun b => r • b
                  map_add' := fun b₁ b₂ => smul_add r b₁ b₂
                  map_smul' := fun a b => (smul_comm a r b).symm } w
              map_add' := fun w₁ w₂ => map_add _ w₁ w₂
              map_smul' := fun d w => by
                induction w using TensorProduct.inductionOn with
                | tmul c' b =>
                  change (c * (d * c')) ⊗ₜ[k] (r • b) = (d * (c * c')) ⊗ₜ[k] (r • b)
                  rw [mul_left_comm]
                | add w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂] }
          map_add' := fun r₁ r₂ => LinearMap.ext fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c' b =>
              change (c * c') ⊗ₜ[k] ((r₁ + r₂) • b) = (c * c') ⊗ₜ[k] (r₁ • b) + (c * c') ⊗ₜ[k] (r₂ • b)
              rw [add_smul, TensorProduct.tmul_add]
            | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          map_smul' := fun a r => LinearMap.ext fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c' b =>
              change (c * c') ⊗ₜ[k] ((a • r) • b) = a • ((c * c') ⊗ₜ[k] (r • b))
              rw [smul_assoc, TensorProduct.tmul_smul]
            | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂] }
      map_add' := fun c₁ c₂ => LinearMap.ext fun r => LinearMap.ext fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((c₁ + c₂) * c') ⊗ₜ[k] (r • b) = (c₁ * c') ⊗ₜ[k] (r • b) + (c₂ * c') ⊗ₜ[k] (r • b)
          rw [add_mul, TensorProduct.add_tmul]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      map_smul' := fun a c => LinearMap.ext fun r => LinearMap.ext fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((a • c) * c') ⊗ₜ[k] (r • b) = a • ((c * c') ⊗ₜ[k] (r • b))
          rw [smul_mul_assoc, TensorProduct.smul_tmul']
        | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂] }

/-- Left `(K ⊗[k] Γ)`-action homomorphism on `K ⊗[k] B`. -/
noncomputable def leftActionHom {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B] :
    (K ⊗[k] Γ) →+* Module.End K (K ⊗[k] B) where
  toFun := leftActionLin (k := k) (K := K) (Γ := Γ) (B := B)
  map_one' := LinearMap.ext fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul c' b =>
      change (1 * c') ⊗ₜ[k] ((1 : Γ) • b) = c' ⊗ₜ[k] b
      rw [one_mul, one_smul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, one_apply_eq_self] at h₁ h₂ ⊢; rw [h₁, h₂]
  map_mul' u v := LinearMap.ext fun w => by
    induction u using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul c₂ r₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((c₁ * c₂) * c') ⊗ₜ[k] ((r₁ * r₂) • b) = (c₁ * (c₂ * c')) ⊗ₜ[k] (r₁ • (r₂ • b))
          rw [mul_assoc, mul_smul]
        | add w₁ w₂ h₁ h₂ =>
          simp only [map_add, mul_apply_eq_comp] at h₁ h₂ ⊢; rw [h₁, h₂]
      | add v₁ v₂ h₁ h₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply, mul_apply_eq_comp] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add u₁ u₂ h₁ h₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, mul_apply_eq_comp] at h₁ h₂ ⊢
      rw [h₁, h₂]
  map_zero' := (leftActionLin (k := k) (K := K) (Γ := Γ) (B := B)).map_zero
  map_add' u v := (leftActionLin (k := k) (K := K) (Γ := Γ) (B := B)).map_add u v

noncomputable instance {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B] :
    Module (K ⊗[k] Γ) (BimodBaseChange k K B) where
  smul u x := ⟨leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) u x.val⟩
  one_smul x := ext (by
    change leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) 1 x.val = x.val
    rw [map_one]; rfl)
  mul_smul u v x := ext (by
    change leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) (u * v) x.val =
      leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) u
        (leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) v x.val)
    rw [map_mul]; rfl)
  smul_zero u := ext (map_zero _)
  smul_add u x y := ext (map_add _ x.val y.val)
  add_smul u v x := ext (by
    change leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) (u + v) x.val =
      leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) u x.val +
        leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) v x.val
    rw [map_add]; rfl)
  zero_smul x := ext (by
    change leftActionHom (k := k) (K := K) (Γ := Γ) (B := B) 0 x.val = 0
    rw [map_zero]; rfl)

/-- `k`-linear right action map `(K ⊗[k] Γ) →ₗ[k] Module.End K (K ⊗[k] B)`. -/
noncomputable def rightActionLin {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B] :
    (K ⊗[k] Γ) →ₗ[k] Module.End K (K ⊗[k] B) :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun r =>
            { toFun := fun w => TensorProduct.map (LinearMap.mulLeft k c)
                { toFun := fun b => MulOpposite.op r • b
                  map_add' := fun b₁ b₂ => smul_add (MulOpposite.op r) b₁ b₂
                  map_smul' := fun a b => (smul_comm a (MulOpposite.op r) b).symm } w
              map_add' := fun w₁ w₂ => map_add _ w₁ w₂
              map_smul' := fun d w => by
                induction w using TensorProduct.inductionOn with
                | tmul c' b =>
                  change (c * (d * c')) ⊗ₜ[k] (MulOpposite.op r • b) =
                    (d * (c * c')) ⊗ₜ[k] (MulOpposite.op r • b)
                  rw [mul_left_comm]
                | add w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂] }
          map_add' := fun r₁ r₂ => LinearMap.ext fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c' b =>
              change (c * c') ⊗ₜ[k] (MulOpposite.op (r₁ + r₂) • b) =
                (c * c') ⊗ₜ[k] (MulOpposite.op r₁ • b) + (c * c') ⊗ₜ[k] (MulOpposite.op r₂ • b)
              rw [MulOpposite.op_add, add_smul, TensorProduct.tmul_add]
            | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          map_smul' := fun a r => LinearMap.ext fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c' b =>
              change (c * c') ⊗ₜ[k] (MulOpposite.op (a • r) • b) =
                a • ((c * c') ⊗ₜ[k] (MulOpposite.op r • b))
              rw [MulOpposite.op_smul, smul_assoc, TensorProduct.tmul_smul]
            | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂] }
      map_add' := fun c₁ c₂ => LinearMap.ext fun r => LinearMap.ext fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((c₁ + c₂) * c') ⊗ₜ[k] (MulOpposite.op r • b) =
            (c₁ * c') ⊗ₜ[k] (MulOpposite.op r • b) + (c₂ * c') ⊗ₜ[k] (MulOpposite.op r • b)
          rw [add_mul, TensorProduct.add_tmul]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      map_smul' := fun a c => LinearMap.ext fun r => LinearMap.ext fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((a • c) * c') ⊗ₜ[k] (MulOpposite.op r • b) =
            a • ((c * c') ⊗ₜ[k] (MulOpposite.op r • b))
          rw [smul_mul_assoc, TensorProduct.smul_tmul']
        | add w₁ w₂ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂] }

/-- Right `(K ⊗[k] Γ)`-action (i.e. left `(K ⊗[k] Γ)ᵐᵒᵖ`-action) homomorphism on `K ⊗[k] B`. -/
noncomputable def rightActionHom {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B] :
    (K ⊗[k] Γ)ᵐᵒᵖ →+* Module.End K (K ⊗[k] B) where
  toFun u := rightActionLin (k := k) (K := K) (Γ := Γ) (B := B) u.unop
  map_one' := LinearMap.ext fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul c' b =>
      change (1 * c') ⊗ₜ[k] (MulOpposite.op (1 : Γ) • b) = c' ⊗ₜ[k] b
      rw [one_mul, MulOpposite.op_one, one_smul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, one_apply_eq_self] at h₁ h₂ ⊢; rw [h₁, h₂]
  map_mul' u v := LinearMap.ext fun w => by
    obtain ⟨u'⟩ := u; obtain ⟨v'⟩ := v
    induction u' using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction v' using TensorProduct.inductionOn with
      | tmul c₂ r₂ =>
        change rightActionLin ((c₂ ⊗ₜ[k] r₂) * (c₁ ⊗ₜ[k] r₁)) w =
          rightActionLin (c₁ ⊗ₜ[k] r₁) (rightActionLin (c₂ ⊗ₜ[k] r₂) w)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        induction w using TensorProduct.inductionOn with
        | tmul c' b =>
          change ((c₂ * c₁) * c') ⊗ₜ[k] (MulOpposite.op (r₂ * r₁) • b) =
            (c₁ * (c₂ * c')) ⊗ₜ[k] (MulOpposite.op r₁ • (MulOpposite.op r₂ • b))
          rw [mul_comm c₂ c₁, mul_assoc, MulOpposite.op_mul, mul_smul]
        | add w₁ w₂ h₁ h₂ =>
          simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | add v₁ v₂ h₁ h₂ =>
        change rightActionLin ((v₁ + v₂) * (c₁ ⊗ₜ[k] r₁)) w =
          rightActionLin (c₁ ⊗ₜ[k] r₁) (rightActionLin (v₁ + v₂) w)
        rw [add_mul, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change rightActionLin (v' * (u₁ + u₂)) w =
        rightActionLin (u₁ + u₂) (rightActionLin v' w)
      rw [mul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) h₁ h₂
  map_zero' := (rightActionLin (k := k) (K := K) (Γ := Γ) (B := B)).map_zero
  map_add' u v := (rightActionLin (k := k) (K := K) (Γ := Γ) (B := B)).map_add u.unop v.unop

noncomputable instance {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B] :
    Module (K ⊗[k] Γ)ᵐᵒᵖ (BimodBaseChange k K B) where
  smul u x := ⟨rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) u x.val⟩
  one_smul x := ext (by
    change rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) 1 x.val = x.val
    rw [map_one]; rfl)
  mul_smul u v x := ext (by
    change rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) (u * v) x.val =
      rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) u
        (rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) v x.val)
    rw [map_mul]; rfl)
  smul_zero u := ext (map_zero _)
  smul_add u x y := ext (map_add _ x.val y.val)
  add_smul u v x := ext (by
    change rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) (u + v) x.val =
      rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) u x.val +
        rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) v x.val
    rw [map_add]; rfl)
  zero_smul x := ext (by
    change rightActionHom (k := k) (K := K) (Γ := Γ) (B := B) 0 x.val = 0
    rw [map_zero]; rfl)

theorem smul_left_tmul {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B]
    (c₁ c₂ : K) (r : Γ) (b : B) :
    (c₁ ⊗ₜ[k] r : K ⊗[k] Γ) • BimodBaseChange.mk (c₂ ⊗ₜ[k] b) =
      BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] (r • b)) := rfl

theorem smul_right_tmul {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B]
    (c₁ c₂ : K) (r : Γ) (b : B) :
    MulOpposite.op (c₁ ⊗ₜ[k] r : K ⊗[k] Γ) • BimodBaseChange.mk (c₂ ⊗ₜ[k] b) =
      BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] (MulOpposite.op r • b)) := rfl

instance {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    SMulCommClass (K ⊗[k] Γ) (K ⊗[k] Γ)ᵐᵒᵖ (BimodBaseChange k K B) where
  smul_comm u v x := by
    obtain ⟨v'⟩ := v; obtain ⟨w⟩ := x
    apply ext
    induction u using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction v' using TensorProduct.inductionOn with
      | tmul c₂ r₂ =>
        induction w using TensorProduct.inductionOn with
        | tmul c₃ b =>
          change (c₁ * (c₂ * c₃)) ⊗ₜ[k] (r₁ • (MulOpposite.op r₂ • b)) =
            (c₂ * (c₁ * c₃)) ⊗ₜ[k] (MulOpposite.op r₂ • (r₁ • b))
          rw [mul_left_comm, smul_comm]
        | add w₁ w₂ h₁ h₂ =>
          change leftActionHom (c₁ ⊗ₜ[k] r₁) (rightActionHom (MulOpposite.op (c₂ ⊗ₜ[k] r₂)) (w₁ + w₂)) =
            rightActionHom (MulOpposite.op (c₂ ⊗ₜ[k] r₂)) (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | add v₁ v₂ h₁ h₂ =>
        change leftActionHom (c₁ ⊗ₜ[k] r₁) (rightActionHom (MulOpposite.op v₁ + MulOpposite.op v₂) w) =
          rightActionHom (MulOpposite.op v₁ + MulOpposite.op v₂) (leftActionHom (c₁ ⊗ₜ[k] r₁) w)
        simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change leftActionHom (u₁ + u₂) (rightActionHom (MulOpposite.op v') w) =
        rightActionHom (MulOpposite.op v') (leftActionHom (u₁ + u₂) w)
      simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂

instance {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B] :
    IsScalarTower K (K ⊗[k] Γ) (BimodBaseChange k K B) where
  smul_assoc c u x := by
    obtain ⟨w⟩ := x
    apply ext
    induction u using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul c₂ b =>
        change ((c * c₁) * c₂) ⊗ₜ[k] (r₁ • b) = (c * (c₁ * c₂)) ⊗ₜ[k] (r₁ • b)
        rw [mul_assoc]
      | add w₁ w₂ h₁ h₂ =>
        change leftActionHom (c • (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂) = c • leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂)
        rw [map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change leftActionHom (c • (u₁ + u₂)) w = c • leftActionHom (u₁ + u₂) w
      rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add]
      exact congrArg₂ (· + ·) h₁ h₂

instance {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B] :
    IsScalarTower K (K ⊗[k] Γ)ᵐᵒᵖ (BimodBaseChange k K B) where
  smul_assoc c u x := by
    obtain ⟨u'⟩ := u; obtain ⟨w⟩ := x
    apply ext
    induction u' using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul c₂ b =>
        change ((c * c₁) * c₂) ⊗ₜ[k] (MulOpposite.op r₁ • b) = (c * (c₁ * c₂)) ⊗ₜ[k] (MulOpposite.op r₁ • b)
        rw [mul_assoc]
      | add w₁ w₂ h₁ h₂ =>
        change rightActionHom (MulOpposite.op (c • (c₁ ⊗ₜ[k] r₁))) (w₁ + w₂) =
          c • rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂)
        rw [map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change rightActionHom (MulOpposite.op (c • (u₁ + u₂))) w =
        c • rightActionHom (MulOpposite.op (u₁ + u₂)) w
      rw [smul_add, MulOpposite.op_add, MulOpposite.op_add, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, smul_add]
      exact congrArg₂ (· + ·) h₁ h₂

/-- Base change of a bimodule homomorphism. -/
noncomputable def mapHom {Γ B₁ B₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    (f : BimodHom Γ B₁ B₂) :
    BimodHom (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂) :=
  let fk : B₁ →ₗ[k] B₂ :=
    { toFun := f.toFun
      map_add' := f.map_add'
      map_smul' := fun a x => by
        change f.toFun (a • x) = a • f.toFun x
        rw [← algebraMap_smul Γ a x, ← algebraMap_smul Γ a (f.toFun x)]
        exact f.map_smul_left' _ x }
  let g : (K ⊗[k] B₁) →ₗ[K] (K ⊗[k] B₂) := LinearMap.baseChange K fk
  { toFun := fun x => ⟨g x.val⟩
    map_add' := fun x y => ext (map_add g x.val y.val)
    map_smul_left' := fun u ⟨w⟩ => by
      apply ext
      induction u using TensorProduct.inductionOn with
      | tmul c₁ r₁ =>
        induction w using TensorProduct.inductionOn with
        | tmul c₂ b =>
          change (c₁ * c₂) ⊗ₜ[k] f.toFun (r₁ • b) = (c₁ * c₂) ⊗ₜ[k] (r₁ • f.toFun b)
          rw [f.map_smul_left']
        | add w₁ w₂ h₁ h₂ =>
          change g (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂)) = leftActionHom (c₁ ⊗ₜ[k] r₁) (g (w₁ + w₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | add u₁ u₂ h₁ h₂ =>
        change g (leftActionHom (u₁ + u₂) w) = leftActionHom (u₁ + u₂) (g w)
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    map_smul_right' := fun u ⟨w⟩ => by
      obtain ⟨u'⟩ := u
      apply ext
      induction u' using TensorProduct.inductionOn with
      | tmul c₁ r₁ =>
        induction w using TensorProduct.inductionOn with
        | tmul c₂ b =>
          change (c₁ * c₂) ⊗ₜ[k] f.toFun (MulOpposite.op r₁ • b) =
            (c₁ * c₂) ⊗ₜ[k] (MulOpposite.op r₁ • f.toFun b)
          rw [f.map_smul_right']
        | add w₁ w₂ h₁ h₂ =>
          change g (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂)) =
            rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (g (w₁ + w₂))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | add u₁ u₂ h₁ h₂ =>
        change g (rightActionHom (MulOpposite.op (u₁ + u₂)) w) =
          rightActionHom (MulOpposite.op (u₁ + u₂)) (g w)
        rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]
        exact congrArg₂ (· + ·) h₁ h₂ }

theorem mapHom_mk_tmul {Γ B₁ B₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    (f : BimodHom Γ B₁ B₂) (c : K) (b : B₁) :
    (mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk (c ⊗ₜ[k] b)) =
      BimodBaseChange.mk (c ⊗ₜ[k] f.toFun b) := rfl

/-- Regular bimodule equivalence `BimodBaseChange k K Γ ≃ (K ⊗[k] Γ)`. -/
noncomputable def regEquiv (Γ : Type u) [Ring Γ] [Algebra k Γ] :
    BimodEquiv (K ⊗[k] Γ) (BimodBaseChange k K Γ) (K ⊗[k] Γ) where
  toFun x := x.val
  invFun w := BimodBaseChange.mk w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul_left' u x := by
    obtain ⟨w⟩ := x
    induction u using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul c₂ r₂ =>
        change (c₁ * c₂) ⊗ₜ[k] (r₁ * r₂) = (c₁ ⊗ₜ[k] r₁) * (c₂ ⊗ₜ[k] r₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
      | add w₁ w₂ h₁ h₂ =>
        change leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂) = (c₁ ⊗ₜ[k] r₁) * (w₁ + w₂)
        rw [map_add, mul_add]; exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change leftActionHom (u₁ + u₂) w = (u₁ + u₂) * w
      rw [map_add, LinearMap.add_apply, add_mul]; exact congrArg₂ (· + ·) h₁ h₂
  map_smul_right' u x := by
    obtain ⟨u'⟩ := u; obtain ⟨w⟩ := x
    induction u' using TensorProduct.inductionOn with
    | tmul c₁ r₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul c₂ r₂ =>
        change (c₁ * c₂) ⊗ₜ[k] (r₂ * r₁) = (c₂ ⊗ₜ[k] r₂) * (c₁ ⊗ₜ[k] r₁)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm c₁ c₂]
      | add w₁ w₂ h₁ h₂ =>
        change rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂) = (w₁ + w₂) * (c₁ ⊗ₜ[k] r₁)
        rw [map_add, add_mul]; exact congrArg₂ (· + ·) h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      change rightActionHom (MulOpposite.op (u₁ + u₂)) w = w * (u₁ + u₂)
      rw [MulOpposite.op_add, map_add, LinearMap.add_apply, mul_add]; exact congrArg₂ (· + ·) h₁ h₂

/-- Base change preserves left projectivity for finite-dimensional left `Γ`-modules. -/
theorem leftProjective {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γ B] [IsScalarTower k Γ B]
    [Module.Finite k B] [Module.Projective Γ B] :
    Module.Projective (K ⊗[k] Γ) (BimodBaseChange k K B) := by
  let b := Module.finBasis k B
  let d := Module.finrank k B
  let π : (Fin d → Γ) →ₗ[Γ] B :=
    { toFun := fun v => ∑ i, v i • b i
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := fun x => by
    refine ⟨fun i => algebraMap k Γ (b.repr x i), ?_⟩
    change ∑ i, algebraMap k Γ (b.repr x i) • b i = x
    simp_rw [algebraMap_smul]
    exact b.sum_repr x
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  let πk : (Fin d → Γ) →ₗ[k] B := π.restrictScalars k
  let σk : B →ₗ[k] (Fin d → Γ) := σ.restrictScalars k
  let ePiTo : (K ⊗[k] (Fin d → Γ)) →ₗ[k] (Fin d → K ⊗[k] Γ) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun v i => c ⊗ₜ[k] v i
            map_add' := fun v₁ v₂ => by funext i; exact TensorProduct.tmul_add c (v₁ i) (v₂ i)
            map_smul' := fun a v => by funext i; exact TensorProduct.tmul_smul a c (v i) }
        map_add' := fun c₁ c₂ => LinearMap.ext fun v => by funext i; exact TensorProduct.add_tmul c₁ c₂ (v i)
        map_smul' := fun a c => LinearMap.ext fun v => by
          funext i; exact (TensorProduct.smul_tmul' a c (v i)).symm }
  let ePi : (K ⊗[k] (Fin d → Γ)) ≃ₗ[K] (Fin d → K ⊗[k] Γ) :=
    { toFun := ePiTo
      invFun := fun f => ∑ i : Fin d, TensorProduct.map LinearMap.id (LinearMap.single k (fun _ : Fin d => Γ) i) (f i)
      left_inv := fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c v =>
          change ∑ i : Fin d, c ⊗ₜ[k] Pi.single i (v i) = c ⊗ₜ[k] v
          rw [← TensorProduct.tmul_sum]
          congr 1; funext j; simp
        | add w₁ w₂ h₁ h₂ =>
          simp only [map_add, Pi.add_apply, Finset.sum_add_distrib] at h₁ h₂ ⊢
          rw [h₁, h₂]
      right_inv := fun f => by
        funext j
        simp only [map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · induction f j using TensorProduct.inductionOn with
          | tmul c r => simp [ePiTo]
          | add u₁ u₂ h₁ h₂ => simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
        · intro i _ hij
          induction f i using TensorProduct.inductionOn with
          | tmul c r => change c ⊗ₜ[k] (Pi.single i r : Fin d → Γ) j = 0; simp [Pi.single_eq_of_ne hij.symm]
          | add u₁ u₂ h₁ h₂ => simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      map_add' := map_add ePiTo
      map_smul' := fun d₀ w => by
        induction w using TensorProduct.inductionOn with
        | tmul c v => funext i; rfl
        | add w₁ w₂ h₁ h₂ =>
          change ePiTo (d₀ • (w₁ + w₂)) = d₀ • ePiTo (w₁ + w₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let πK : (Fin d → K ⊗[k] Γ) →ₗ[K ⊗[k] Γ] BimodBaseChange k K B :=
    { toFun := fun f => ⟨LinearMap.baseChange K πk (ePi.symm f)⟩
      map_add' := fun f₁ f₂ => ext (by rw [map_add, map_add]; rfl)
      map_smul' := fun u f => by
        apply ext
        induction u using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          change LinearMap.baseChange K πk (ePi.symm (fun i => (c₁ ⊗ₜ[k] r₁) * f i)) =
            leftActionHom (c₁ ⊗ₜ[k] r₁) (LinearMap.baseChange K πk (ePi.symm f))
          simp only [ePi, LinearEquiv.coe_symm_mk, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          induction f i using TensorProduct.inductionOn with
          | tmul c₂ r₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change (c₁ * c₂) ⊗ₜ[k] π (Pi.single i (r₁ * r₂)) = (c₁ * c₂) ⊗ₜ[k] (r₁ • π (Pi.single i r₂))
            have hsing : (Pi.single i (r₁ * r₂) : Fin d → Γ) = r₁ • Pi.single i r₂ := by
              funext j; by_cases hji : j = i <;> simp [hji]
            rw [hsing, π.map_smul]
          | add u₁ u₂ h₁ h₂ =>
            simp only [mul_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          have hadd : (u₁ + u₂) • f = u₁ • f + u₂ • f := add_smul u₁ u₂ f
          change LinearMap.baseChange K πk (ePi.symm ((u₁ + u₂) • f)) =
            leftActionHom (u₁ + u₂) (LinearMap.baseChange K πk (ePi.symm f))
          rw [hadd, map_add, map_add, map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂ }
  let σK : BimodBaseChange k K B →ₗ[K ⊗[k] Γ] (Fin d → K ⊗[k] Γ) :=
    { toFun := fun x => ePi (LinearMap.baseChange K σk x.val)
      map_add' := fun x₁ x₂ => by
        change ePi (LinearMap.baseChange K σk (x₁.val + x₂.val)) = _
        rw [map_add, map_add]
      map_smul' := fun u ⟨w⟩ => by
        induction u using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ b₀ =>
            funext i
            change (c₁ * c₂) ⊗ₜ[k] σ (r₁ • b₀) i = (c₁ ⊗ₜ[k] r₁) * (c₂ ⊗ₜ[k] σ b₀ i)
            rw [Algebra.TensorProduct.tmul_mul_tmul, σ.map_smul]; rfl
          | add w₁ w₂ h₁ h₂ =>
            change ePi (LinearMap.baseChange K σk (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂))) =
              (c₁ ⊗ₜ[k] r₁) • ePi (LinearMap.baseChange K σk (w₁ + w₂))
            rw [map_add, map_add, map_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change ePi (LinearMap.baseChange K σk (leftActionHom (u₁ + u₂) w)) =
            (u₁ + u₂) • ePi (LinearMap.baseChange K σk w)
          rw [map_add, LinearMap.add_apply, map_add, map_add, add_smul]; exact congrArg₂ (· + ·) h₁ h₂ }
  have hcomp : πK.comp σK = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨w⟩; apply ext
    change LinearMap.baseChange K πk (ePi.symm (ePi (LinearMap.baseChange K σk w))) = w
    rw [ePi.symm_apply_apply]
    induction w using TensorProduct.inductionOn with
    | tmul c b₀ =>
      change c ⊗ₜ[k] π (σ b₀) = c ⊗ₜ[k] b₀
      have := LinearMap.congr_fun hσ b₀; exact congrArg (c ⊗ₜ[k] ·) this
    | add w₁ w₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  exact Module.Projective.of_split σK πK hcomp

/-- Base change preserves right projectivity for finite-dimensional right `Γ`-modules. -/
theorem rightProjective {Γ B : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B] [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γᵐᵒᵖ B] :
    Module.Projective (K ⊗[k] Γ)ᵐᵒᵖ (BimodBaseChange k K B) := by
  let b := Module.finBasis k B
  let d := Module.finrank k B
  let π : (Fin d → Γᵐᵒᵖ) →ₗ[Γᵐᵒᵖ] B :=
    { toFun := fun v => ∑ i, v i • b i
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := fun x => by
    refine ⟨fun i => algebraMap k Γᵐᵒᵖ (b.repr x i), ?_⟩
    change ∑ i, algebraMap k Γᵐᵒᵖ (b.repr x i) • b i = x
    simp_rw [algebraMap_smul]
    exact b.sum_repr x
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  let πk : (Fin d → Γᵐᵒᵖ) →ₗ[k] B := π.restrictScalars k
  let σk : B →ₗ[k] (Fin d → Γᵐᵒᵖ) := σ.restrictScalars k
  let eOpTo : (K ⊗[k] Γᵐᵒᵖ) →ₗ[k] (K ⊗[k] Γ)ᵐᵒᵖ :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun r => MulOpposite.op (c ⊗ₜ[k] r.unop)
            map_add' := fun r₁ r₂ => by rw [MulOpposite.unop_add, TensorProduct.tmul_add, MulOpposite.op_add]
            map_smul' := fun a r => by
              apply MulOpposite.unop_injective
              change c ⊗ₜ[k] (a • r).unop = a • (c ⊗ₜ[k] r.unop)
              rw [MulOpposite.unop_smul, TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun r => by
          change MulOpposite.op ((c₁ + c₂) ⊗ₜ[k] r.unop) =
            MulOpposite.op (c₁ ⊗ₜ[k] r.unop) + MulOpposite.op (c₂ ⊗ₜ[k] r.unop)
          rw [TensorProduct.add_tmul, MulOpposite.op_add]
        map_smul' := fun a c => LinearMap.ext fun r => by
          apply MulOpposite.unop_injective
          change (a • c) ⊗ₜ[k] r.unop = a • (c ⊗ₜ[k] r.unop)
          exact (TensorProduct.smul_tmul' a c r.unop).symm }
  let eOp : (K ⊗[k] Γᵐᵒᵖ) ≃ₗ[K] (K ⊗[k] Γ)ᵐᵒᵖ :=
    { toFun := eOpTo
      invFun := fun u => TensorProduct.map LinearMap.id
        { toFun := MulOpposite.op, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } u.unop
      left_inv := fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c r => simp [eOpTo]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, MulOpposite.unop_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      right_inv := fun ⟨u⟩ => by
        apply MulOpposite.unop_injective
        induction u using TensorProduct.inductionOn with
        | tmul c r => rfl
        | add u₁ u₂ h₁ h₂ =>
          change (eOpTo (TensorProduct.map LinearMap.id _ (u₁ + u₂))).unop = u₁ + u₂
          rw [map_add, map_add, MulOpposite.unop_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_add' := map_add eOpTo
      map_smul' := fun d₀ w => by
        induction w using TensorProduct.inductionOn with
        | tmul c r => rfl
        | add w₁ w₂ h₁ h₂ =>
          change eOpTo (d₀ • (w₁ + w₂)) = d₀ • eOpTo (w₁ + w₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let ePiTo : (K ⊗[k] (Fin d → Γᵐᵒᵖ)) →ₗ[k] (Fin d → (K ⊗[k] Γ)ᵐᵒᵖ) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun v i => MulOpposite.op (c ⊗ₜ[k] (v i).unop)
            map_add' := fun v₁ v₂ => by funext i; simp [TensorProduct.tmul_add]
            map_smul' := fun a v => by
              funext i
              apply MulOpposite.unop_injective
              change c ⊗ₜ[k] (a • v i).unop = a • (c ⊗ₜ[k] (v i).unop)
              rw [MulOpposite.unop_smul, TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun v => by funext i; simp [TensorProduct.add_tmul]
        map_smul' := fun a c => LinearMap.ext fun v => by
          funext i
          apply MulOpposite.unop_injective
          change (a • c) ⊗ₜ[k] (v i).unop = a • (c ⊗ₜ[k] (v i).unop)
          exact (TensorProduct.smul_tmul' a c (v i).unop).symm }
  let ePi : (K ⊗[k] (Fin d → Γᵐᵒᵖ)) ≃ₗ[K] (Fin d → (K ⊗[k] Γ)ᵐᵒᵖ) :=
    { toFun := ePiTo
      invFun := fun f => ∑ i : Fin d,
        TensorProduct.map LinearMap.id (LinearMap.single k (fun _ : Fin d => Γᵐᵒᵖ) i) (eOp.symm (f i))
      left_inv := fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c v =>
          change ∑ i : Fin d, c ⊗ₜ[k] Pi.single i (v i) = c ⊗ₜ[k] v
          rw [← TensorProduct.tmul_sum]; congr 1; funext j; simp
        | add w₁ w₂ h₁ h₂ =>
          simp only [map_add, Pi.add_apply, Finset.sum_add_distrib] at h₁ h₂ ⊢; rw [h₁, h₂]
      right_inv := fun f => by
        funext j
        simp only [map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · obtain ⟨u⟩ := f j
          induction u using TensorProduct.inductionOn with
          | tmul c r =>
            change MulOpposite.op (c ⊗ₜ[k] ((Pi.single j (MulOpposite.op r) : Fin d → Γᵐᵒᵖ) j).unop) =
              MulOpposite.op (c ⊗ₜ[k] r)
            rw [Pi.single_eq_same]; rfl
          | add u₁ u₂ h₁ h₂ =>
            change ePiTo (TensorProduct.map LinearMap.id _ (eOp.symm (MulOpposite.op u₁ + MulOpposite.op u₂))) j = _
            rw [map_add, map_add, map_add, Pi.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
        · intro i _ hij
          obtain ⟨u⟩ := f i
          induction u using TensorProduct.inductionOn with
          | tmul c r =>
            change MulOpposite.op (c ⊗ₜ[k] ((Pi.single i (MulOpposite.op r) : Fin d → Γᵐᵒᵖ) j).unop) = 0
            simp [Pi.single_eq_of_ne hij.symm]
          | add u₁ u₂ h₁ h₂ =>
            change ePiTo (TensorProduct.map LinearMap.id _ (eOp.symm (MulOpposite.op u₁ + MulOpposite.op u₂))) j = 0
            rw [map_add, map_add, map_add, Pi.add_apply]
            exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)
        · intro h; exact absurd (Finset.mem_univ j) h
      map_add' := map_add ePiTo
      map_smul' := fun d₀ w => by
        induction w using TensorProduct.inductionOn with
        | tmul c v => funext i; rfl
        | add w₁ w₂ h₁ h₂ =>
          change ePiTo (d₀ • (w₁ + w₂)) = d₀ • ePiTo (w₁ + w₂)
          rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let πK : (Fin d → (K ⊗[k] Γ)ᵐᵒᵖ) →ₗ[(K ⊗[k] Γ)ᵐᵒᵖ] BimodBaseChange k K B :=
    { toFun := fun f => ⟨LinearMap.baseChange K πk (ePi.symm f)⟩
      map_add' := fun f₁ f₂ => ext (by rw [map_add, map_add]; rfl)
      map_smul' := fun u f => by
        obtain ⟨u'⟩ := u
        apply ext
        induction u' using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          change LinearMap.baseChange K πk (ePi.symm (fun i => MulOpposite.op (c₁ ⊗ₜ[k] r₁) * f i)) =
            rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (LinearMap.baseChange K πk (ePi.symm f))
          simp only [ePi, LinearEquiv.coe_symm_mk, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨w⟩ := f i
          induction w using TensorProduct.inductionOn with
          | tmul c₂ r₂ =>
            have hmul : MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op (c₂ ⊗ₜ[k] r₂) =
                MulOpposite.op ((c₂ * c₁) ⊗ₜ[k] (r₂ * r₁)) := by
              rw [← MulOpposite.op_mul, Algebra.TensorProduct.tmul_mul_tmul]
            change LinearMap.baseChange K πk (TensorProduct.map LinearMap.id _
              (eOp.symm (MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op (c₂ ⊗ₜ[k] r₂)))) = _
            rw [hmul]
            change (c₂ * c₁) ⊗ₜ[k] π (Pi.single i (MulOpposite.op (r₂ * r₁))) =
              (c₁ * c₂) ⊗ₜ[k] (MulOpposite.op r₁ • π (Pi.single i (MulOpposite.op r₂)))
            have hsing : (Pi.single i (MulOpposite.op (r₂ * r₁)) : Fin d → Γᵐᵒᵖ) =
                MulOpposite.op r₁ • Pi.single i (MulOpposite.op r₂) := by
              funext j; by_cases hji : j = i <;> simp [hji, MulOpposite.op_mul]
            rw [hsing, π.map_smul, mul_comm c₂ c₁]
          | add w₁ w₂ h₁ h₂ =>
            have h1 : MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op (w₁ + w₂) =
                MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op w₁ +
                MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op w₂ := by
              rw [MulOpposite.op_add, mul_add]
            change LinearMap.baseChange K πk (TensorProduct.map LinearMap.id _ (eOp.symm (MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op (w₁ + w₂)))) =
              rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (LinearMap.baseChange K πk (TensorProduct.map LinearMap.id _ (eOp.symm (MulOpposite.op (w₁ + w₂)))))
            rw [h1, map_add, map_add, map_add, MulOpposite.op_add, map_add, map_add, map_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          have hadd : MulOpposite.op (u₁ + u₂) • f = MulOpposite.op u₁ • f + MulOpposite.op u₂ • f :=
            add_smul (MulOpposite.op u₁) (MulOpposite.op u₂) f
          change LinearMap.baseChange K πk (ePi.symm (MulOpposite.op (u₁ + u₂) • f)) =
            rightActionHom (MulOpposite.op (u₁ + u₂)) (LinearMap.baseChange K πk (ePi.symm f))
          rw [hadd, map_add, map_add, MulOpposite.op_add, map_add, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂ }
  let σK : BimodBaseChange k K B →ₗ[(K ⊗[k] Γ)ᵐᵒᵖ] (Fin d → (K ⊗[k] Γ)ᵐᵒᵖ) :=
    { toFun := fun x => ePi (LinearMap.baseChange K σk x.val)
      map_add' := fun x₁ x₂ => by
        change ePi (LinearMap.baseChange K σk (x₁.val + x₂.val)) = _
        rw [map_add, map_add]
      map_smul' := fun u ⟨w⟩ => by
        obtain ⟨u'⟩ := u
        induction u' using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ b₀ =>
            funext i
            change MulOpposite.op ((c₁ * c₂) ⊗ₜ[k] (σ (MulOpposite.op r₁ • b₀) i).unop) =
              MulOpposite.op (c₁ ⊗ₜ[k] r₁) * MulOpposite.op (c₂ ⊗ₜ[k] (σ b₀ i).unop)
            rw [σ.map_smul, ← MulOpposite.op_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm c₂ c₁]
            rfl
          | add w₁ w₂ h₁ h₂ =>
            change ePi (LinearMap.baseChange K σk (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂))) =
              MulOpposite.op (c₁ ⊗ₜ[k] r₁) • ePi (LinearMap.baseChange K σk (w₁ + w₂))
            rw [map_add, map_add, map_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change ePi (LinearMap.baseChange K σk (rightActionHom (MulOpposite.op (u₁ + u₂)) w)) =
            MulOpposite.op (u₁ + u₂) • ePi (LinearMap.baseChange K σk w)
          rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add, map_add, add_smul]
          exact congrArg₂ (· + ·) h₁ h₂ }
  have hcomp : πK.comp σK = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨w⟩; apply ext
    change LinearMap.baseChange K πk (ePi.symm (ePi (LinearMap.baseChange K σk w))) = w
    rw [ePi.symm_apply_apply]
    induction w using TensorProduct.inductionOn with
    | tmul c b₀ =>
      change c ⊗ₜ[k] π (σ b₀) = c ⊗ₜ[k] b₀
      have := LinearMap.congr_fun hσ b₀; exact congrArg (c ⊗ₜ[k] ·) this
    | add w₁ w₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  exact Module.Projective.of_split σK πK hcomp

noncomputable def freeEquivToF (Γ : Type u) [Ring Γ] [Algebra k Γ] :
    (K ⊗[k] FreeBimod k Γ) →+ FreeBimod K (K ⊗[k] Γ) :=
  letI : Module k (FreeBimod K (K ⊗[k] Γ)) := Module.compHom _ (algebraMap k K)
  let f (c : K) : (Γ ⊗[k] Γ) →ₗ[k] FreeBimod K (K ⊗[k] Γ) :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => FreeBimod.mk ((c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b))
            map_add' := fun b₁ b₂ => congrArg FreeBimod.mk (by
              change (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (b₁ + b₂)) =
                (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b₁) + (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b₂)
              rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
            map_smul' := fun s b => congrArg FreeBimod.mk (by
              change (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (s • b)) =
                algebraMap k K s • ((c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b))
              have h1 : (1 : K) ⊗ₜ[k] (s • b) = (algebraMap k K s * (1 : K)) ⊗ₜ[k] b := by
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  Algebra.smul_def (R := k) (A := K) s (1 : K)]
              have h2 : (algebraMap k K s : K) • ((1 : K) ⊗ₜ[k] b) = (algebraMap k K s * (1 : K)) ⊗ₜ[k] b :=
                TensorProduct.smul_tmul' (algebraMap k K s) (1 : K) b
              rw [h1, ← h2]
              exact TensorProduct.tmul_smul (R := K) (algebraMap k K s) (c ⊗ₜ[k] a) ((1 : K) ⊗ₜ[k] b)) }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => congrArg FreeBimod.mk (by
          change (c ⊗ₜ[k] (a₁ + a₂)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) =
            (c ⊗ₜ[k] a₁) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) + (c ⊗ₜ[k] a₂) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b)
          rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
        map_smul' := fun s a => LinearMap.ext fun b => congrArg FreeBimod.mk (by
          change (c ⊗ₜ[k] (s • a)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) =
            algebraMap k K s • ((c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b))
          have h1 : c ⊗ₜ[k] (s • a) = (algebraMap k K s * c) ⊗ₜ[k] a := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              Algebra.smul_def (R := k) (A := K) s c]
          have h2 : (algebraMap k K s : K) • (c ⊗ₜ[k] a) = (algebraMap k K s * c) ⊗ₜ[k] a :=
            TensorProduct.smul_tmul' (algebraMap k K s) c a
          rw [h1, ← h2]
          exact (TensorProduct.smul_tmul' (R' := K) (R := K) (algebraMap k K s) (c ⊗ₜ[k] a) ((1 : K) ⊗ₜ[k] b)).symm) }
  let bil : K →ₗ[k] FreeBimod k Γ →ₗ[k] FreeBimod K (K ⊗[k] Γ) :=
    { toFun := fun c => (f c).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
      map_add' := fun c₁ c₂ => LinearMap.ext fun ⟨z⟩ => by
        change f (c₁ + c₂) z = f c₁ z + f c₂ z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          exact congrArg FreeBimod.mk (by
            change ((c₁ + c₂) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) =
              (c₁ ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) + (c₂ ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b)
            rw [TensorProduct.add_tmul, TensorProduct.add_tmul])
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]; abel
      map_smul' := fun s c => LinearMap.ext fun ⟨z⟩ => by
        change f (s • c) z = s • f c z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          exact congrArg FreeBimod.mk (by
            change ((s • c) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) =
              algebraMap k K s • ((c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b))
            have h1 : (s • c) ⊗ₜ[k] a = (algebraMap k K s * c) ⊗ₜ[k] a := by
              rw [Algebra.smul_def (R := k) (A := K) s c]
            have h2 : (algebraMap k K s : K) • (c ⊗ₜ[k] a) = (algebraMap k K s * c) ⊗ₜ[k] a :=
              TensorProduct.smul_tmul' (algebraMap k K s) c a
            rw [h1, ← h2]
            exact (TensorProduct.smul_tmul' (R' := K) (R := K) (algebraMap k K s) (c ⊗ₜ[k] a) ((1 : K) ⊗ₜ[k] b)).symm)
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, map_add, smul_add, h₁, h₂] }
  (TensorProduct.lift bil).toAddMonoidHom

theorem freeEquivToF_tmul (Γ : Type u) [Ring Γ] [Algebra k Γ] (c : K) (a b : Γ) :
    (freeEquivToF (k := k) (K := K) Γ (c ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b))).val =
      (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) := by
  apply congrArg FreeBimod.val
  let : Module k (FreeBimod K (K ⊗[k] Γ)) := Module.compHom _ (algebraMap k K)
  unfold freeEquivToF
  dsimp only [LinearMap.toAddMonoidHom_coe]
  rw [TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  change (TensorProduct.lift _ (a ⊗ₜ[k] b) : FreeBimod K (K ⊗[k] Γ)) = _
  rw [TensorProduct.lift.tmul]
  rfl

/-- Base change of `FreeBimod k Γ` is isomorphic to `FreeBimod K (K ⊗[k] Γ)`. -/
noncomputable def freeEquiv (Γ : Type u) [Ring Γ] [Algebra k Γ] :
    BimodEquiv (K ⊗[k] Γ) (BimodBaseChange k K (FreeBimod k Γ)) (FreeBimod K (K ⊗[k] Γ)) := by
  let toF : (K ⊗[k] FreeBimod k Γ) →+ ((K ⊗[k] Γ) ⊗[K] (K ⊗[k] Γ)) :=
    { toFun := fun w => (freeEquivToF (k := k) (K := K) Γ w).val
      map_zero' := congrArg FreeBimod.val (map_zero (freeEquivToF (k := k) (K := K) Γ))
      map_add' := fun w₁ w₂ => congrArg FreeBimod.val (map_add (freeEquivToF (k := k) (K := K) Γ) w₁ w₂) }
  let invInner (c₁ : K) (a : Γ) : (K ⊗[k] Γ) →ₗ[k] (K ⊗[k] FreeBimod k Γ) :=
    TensorProduct.lift
      { toFun := fun c₂ =>
          { toFun := fun b => (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
            map_add' := fun b₁ b₂ => by
              have h : FreeBimod.mk (a ⊗ₜ[k] (b₁ + b₂)) =
                  FreeBimod.mk (a ⊗ₜ[k] b₁) + FreeBimod.mk (a ⊗ₜ[k] b₂) :=
                congrArg FreeBimod.mk (TensorProduct.tmul_add a b₁ b₂)
              rw [h, TensorProduct.tmul_add]
            map_smul' := fun s b => by
              have h : FreeBimod.mk (a ⊗ₜ[k] (s • b)) =
                  s • FreeBimod.mk (a ⊗ₜ[k] b) :=
                congrArg FreeBimod.mk (TensorProduct.tmul_smul s a b)
              rw [h, TensorProduct.tmul_smul]; rfl }
        map_add' := fun c₂ c₂' => LinearMap.ext fun b => by
          change (c₁ * (c₂ + c₂')) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
            (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) + (c₁ * c₂') ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
          rw [mul_add, TensorProduct.add_tmul]
        map_smul' := fun s c₂ => LinearMap.ext fun b => by
          change (c₁ * (s • c₂)) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
            s • ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b))
          rw [mul_smul_comm, TensorProduct.smul_tmul'] }
  let invOuter (v : K ⊗[k] Γ) : (K ⊗[k] Γ) →ₗ[k] (K ⊗[k] FreeBimod k Γ) :=
    TensorProduct.lift
      { toFun := fun c₁ =>
          { toFun := fun a => invInner c₁ a v
            map_add' := fun a₁ a₂ => by
              induction v using TensorProduct.inductionOn with
              | tmul c₂ b =>
                have h : FreeBimod.mk ((a₁ + a₂) ⊗ₜ[k] b) =
                    FreeBimod.mk (a₁ ⊗ₜ[k] b) + FreeBimod.mk (a₂ ⊗ₜ[k] b) :=
                  congrArg FreeBimod.mk (TensorProduct.add_tmul a₁ a₂ b)
                change (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk ((a₁ + a₂) ⊗ₜ[k] b) =
                  (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a₁ ⊗ₜ[k] b) + (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a₂ ⊗ₜ[k] b)
                rw [h, TensorProduct.tmul_add]
              | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
            map_smul' := fun s a => by
              induction v using TensorProduct.inductionOn with
              | tmul c₂ b =>
                have h : FreeBimod.mk ((s • a) ⊗ₜ[k] b) = s • FreeBimod.mk (a ⊗ₜ[k] b) :=
                  congrArg FreeBimod.mk (TensorProduct.smul_tmul' s a b)
                change (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk ((s • a) ⊗ₜ[k] b) =
                  s • ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b))
                rw [h, TensorProduct.tmul_smul]
              | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂] }
        map_add' := fun c₁ c₁' => LinearMap.ext fun a => by
          change invInner (c₁ + c₁') a v = invInner c₁ a v + invInner c₁' a v
          induction v using TensorProduct.inductionOn with
          | tmul c₂ b =>
            change ((c₁ + c₁') * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
              (c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) + (c₁' * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
            rw [add_mul, TensorProduct.add_tmul]
          | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
        map_smul' := fun s c₁ => LinearMap.ext fun a => by
          change invInner (s • c₁) a v = s • invInner c₁ a v
          induction v using TensorProduct.inductionOn with
          | tmul c₂ b =>
            change ((s • c₁) * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
              s • ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b))
            rw [smul_mul_assoc, TensorProduct.smul_tmul']
          | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂] }
  let invF : ((K ⊗[k] Γ) ⊗[K] (K ⊗[k] Γ)) →ₗ[K] (K ⊗[k] FreeBimod k Γ) :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v => invOuter v u
            map_add' := fun v₁ v₂ => by
              induction u using TensorProduct.inductionOn with
              | tmul c₁ a => exact map_add (invInner c₁ a) v₁ v₂
              | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
            map_smul' := fun d v => by
              induction u using TensorProduct.inductionOn with
              | tmul c₁ a =>
                induction v using TensorProduct.inductionOn with
                | tmul c₂ b =>
                  change (c₁ * (d * c₂)) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
                    (d * (c₁ * c₂)) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
                  rw [mul_left_comm]
                | add v₁ v₂ h₁ h₂ =>
                  change invInner c₁ a (d • (v₁ + v₂)) = d • invInner c₁ a (v₁ + v₂)
                  rw [smul_add, map_add, map_add, smul_add]
                  exact congrArg₂ (· + ·) h₁ h₂
              | add u₁ u₂ h₁ h₂ =>
                rw [map_add, map_add, smul_add]
                exact congrArg₂ (· + ·) h₁ h₂ }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => map_add (invOuter v) u₁ u₂
        map_smul' := fun d u => LinearMap.ext fun v => by
          change invOuter v (d • u) = d • invOuter v u
          induction u using TensorProduct.inductionOn with
          | tmul c₁ a =>
            induction v using TensorProduct.inductionOn with
            | tmul c₂ b =>
              change ((d * c₁) * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) =
                (d * (c₁ * c₂)) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
              rw [mul_assoc]
            | add v₁ v₂ h₁ h₂ =>
              change invInner (d * c₁) a (v₁ + v₂) = d • invInner c₁ a (v₁ + v₂)
              rw [map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add u₁ u₂ h₁ h₂ =>
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂ }
  have htoF_tmul : ∀ (c : K) (a b : Γ),
      toF (c ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)) = (c ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) :=
    freeEquivToF_tmul (k := k) (K := K) Γ
  exact
    { toFun := fun x => FreeBimod.mk (toF x.val)
      invFun := fun y => BimodBaseChange.mk (invF y.val)
      left_inv := fun ⟨w⟩ => by
        apply ext
        induction w using TensorProduct.inductionOn with
        | tmul c z =>
          obtain ⟨z'⟩ := z
          induction z' using TensorProduct.inductionOn with
          | tmul a b =>
            change invF (toF (c ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b))) = c ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
            rw [htoF_tmul]
            change (c * 1) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b) = c ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)
            rw [mul_one]
          | add z₁ z₂ h₁ h₂ =>
            have h : c ⊗ₜ[k] FreeBimod.mk (z₁ + z₂) =
                c ⊗ₜ[k] FreeBimod.mk z₁ + c ⊗ₜ[k] FreeBimod.mk z₂ :=
              TensorProduct.tmul_add c (FreeBimod.mk z₁) (FreeBimod.mk z₂)
            change invF (toF (c ⊗ₜ[k] FreeBimod.mk (z₁ + z₂))) = c ⊗ₜ[k] FreeBimod.mk (z₁ + z₂)
            rw [h, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add w₁ w₂ h₁ h₂ =>
          change invF (toF (w₁ + w₂)) = w₁ + w₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      right_inv := fun ⟨y⟩ => by
        apply congrArg FreeBimod.mk
        induction y using TensorProduct.inductionOn with
        | tmul u v =>
          induction u using TensorProduct.inductionOn with
          | tmul c₁ a =>
            induction v using TensorProduct.inductionOn with
            | tmul c₂ b =>
              change toF ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)) = (c₁ ⊗ₜ[k] a) ⊗ₜ[K] (c₂ ⊗ₜ[k] b)
              rw [htoF_tmul]
              have h1 : (c₁ * c₂) ⊗ₜ[k] a = c₂ • (c₁ ⊗ₜ[k] a) := by
                change (c₁ * c₂) ⊗ₜ[k] a = (c₂ * c₁) ⊗ₜ[k] a; rw [mul_comm]
              have h2 : c₂ ⊗ₜ[k] b = c₂ • ((1 : K) ⊗ₜ[k] b) := by
                change c₂ ⊗ₜ[k] b = (c₂ * 1) ⊗ₜ[k] b; rw [mul_one]
              rw [h1, h2, TensorProduct.smul_tmul]
            | add v₁ v₂ h₁ h₂ =>
              change toF (invF ((c₁ ⊗ₜ[k] a) ⊗ₜ[K] (v₁ + v₂))) = (c₁ ⊗ₜ[k] a) ⊗ₜ[K] (v₁ + v₂)
              rw [TensorProduct.tmul_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | add u₁ u₂ h₁ h₂ =>
            change toF (invF ((u₁ + u₂) ⊗ₜ[K] v)) = (u₁ + u₂) ⊗ₜ[K] v
            rw [TensorProduct.add_tmul, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add y₁ y₂ h₁ h₂ =>
          change toF (invF (y₁ + y₂)) = y₁ + y₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_add' := fun x₁ x₂ => congrArg FreeBimod.mk (map_add toF x₁.val x₂.val)
      map_smul_left' := fun u ⟨w⟩ => by
        apply congrArg FreeBimod.mk
        induction u using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ z =>
            obtain ⟨z'⟩ := z
            induction z' using TensorProduct.inductionOn with
            | tmul a b =>
              rw [smul_left_tmul]
              change toF ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk ((r₁ * a) ⊗ₜ[k] b)) =
                (TensorProduct.map (LinearMap.mulLeft K (c₁ ⊗ₜ[k] r₁)) LinearMap.id)
                  (toF (c₂ ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)))
              rw [htoF_tmul, htoF_tmul]
              change ((c₁ * c₂) ⊗ₜ[k] (r₁ * a)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) =
                ((c₁ ⊗ₜ[k] r₁) * (c₂ ⊗ₜ[k] a)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b)
              rw [Algebra.TensorProduct.tmul_mul_tmul]
            | add z₁ z₂ h₁ h₂ =>
              have h : c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂) =
                  c₂ ⊗ₜ[k] FreeBimod.mk z₁ + c₂ ⊗ₜ[k] FreeBimod.mk z₂ :=
                TensorProduct.tmul_add c₂ (FreeBimod.mk z₁) (FreeBimod.mk z₂)
              change toF (leftActionHom (c₁ ⊗ₜ[k] r₁) (c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂))) =
                (TensorProduct.map (LinearMap.mulLeft K (c₁ ⊗ₜ[k] r₁)) LinearMap.id)
                  (toF (c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂)))
              rw [h, map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | add w₁ w₂ h₁ h₂ =>
            change toF (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂)) =
              (TensorProduct.map (LinearMap.mulLeft K (c₁ ⊗ₜ[k] r₁)) LinearMap.id) (toF (w₁ + w₂))
            rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (leftActionHom (u₁ + u₂) w) =
            (TensorProduct.map (LinearMap.mulLeft K (u₁ + u₂)) LinearMap.id) (toF w)
          rw [map_add, LinearMap.add_apply, map_add]
          have hml : TensorProduct.map (LinearMap.mulLeft K (u₁ + u₂)) (LinearMap.id : (K ⊗[k] Γ) →ₗ[K] (K ⊗[k] Γ)) =
              TensorProduct.map (LinearMap.mulLeft K u₁) LinearMap.id +
              TensorProduct.map (LinearMap.mulLeft K u₂) LinearMap.id :=
            TensorProduct.ext' fun (x y : K ⊗[k] Γ) => by simp [add_mul, TensorProduct.add_tmul]
          rw [hml, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun u ⟨w⟩ => by
        induction u using MulOpposite.rec' with | h u' =>
        apply congrArg FreeBimod.mk
        induction u' using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ z =>
            obtain ⟨z'⟩ := z
            induction z' using TensorProduct.inductionOn with
            | tmul a b =>
              rw [smul_right_tmul]
              change toF ((c₁ * c₂) ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] (b * r₁))) =
                (TensorProduct.map LinearMap.id (LinearMap.mulRight K (c₁ ⊗ₜ[k] r₁)))
                  (toF (c₂ ⊗ₜ[k] FreeBimod.mk (a ⊗ₜ[k] b)))
              rw [htoF_tmul, htoF_tmul]
              change ((c₁ * c₂) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (b * r₁)) =
                (c₂ ⊗ₜ[k] a) ⊗ₜ[K] (((1 : K) ⊗ₜ[k] b) * (c₁ ⊗ₜ[k] r₁))
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              have h1 : (c₁ * c₂) ⊗ₜ[k] a = c₁ • (c₂ ⊗ₜ[k] a) := rfl
              have h2 : c₁ ⊗ₜ[k] (b * r₁) = c₁ • ((1 : K) ⊗ₜ[k] (b * r₁)) := by
                change c₁ ⊗ₜ[k] (b * r₁) = (c₁ * 1) ⊗ₜ[k] (b * r₁); rw [mul_one]
              rw [h1, h2, TensorProduct.smul_tmul]
            | add z₁ z₂ h₁ h₂ =>
              have h : c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂) =
                  c₂ ⊗ₜ[k] FreeBimod.mk z₁ + c₂ ⊗ₜ[k] FreeBimod.mk z₂ :=
                TensorProduct.tmul_add c₂ (FreeBimod.mk z₁) (FreeBimod.mk z₂)
              change toF (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂))) =
                (TensorProduct.map LinearMap.id (LinearMap.mulRight K (c₁ ⊗ₜ[k] r₁))) (toF (c₂ ⊗ₜ[k] FreeBimod.mk (z₁ + z₂)))
              rw [h, map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | add w₁ w₂ h₁ h₂ =>
            change toF (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂)) =
              (TensorProduct.map LinearMap.id (LinearMap.mulRight K (c₁ ⊗ₜ[k] r₁))) (toF (w₁ + w₂))
            rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (rightActionHom (MulOpposite.op (u₁ + u₂)) w) =
            (TensorProduct.map LinearMap.id (LinearMap.mulRight K (u₁ + u₂))) (toF w)
          rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add]
          have hmr : TensorProduct.map (LinearMap.id : (K ⊗[k] Γ) →ₗ[K] (K ⊗[k] Γ)) (LinearMap.mulRight K (u₁ + u₂)) =
              TensorProduct.map LinearMap.id (LinearMap.mulRight K u₁) +
              TensorProduct.map LinearMap.id (LinearMap.mulRight K u₂) :=
            TensorProduct.ext' fun (x y : K ⊗[k] Γ) => by simp [mul_add, TensorProduct.tmul_add]
          rw [hmr, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂ }

/-- Base change preserves `IsStablyIso`. -/
theorem isStablyIso_mapHom {Γ B₁ B₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    {f : BimodHom Γ B₁ B₂} (hf : IsStablyIso k Γ f) :
    IsStablyIso K (K ⊗[k] Γ) (mapHom (k := k) (K := K) f) := by
  obtain ⟨g, ⟨d₁, a₁, b₁, h₁⟩, ⟨d₂, a₂, b₂, h₂⟩⟩ := hf
  have hpi : ∀ (d : ℕ), BimodEquiv (K ⊗[k] Γ)
      (BimodBaseChange k K (Fin d → FreeBimod k Γ)) (Fin d → FreeBimod K (K ⊗[k] Γ)) := fun d =>
    let eF := freeEquiv (k := k) (K := K) Γ
    letI : Module k (FreeBimod K (K ⊗[k] Γ)) := Module.compHom _ (algebraMap k K)
    let toF : (K ⊗[k] (Fin d → FreeBimod k Γ)) →ₗ[k] (Fin d → FreeBimod K (K ⊗[k] Γ)) :=
      TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun v i => eF.toFun (BimodBaseChange.mk (c ⊗ₜ[k] v i))
              map_add' := fun v₁ v₂ => by
                funext i
                have : BimodBaseChange.mk (c ⊗ₜ[k] (v₁ i + v₂ i)) =
                    BimodBaseChange.mk (c ⊗ₜ[k] v₁ i) + BimodBaseChange.mk (c ⊗ₜ[k] v₂ i) :=
                  ext (TensorProduct.tmul_add c (v₁ i) (v₂ i))
                exact (congrArg eF.toFun this).trans (eF.map_add' _ _)
              map_smul' := fun s v => by
                funext i
                have h1 : BimodBaseChange.mk (c ⊗ₜ[k] (s • v i)) =
                    (algebraMap k K s ⊗ₜ[k] (1 : Γ)) • BimodBaseChange.mk (c ⊗ₜ[k] v i) := by
                  apply ext
                  change c ⊗ₜ[k] (s • v i) = (algebraMap k K s * c) ⊗ₜ[k] ((1 : Γ) • v i)
                  rw [one_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul' (R' := k), Algebra.smul_def]
                change eF.toFun (BimodBaseChange.mk (c ⊗ₜ[k] (s • v i))) = _
                rw [h1, eF.map_smul_left']
                change FreeBimod.mk ((algebraMap k K s ⊗ₜ[k] (1 : Γ)) • _) =
                  FreeBimod.mk (algebraMap k K s • _)
                congr 1
                exact algebraMap_smul (K ⊗[k] Γ) (algebraMap k K s) _ }
          map_add' := fun c₁ c₂ => LinearMap.ext fun v => by
            funext i
            have : BimodBaseChange.mk ((c₁ + c₂) ⊗ₜ[k] v i) =
                BimodBaseChange.mk (c₁ ⊗ₜ[k] v i) + BimodBaseChange.mk (c₂ ⊗ₜ[k] v i) :=
              ext (TensorProduct.add_tmul c₁ c₂ (v i))
            exact (congrArg eF.toFun this).trans (eF.map_add' _ _)
          map_smul' := fun s c => LinearMap.ext fun v => by
            funext i
            have h1 : BimodBaseChange.mk ((s • c) ⊗ₜ[k] v i) =
                (algebraMap k K s ⊗ₜ[k] (1 : Γ)) • BimodBaseChange.mk (c ⊗ₜ[k] v i) := by
              apply ext
              change (s • c) ⊗ₜ[k] v i = (algebraMap k K s * c) ⊗ₜ[k] ((1 : Γ) • v i)
              rw [one_smul, Algebra.smul_def]
            change eF.toFun (BimodBaseChange.mk ((s • c) ⊗ₜ[k] v i)) = _
            rw [h1, eF.map_smul_left']
            change FreeBimod.mk ((algebraMap k K s ⊗ₜ[k] (1 : Γ)) • _) =
              FreeBimod.mk (algebraMap k K s • _)
            congr 1
            exact (algebraMap_smul (K ⊗[k] Γ) (algebraMap k K s) _) }
    { toFun := fun x => toF x.val
      invFun := fun y => ⟨∑ i : Fin d, TensorProduct.map LinearMap.id
        (LinearMap.single k (fun _ : Fin d => FreeBimod k Γ) i) (eF.invFun (y i)).val⟩
      left_inv := fun ⟨w⟩ => by
        apply ext
        induction w using TensorProduct.inductionOn with
        | tmul c v =>
          change ∑ i : Fin d, TensorProduct.map LinearMap.id
            (LinearMap.single k (fun _ : Fin d => FreeBimod k Γ) i)
            (eF.invFun (eF.toFun (BimodBaseChange.mk (c ⊗ₜ[k] v i)))).val = c ⊗ₜ[k] v
          have hli : ∀ x, eF.invFun (eF.toFun x) = x := eF.left_inv
          simp_rw [hli]
          change ∑ i : Fin d, c ⊗ₜ[k] (Pi.single i (v i) : Fin d → FreeBimod k Γ) = c ⊗ₜ[k] v
          rw [← TensorProduct.tmul_sum]; congr 1; funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · exact Pi.single_eq_same (M := fun _ : Fin d => FreeBimod k Γ) j (v j)
          · intro i _ hij; exact Pi.single_eq_of_ne (M := fun _ : Fin d => FreeBimod k Γ) (Ne.symm hij) (v i)
          · intro hj; exact absurd (Finset.mem_univ j) hj
        | add w₁ w₂ h₁ h₂ =>
          have hadd_inv : ∀ y₁ y₂, (eF.invFun (y₁ + y₂)).val = (eF.invFun y₁).val + (eF.invFun y₂).val := by
            intro y₁ y₂
            have hsum : eF.toFun (eF.invFun y₁ + eF.invFun y₂) = y₁ + y₂ :=
              (eF.map_add' (eF.invFun y₁) (eF.invFun y₂)).trans (by rw [eF.right_inv, eF.right_inv])
            have := congrArg (fun z => (eF.invFun z).val) hsum
            rw [eF.left_inv] at this
            exact this.symm
          change ∑ i : Fin d, TensorProduct.map LinearMap.id
            (LinearMap.single k (fun _ : Fin d => FreeBimod k Γ) i)
            (eF.invFun (toF (w₁ + w₂) i)).val = w₁ + w₂
          simp_rw [map_add, Pi.add_apply, hadd_inv, map_add, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) h₁ h₂
      right_inv := fun y => by
        funext j
        simp only [map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · have hstep : ∀ w : K ⊗[k] FreeBimod k Γ,
              toF (TensorProduct.map LinearMap.id (LinearMap.single k (fun _ : Fin d => FreeBimod k Γ) j) w) j =
              eF.toFun ⟨w⟩ := fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c z =>
              change eF.toFun (BimodBaseChange.mk (c ⊗ₜ[k] (Pi.single j z : Fin d → FreeBimod k Γ) j)) = _
              rw [Pi.single_eq_same]
            | add w₁ w₂ h₁ h₂ =>
              simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢
              rw [h₁, h₂]; exact (eF.map_add' ⟨w₁⟩ ⟨w₂⟩).symm
          rw [hstep, eF.right_inv]
        · intro i _ hij
          have h0 : ∀ w : K ⊗[k] FreeBimod k Γ,
              toF (TensorProduct.map LinearMap.id (LinearMap.single k (fun _ : Fin d => FreeBimod k Γ) i) w) j = 0 := fun w => by
            induction w using TensorProduct.inductionOn with
            | tmul c z =>
              change eF.toFun (BimodBaseChange.mk (c ⊗ₜ[k] (Pi.single i z : Fin d → FreeBimod k Γ) j)) = 0
              rw [Pi.single_eq_of_ne hij.symm, TensorProduct.tmul_zero]
              have hz : eF.toFun 0 = 0 := by
                have := eF.map_add' 0 0; rw [add_zero] at this
                exact add_left_cancel (this.symm.trans (add_zero _).symm)
              exact hz
            | add w₁ w₂ h₁ h₂ =>
              simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero]
          exact h0 _
        · intro h; exact absurd (Finset.mem_univ j) h
      map_add' := fun x₁ x₂ => map_add toF x₁.val x₂.val
      map_smul_left' := fun u ⟨w⟩ => by
        funext i
        induction u using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ v =>
            change eF.toFun (BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] (r₁ • v i))) =
              (c₁ ⊗ₜ[k] r₁) • eF.toFun (BimodBaseChange.mk (c₂ ⊗ₜ[k] v i))
            exact eF.map_smul_left' (c₁ ⊗ₜ[k] r₁) (BimodBaseChange.mk (c₂ ⊗ₜ[k] v i))
          | add w₁ w₂ h₁ h₂ =>
            change toF (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂)) i =
              (c₁ ⊗ₜ[k] r₁) • toF (w₁ + w₂) i
            rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (leftActionHom (u₁ + u₂) w) i = (u₁ + u₂) • toF w i
          rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, add_smul]
          exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun u ⟨w⟩ => by
        obtain ⟨u'⟩ := u
        funext i
        induction u' using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ v =>
            change eF.toFun (BimodBaseChange.mk ((c₁ * c₂) ⊗ₜ[k] (MulOpposite.op r₁ • v i))) =
              MulOpposite.op (c₁ ⊗ₜ[k] r₁) • eF.toFun (BimodBaseChange.mk (c₂ ⊗ₜ[k] v i))
            exact eF.map_smul_right' (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (BimodBaseChange.mk (c₂ ⊗ₜ[k] v i))
          | add w₁ w₂ h₁ h₂ =>
            change toF (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂)) i =
              MulOpposite.op (c₁ ⊗ₜ[k] r₁) • toF (w₁ + w₂) i
            rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (rightActionHom (MulOpposite.op (u₁ + u₂)) w) i =
            MulOpposite.op (u₁ + u₂) • toF w i
          rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add, Pi.add_apply, add_smul]
          exact congrArg₂ (· + ·) h₁ h₂ }
  let mkToHom : ∀ {d : ℕ} (e : BimodEquiv (K ⊗[k] Γ)
        (BimodBaseChange k K (Fin d → FreeBimod k Γ)) (Fin d → FreeBimod K (K ⊗[k] Γ))),
      BimodHom (K ⊗[k] Γ) (BimodBaseChange k K (Fin d → FreeBimod k Γ)) (Fin d → FreeBimod K (K ⊗[k] Γ)) :=
    fun e =>
      { toFun := e.toFun, map_add' := e.map_add',
        map_smul_left' := e.map_smul_left', map_smul_right' := e.map_smul_right' }
  let mkInvHom : ∀ {d : ℕ} (e : BimodEquiv (K ⊗[k] Γ)
        (BimodBaseChange k K (Fin d → FreeBimod k Γ)) (Fin d → FreeBimod K (K ⊗[k] Γ))),
      BimodHom (K ⊗[k] Γ) (Fin d → FreeBimod K (K ⊗[k] Γ)) (BimodBaseChange k K (Fin d → FreeBimod k Γ)) :=
    fun e =>
      { toFun := e.invFun
        map_add' := fun x y => by
          have h := congrArg e.invFun ((e.map_add' (e.invFun x) (e.invFun y)).trans (by rw [e.right_inv, e.right_inv]))
          rw [e.left_inv] at h; exact h.symm
        map_smul_left' := fun r x => by
          have h := congrArg e.invFun ((e.map_smul_left' r (e.invFun x)).trans (by rw [e.right_inv]))
          rw [e.left_inv] at h; exact h.symm
        map_smul_right' := fun r x => by
          have h := congrArg e.invFun ((e.map_smul_right' r (e.invFun x)).trans (by rw [e.right_inv]))
          rw [e.left_inv] at h; exact h.symm }
  refine ⟨mapHom (k := k) (K := K) g, ?_, ?_⟩
  · let e1 := hpi d₁
    let a1K : BimodHom (K ⊗[k] Γ) (BimodBaseChange k K B₁) (Fin d₁ → FreeBimod K (K ⊗[k] Γ)) :=
      BimodHom.comp (mkToHom e1) (mapHom (k := k) (K := K) a₁)
    let b1K : BimodHom (K ⊗[k] Γ) (Fin d₁ → FreeBimod K (K ⊗[k] Γ)) (BimodBaseChange k K B₁) :=
      BimodHom.comp (mapHom (k := k) (K := K) b₁) (mkInvHom e1)
    refine ⟨d₁, a1K, b1K, fun ⟨w⟩ => ?_⟩
    apply ext
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
      have hx := h₁ x
      change c ⊗ₜ[k] g.toFun (f.toFun x) - c ⊗ₜ[k] x =
        ((mapHom (k := k) (K := K) b₁).toFun (e1.invFun (e1.toFun ((mapHom (k := k) (K := K) a₁).toFun ⟨c ⊗ₜ[k] x⟩)))).val
      rw [e1.left_inv, ← TensorProduct.tmul_sub]
      exact congrArg (c ⊗ₜ[k] ·) hx
    | add w₁ w₂ h₁' h₂' =>
      change ((mapHom (k := k) (K := K) g).toFun ((mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk w₁ + BimodBaseChange.mk w₂))).val -
          (w₁ + w₂) = (b1K.toFun (a1K.toFun (BimodBaseChange.mk w₁ + BimodBaseChange.mk w₂))).val
      rw [(mapHom (k := k) (K := K) f).map_add', (mapHom (k := k) (K := K) g).map_add',
        a1K.map_add', b1K.map_add']
      have haddL : ((mapHom (k := k) (K := K) g).toFun ((mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk w₁)) +
          (mapHom (k := k) (K := K) g).toFun ((mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk w₂))).val -
          (w₁ + w₂) =
          (((mapHom (k := k) (K := K) g).toFun ((mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk w₁))).val - w₁) +
          (((mapHom (k := k) (K := K) g).toFun ((mapHom (k := k) (K := K) f).toFun (BimodBaseChange.mk w₂))).val - w₂) := by
        change (_ + _) - (w₁ + w₂) = _; abel
      rw [haddL]; exact congrArg₂ (· + ·) h₁' h₂'
  · let e2 := hpi d₂
    let a2K : BimodHom (K ⊗[k] Γ) (BimodBaseChange k K B₂) (Fin d₂ → FreeBimod K (K ⊗[k] Γ)) :=
      BimodHom.comp (mkToHom e2) (mapHom (k := k) (K := K) a₂)
    let b2K : BimodHom (K ⊗[k] Γ) (Fin d₂ → FreeBimod K (K ⊗[k] Γ)) (BimodBaseChange k K B₂) :=
      BimodHom.comp (mapHom (k := k) (K := K) b₂) (mkInvHom e2)
    refine ⟨d₂, a2K, b2K, fun ⟨w⟩ => ?_⟩
    apply ext
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
      have hx := h₂ x
      change c ⊗ₜ[k] f.toFun (g.toFun x) - c ⊗ₜ[k] x =
        ((mapHom (k := k) (K := K) b₂).toFun (e2.invFun (e2.toFun ((mapHom (k := k) (K := K) a₂).toFun ⟨c ⊗ₜ[k] x⟩)))).val
      rw [e2.left_inv, ← TensorProduct.tmul_sub]
      exact congrArg (c ⊗ₜ[k] ·) hx
    | add w₁ w₂ h₁' h₂' =>
      change ((mapHom (k := k) (K := K) f).toFun ((mapHom (k := k) (K := K) g).toFun (BimodBaseChange.mk w₁ + BimodBaseChange.mk w₂))).val -
          (w₁ + w₂) = (b2K.toFun (a2K.toFun (BimodBaseChange.mk w₁ + BimodBaseChange.mk w₂))).val
      rw [(mapHom (k := k) (K := K) g).map_add', (mapHom (k := k) (K := K) f).map_add',
        a2K.map_add', b2K.map_add']
      have haddL : ((mapHom (k := k) (K := K) f).toFun ((mapHom (k := k) (K := K) g).toFun (BimodBaseChange.mk w₁)) +
          (mapHom (k := k) (K := K) f).toFun ((mapHom (k := k) (K := K) g).toFun (BimodBaseChange.mk w₂))).val -
          (w₁ + w₂) =
          (((mapHom (k := k) (K := K) f).toFun ((mapHom (k := k) (K := K) g).toFun (BimodBaseChange.mk w₁))).val - w₁) +
          (((mapHom (k := k) (K := K) f).toFun ((mapHom (k := k) (K := K) g).toFun (BimodBaseChange.mk w₂))).val - w₂) := by
        change (_ + _) - (w₁ + w₂) = _; abel
      rw [haddL]; exact congrArg₂ (· + ·) h₁' h₂'

/-- Helper bilinear map `(K ⊗[k] M₁) →ₗ[K] (K ⊗[k] M₂) →ₗ[K] (K ⊗[k] (M₁ ⊗_Γ M₂))`. -/
noncomputable def balancedTensorInvBil {Γ M₁ M₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup M₁] [Module k M₁] [Module Γᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Γ M₂] :
    (K ⊗[k] M₁) →ₗ[K] (K ⊗[k] M₂) →ₗ[K] (K ⊗[k] BalancedTensor k Γ M₁ M₂) :=
  let inner (c₁ : K) (m₁ : M₁) : (K ⊗[k] M₂) →ₗ[k] (K ⊗[k] BalancedTensor k Γ M₁ M₂) :=
    TensorProduct.lift
      { toFun := fun c₂ =>
          { toFun := fun m₂ => (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂
            map_add' := fun x y => by rw [tmul_add_right, TensorProduct.tmul_add]
            map_smul' := fun a x => by rw [tmul_smul_right, TensorProduct.tmul_smul]; rfl }
        map_add' := fun c₂ c₂' => LinearMap.ext fun m₂ => by
          change (c₁ * (c₂ + c₂')) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
            (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ + (c₁ * c₂') ⊗ₜ[k] BalancedTensor.tmul m₁ m₂
          rw [mul_add, TensorProduct.add_tmul]
        map_smul' := fun a c₂ => LinearMap.ext fun m₂ => by
          change (c₁ * (a • c₂)) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
            a • ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂)
          rw [mul_smul_comm, TensorProduct.smul_tmul'] }
  let outer (w₂ : K ⊗[k] M₂) : (K ⊗[k] M₁) →ₗ[k] (K ⊗[k] BalancedTensor k Γ M₁ M₂) :=
    TensorProduct.lift
      { toFun := fun c₁ =>
          { toFun := fun m₁ => inner c₁ m₁ w₂
            map_add' := fun x y => by
              induction w₂ using TensorProduct.inductionOn with
              | tmul c₂ m₂ =>
                change (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul (x + y) m₂ =
                  (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul x m₂ + (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul y m₂
                rw [tmul_add_left, TensorProduct.tmul_add]
              | add u₁ u₂ h₁ h₂ =>
                rw [map_add, map_add, map_add, h₁, h₂]; abel
            map_smul' := fun a x => by
              induction w₂ using TensorProduct.inductionOn with
              | tmul c₂ m₂ =>
                change (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul (a • x) m₂ =
                  a • ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul x m₂)
                rw [tmul_smul_left, TensorProduct.tmul_smul]
              | add u₁ u₂ h₁ h₂ =>
                rw [map_add, map_add, smul_add, h₁, h₂] }
        map_add' := fun c₁ c₁' => LinearMap.ext fun m₁ => by
          change inner (c₁ + c₁') m₁ w₂ = inner c₁ m₁ w₂ + inner c₁' m₁ w₂
          induction w₂ using TensorProduct.inductionOn with
          | tmul c₂ m₂ =>
            change ((c₁ + c₁') * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
              (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ + (c₁' * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂
            rw [add_mul, TensorProduct.add_tmul]
          | add u₁ u₂ h₁ h₂ =>
            rw [map_add, map_add, map_add, h₁, h₂]; abel
        map_smul' := fun a c₁ => LinearMap.ext fun m₁ => by
          change inner (a • c₁) m₁ w₂ = a • inner c₁ m₁ w₂
          induction w₂ using TensorProduct.inductionOn with
          | tmul c₂ m₂ =>
            change ((a • c₁) * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
              a • ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂)
            rw [smul_mul_assoc, TensorProduct.smul_tmul']
          | add u₁ u₂ h₁ h₂ =>
            rw [map_add, map_add, smul_add, h₁, h₂] }
  { toFun := fun w₁ =>
      { toFun := fun w₂ => outer w₂ w₁
        map_add' := fun u₁ u₂ => by
          induction w₁ using TensorProduct.inductionOn with
          | tmul c₁ m₁ => exact map_add (inner c₁ m₁) u₁ u₂
          | add v₁ v₂ h₁ h₂ =>
            rw [map_add, map_add, map_add, h₁, h₂]; abel
        map_smul' := fun d u => by
          induction w₁ using TensorProduct.inductionOn with
          | tmul c₁ m₁ =>
            induction u using TensorProduct.inductionOn with
            | tmul c₂ m₂ =>
              change (c₁ * (d * c₂)) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
                (d * (c₁ * c₂)) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂
              rw [mul_left_comm]
            | add u₁ u₂ h₁ h₂ =>
              change inner c₁ m₁ (d • (u₁ + u₂)) = d • inner c₁ m₁ (u₁ + u₂)
              rw [smul_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add v₁ v₂ h₁ h₂ =>
            rw [map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂ }
    map_add' := fun v₁ v₂ => LinearMap.ext fun w₂ => map_add (outer w₂) v₁ v₂
    map_smul' := fun d v => LinearMap.ext fun w₂ => by
      change outer w₂ (d • v) = d • outer w₂ v
      induction v using TensorProduct.inductionOn with
      | tmul c₁ m₁ =>
        induction w₂ using TensorProduct.inductionOn with
        | tmul c₂ m₂ =>
          change ((d * c₁) * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ =
            (d * (c₁ * c₂)) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂
          rw [mul_assoc]
        | add u₁ u₂ h₁ h₂ =>
          change inner (d * c₁) m₁ (u₁ + u₂) = d • inner c₁ m₁ (u₁ + u₂)
          rw [map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂
      | add v₁ v₂ h₁ h₂ =>
        rw [smul_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂ }

theorem balancedTensorInvBil_tmul {Γ M₁ M₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup M₁] [Module k M₁] [Module Γᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Γ M₂]
    (c₁ : K) (m₁ : M₁) (c₂ : K) (m₂ : M₂) :
    balancedTensorInvBil (k := k) (K := K) (Γ := Γ) (c₁ ⊗ₜ[k] m₁) (c₂ ⊗ₜ[k] m₂) =
      (c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul m₁ m₂ := rfl

/-- Base change commutes with `BalancedTensor`:
`BimodBaseChange k K (B₁ ⊗_Γ B₂) ≃ (BimodBaseChange k K B₁) ⊗_{K ⊗_k Γ} (BimodBaseChange k K B₂)`. -/
noncomputable def balancedTensorEquiv {Γ B₁ B₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂] :
    BimodEquiv (K ⊗[k] Γ)
      (BimodBaseChange k K (BalancedTensor k Γ B₁ B₂))
      (BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂)) := by
  letI : Module k (BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂)) :=
    Module.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K
      (BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂)) :=
    ⟨fun a c z => by
      change (a • c) • z = algebraMap k K a • (c • z)
      rw [Algebra.smul_def, mul_smul]⟩
  let bil : B₁ →ₗ[k] B₂ →ₗ[k]
      BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂) :=
    { toFun := fun b₁ =>
        { toFun := fun b₂ =>
            BalancedTensor.tmul (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
              (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))
          map_add' := fun x y => by
            have : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (x + y)) =
                BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x) + BimodBaseChange.mk ((1 : K) ⊗ₜ[k] y) :=
              ext (TensorProduct.tmul_add 1 x y)
            rw [this, tmul_add_right]
          map_smul' := fun a x => by
            have h1 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • x)) =
                algebraMap k K a • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x) := by
              apply ext; change (1 : K) ⊗ₜ[k] (a • x) = (algebraMap k K a * 1) ⊗ₜ[k] x
              rw [mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
            change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • x))) =
              algebraMap k K a • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x))
            exact (congrArg (BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))) h1).trans
              (tmul_smul_right (k := K) (Γ := K ⊗[k] Γ) (algebraMap k K a)
                (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x))) }
      map_add' := fun x y => LinearMap.ext fun b₂ => by
        have : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (x + y)) =
            BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x) + BimodBaseChange.mk ((1 : K) ⊗ₜ[k] y) :=
          ext (TensorProduct.tmul_add 1 x y)
        change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (x + y))) _ = _
        rw [this, tmul_add_left]; rfl
      map_smul' := fun a x => LinearMap.ext fun b₂ => by
        have h1 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • x)) =
            algebraMap k K a • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x) := by
          apply ext; change (1 : K) ⊗ₜ[k] (a • x) = (algebraMap k K a * 1) ⊗ₜ[k] x
          rw [mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • x))) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
          algebraMap k K a • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))
        exact (congrArg (BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) · (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))) h1).trans
          (tmul_smul_left (k := K) (Γ := K ⊗[k] Γ) (algebraMap k K a)
            (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] x)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))) }
  let toF0 : BalancedTensor k Γ B₁ B₂ →ₗ[k]
      BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂) :=
    balancedLift bil fun b₁ r b₂ => by
      change BalancedTensor.tmul (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op r • b₁)))
          (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
        BalancedTensor.tmul (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
          (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (r • b₂)))
      have h1 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op r • b₁)) =
          MulOpposite.op ((1 : K) ⊗ₜ[k] r) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁) := by
        apply ext; change (1 : K) ⊗ₜ[k] (MulOpposite.op r • b₁) = (1 * 1 : K) ⊗ₜ[k] (MulOpposite.op r • b₁)
        rw [one_mul]
      have h2 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (r • b₂)) =
          ((1 : K) ⊗ₜ[k] r) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂) := by
        apply ext; change (1 : K) ⊗ₜ[k] (r • b₂) = (1 * 1 : K) ⊗ₜ[k] (r • b₂)
        rw [one_mul]
      rw [h1, h2, tmul_balanced]
  let toF : (K ⊗[k] BalancedTensor k Γ B₁ B₂) →ₗ[k]
      BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun z => c • toF0 z
            map_add' := fun z₁ z₂ => by rw [map_add, smul_add]
            map_smul' := fun a z => by
              change c • toF0 (a • z) = a • (c • toF0 z)
              rw [map_smul, smul_comm] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun z => add_smul c₁ c₂ (toF0 z)
        map_smul' := fun a c => LinearMap.ext fun z => by
          change (a • c) • toF0 z = a • (c • toF0 z)
          rw [smul_assoc] }
  let rawBil := balancedTensorInvBil (k := k) (K := K) (Γ := Γ) (M₁ := B₁) (M₂ := B₂)
  let bilInv : BimodBaseChange k K B₁ →ₗ[K] BimodBaseChange k K B₂ →ₗ[K]
      BimodBaseChange k K (BalancedTensor k Γ B₁ B₂) :=
    { toFun := fun x =>
        { toFun := fun y => ⟨rawBil x.val y.val⟩
          map_add' := fun y₁ y₂ => ext (map_add (rawBil x.val) y₁.val y₂.val)
          map_smul' := fun d y => ext (map_smul (rawBil x.val) d y.val) }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => ext (by
        change rawBil (x₁.val + x₂.val) y.val = rawBil x₁.val y.val + rawBil x₂.val y.val
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun d x => LinearMap.ext fun y => ext (by
        change rawBil (d • x.val) y.val = d • rawBil x.val y.val
        rw [map_smul, LinearMap.smul_apply]) }
  let invF : BalancedTensor K (K ⊗[k] Γ) (BimodBaseChange k K B₁) (BimodBaseChange k K B₂) →ₗ[K]
      BimodBaseChange k K (BalancedTensor k Γ B₁ B₂) :=
    balancedLift bilInv fun ⟨w₁⟩ u ⟨w₂⟩ => by
      apply ext
      induction u using TensorProduct.inductionOn with
      | tmul c₀ r₀ =>
        induction w₁ using TensorProduct.inductionOn with
        | tmul c₁ b₁ =>
          induction w₂ using TensorProduct.inductionOn with
          | tmul c₂ b₂ =>
            change rawBil ((c₀ * c₁) ⊗ₜ[k] (MulOpposite.op r₀ • b₁)) (c₂ ⊗ₜ[k] b₂) =
              rawBil (c₁ ⊗ₜ[k] b₁) ((c₀ * c₂) ⊗ₜ[k] (r₀ • b₂))
            rw [balancedTensorInvBil_tmul, balancedTensorInvBil_tmul, tmul_balanced,
              mul_left_comm c₁ c₀ c₂, mul_assoc]
          | add u₁ u₂ h₁ h₂ =>
            change (bilInv _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)).val =
              (bilInv _ ((c₀ ⊗ₜ[k] r₀) • (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂))).val
            rw [smul_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add v₁ v₂ h₁ h₂ =>
          change (bilInv (MulOpposite.op (c₀ ⊗ₜ[k] r₀) • (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂)) _).val =
            (bilInv (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) _).val
          rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂
      | add u₁ u₂ h₁ h₂ =>
        change (bilInv ((MulOpposite.op u₁ + MulOpposite.op u₂) • BimodBaseChange.mk w₁) _).val =
          (bilInv _ ((u₁ + u₂) • BimodBaseChange.mk w₂)).val
        rw [add_smul, add_smul, map_add, map_add, LinearMap.add_apply]
        exact congrArg₂ (· + ·) h₁ h₂
  exact
    { toFun := fun x => toF x.val
      invFun := invF
      left_inv := fun ⟨w⟩ => by
        apply ext
        induction w using TensorProduct.inductionOn with
        | tmul c z =>
          induction z using balancedTensor_inductionOn with
          | tmul b₁ b₂ =>
            change (invF (c • BalancedTensor.tmul (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
                (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)))).val = c ⊗ₜ[k] BalancedTensor.tmul b₁ b₂
            rw [map_smul]
            change c • rawBil ((1 : K) ⊗ₜ[k] b₁) ((1 : K) ⊗ₜ[k] b₂) = c ⊗ₜ[k] BalancedTensor.tmul b₁ b₂
            rw [balancedTensorInvBil_tmul]
            change (c * (1 * 1)) ⊗ₜ[k] BalancedTensor.tmul b₁ b₂ = c ⊗ₜ[k] BalancedTensor.tmul b₁ b₂
            rw [mul_one, mul_one]
          | add z₁ z₂ h₁ h₂ =>
            change (invF (toF (c ⊗ₜ[k] (z₁ + z₂)))).val = c ⊗ₜ[k] (z₁ + z₂)
            rw [TensorProduct.tmul_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add w₁ w₂ h₁ h₂ =>
          change (invF (toF (w₁ + w₂))).val = w₁ + w₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      right_inv := fun z => by
        induction z using balancedTensor_inductionOn with
        | tmul x y =>
          obtain ⟨w₁⟩ := x; obtain ⟨w₂⟩ := y
          induction w₁ using TensorProduct.inductionOn with
          | tmul c₁ b₁ =>
            induction w₂ using TensorProduct.inductionOn with
            | tmul c₂ b₂ =>
              change toF (rawBil (c₁ ⊗ₜ[k] b₁) (c₂ ⊗ₜ[k] b₂)) =
                BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁))
                  (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂))
              rw [balancedTensorInvBil_tmul]
              have htoF : toF ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul b₁ b₂) =
                  (c₁ * c₂) • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) :=
                TensorProduct.lift.tmul (c₁ * c₂) (BalancedTensor.tmul b₁ b₂)
              rw [htoF]
              have h1 : BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁) = c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁) := by
                apply ext; change c₁ ⊗ₜ[k] b₁ = (c₁ * 1) ⊗ₜ[k] b₁; rw [mul_one]
              have h2 : BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂) = c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂) := by
                apply ext; change c₂ ⊗ₜ[k] b₂ = (c₂ * 1) ⊗ₜ[k] b₂; rw [mul_one]
              have hsR : c₂ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
                  BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) :=
                (tmul_smul_right (k := K) (Γ := K ⊗[k] Γ) c₂
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))).symm
              have hsL : c₁ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
                  BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) :=
                (tmul_smul_left (k := K) (Γ := K ⊗[k] Γ) c₁
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))).symm
              calc (c₁ * c₂) • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                      (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))
                  = c₁ • (c₂ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                      (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))) :=
                    mul_smul c₁ c₂ _
                _ = c₁ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                      (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) :=
                    congrArg (c₁ • ·) hsR
                _ = BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                      (c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) := hsL
                _ = BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                      (BimodBaseChange.mk (c₁ ⊗ₜ[k] b₁)) (BimodBaseChange.mk (c₂ ⊗ₜ[k] b₂)) := by rw [← h1, ← h2]
            | add u₁ u₂ h₁ h₂ =>
              change toF (invF (BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂))).val =
                BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)
              rw [tmul_add_right, map_add]
              change toF ((invF _).val + (invF _).val) = _
              rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂
          | add v₁ v₂ h₁ h₂ =>
            change toF (invF (BalancedTensor.tmul (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) _)).val =
              BalancedTensor.tmul (BimodBaseChange.mk v₁ + BimodBaseChange.mk v₂) _
            rw [tmul_add_left, map_add]
            change toF ((invF _).val + (invF _).val) = _
            rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add z₁ z₂ h₁ h₂ =>
          change toF (invF (z₁ + z₂)).val = z₁ + z₂
          rw [map_add]
          change toF ((invF z₁).val + (invF z₂).val) = z₁ + z₂
          rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂
      map_add' := fun x₁ x₂ => map_add toF x₁.val x₂.val
      map_smul_left' := fun u ⟨w⟩ => by
        induction u using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ z =>
            induction z using balancedTensor_inductionOn with
            | tmul b₁ b₂ =>
              rw [smul_left_tmul]
              change toF ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul (r₁ • b₁) b₂) =
                (c₁ ⊗ₜ[k] r₁) • toF (c₂ ⊗ₜ[k] BalancedTensor.tmul b₁ b₂)
              simp only [toF, toF0, bil, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                balancedLift_tmul]
              rw [smul_comm]
              have hact : (c₁ ⊗ₜ[k] r₁) • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
                  c₁ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (r₁ • b₁))) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) := by
                change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                  ((c₁ ⊗ₜ[k] r₁) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) = _
                rw [smul_left_tmul, mul_one]
                have h1 : BimodBaseChange.mk (c₁ ⊗ₜ[k] (r₁ • b₁)) =
                    c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (r₁ • b₁)) := by
                  apply ext; change c₁ ⊗ₜ[k] (r₁ • b₁) = (c₁ * 1) ⊗ₜ[k] (r₁ • b₁); rw [mul_one]
                rw [h1]
                exact tmul_smul_left (k := K) (Γ := K ⊗[k] Γ) c₁
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (r₁ • b₁))) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂))
              rw [hact, smul_smul, mul_comm c₂ c₁]
            | add z₁ z₂ h₁ h₂ =>
              change toF (leftActionHom (c₁ ⊗ₜ[k] r₁) (c₂ ⊗ₜ[k] (z₁ + z₂))) =
                (c₁ ⊗ₜ[k] r₁) • toF (c₂ ⊗ₜ[k] (z₁ + z₂))
              rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add w₁ w₂ h₁ h₂ =>
            change toF (leftActionHom (c₁ ⊗ₜ[k] r₁) (w₁ + w₂)) = (c₁ ⊗ₜ[k] r₁) • toF (w₁ + w₂)
            rw [map_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (leftActionHom (u₁ + u₂) w) = (u₁ + u₂) • toF w
          rw [map_add, LinearMap.add_apply, map_add, add_smul]
          exact congrArg₂ (· + ·) h₁ h₂
      map_smul_right' := fun u ⟨w⟩ => by
        induction u using MulOpposite.rec' with | h u' =>
        induction u' using TensorProduct.inductionOn with
        | tmul c₁ r₁ =>
          induction w using TensorProduct.inductionOn with
          | tmul c₂ z =>
            induction z using balancedTensor_inductionOn with
            | tmul b₁ b₂ =>
              rw [smul_right_tmul]
              change toF ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul b₁ (MulOpposite.op r₁ • b₂)) =
                MulOpposite.op (c₁ ⊗ₜ[k] r₁) • toF (c₂ ⊗ₜ[k] BalancedTensor.tmul b₁ b₂)
              simp only [toF, toF0, bil, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                balancedLift_tmul]
              rw [smul_comm]
              have hact : MulOpposite.op (c₁ ⊗ₜ[k] r₁) • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) =
                  c₁ • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op r₁ • b₂))) := by
                change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ)
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
                  (MulOpposite.op (c₁ ⊗ₜ[k] r₁) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) = _
                rw [smul_right_tmul, mul_one]
                have h2 : BimodBaseChange.mk (c₁ ⊗ₜ[k] (MulOpposite.op r₁ • b₂)) =
                    c₁ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op r₁ • b₂)) := by
                  apply ext; change c₁ ⊗ₜ[k] (MulOpposite.op r₁ • b₂) = (c₁ * 1) ⊗ₜ[k] (MulOpposite.op r₁ • b₂); rw [mul_one]
                rw [h2]
                exact tmul_smul_right (k := K) (Γ := K ⊗[k] Γ) c₁
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op r₁ • b₂)))
              rw [hact, smul_smul, mul_comm c₂ c₁]
            | add z₁ z₂ h₁ h₂ =>
              change toF (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (c₂ ⊗ₜ[k] (z₁ + z₂))) =
                MulOpposite.op (c₁ ⊗ₜ[k] r₁) • toF (c₂ ⊗ₜ[k] (z₁ + z₂))
              rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add w₁ w₂ h₁ h₂ =>
            change toF (rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] r₁)) (w₁ + w₂)) =
              MulOpposite.op (c₁ ⊗ₜ[k] r₁) • toF (w₁ + w₂)
            rw [map_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add u₁ u₂ h₁ h₂ =>
          change toF (rightActionHom (MulOpposite.op (u₁ + u₂)) w) =
            MulOpposite.op (u₁ + u₂) • toF w
          rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add, add_smul]
          exact congrArg₂ (· + ·) h₁ h₂ }

theorem balancedTensorEquiv_mk_tmul {Γ B₁ B₂ : Type u} [Ring Γ] [Algebra k Γ]
    [AddCommGroup B₁] [Module k B₁] [Module Γ B₁] [Module Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [AddCommGroup B₂] [Module k B₂] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    (c : K) (b₁ : B₁) (b₂ : B₂) :
    (balancedTensorEquiv (k := k) (K := K) (Γ := Γ) (B₁ := B₁) (B₂ := B₂)).toFun
      (BimodBaseChange.mk (c ⊗ₜ[k] BalancedTensor.tmul b₁ b₂)) =
      c • BalancedTensor.tmul (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁))
        (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂)) := by
  unfold balancedTensorEquiv; rfl

end BimodBaseChange

/-- `finrank K (K ⊗[k] V) = finrank k V` for any finite-dimensional `k`-vector space `V`. -/
theorem finrank_baseChange {k K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module.Finite k V] :
    Module.finrank K (K ⊗[k] V) = Module.finrank k V := by
  let b := Module.finBasis k V
  let bK : Module.Basis (Fin (Module.finrank k V)) K (K ⊗[k] V) := b.baseChange K
  rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]

/-- Base change preserves the left transition matrix `SplitData.leftMatrix`. -/
theorem SplitData.leftMatrix_baseChange {k K Γ B : Type u} [Field k] [Field K] [Algebra k K]
    [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (D : SplitData k Γ)
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] :
    (D.baseChange K).leftMatrix (BimodBaseChange k K B) = D.leftMatrix B := by
  refine Matrix.ext fun (i j : Fin D.m) => ?_
  let i' : Fin (D.baseChange K).m := i
  change (Module.finrank K (SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B))
      ((1 : K) ⊗ₜ[k] D.p j)) : ℤ) =
    (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j)) : ℤ)
  congr 1
  -- Build a `K`-linear equivalence `BalancedTensor K (K ⊗_k Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) ≃ₗ[K] K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B`
  -- intertwining right multiplication by `1 ⊗ₜ D.p j` with `id ⊗ₜ (op (D.p j) • ·)`.
  let : Module k (SplitSimpleRight (D.baseChange K) i') := Module.compHom _ (algebraMap k K)
  let eSimple : (K ⊗[k] SplitSimpleRight D i) ≃ₗ[K] SplitSimpleRight (D.baseChange K) i' :=
    let toS : (K ⊗[k] SplitSimpleRight D i) →ₗ[k] SplitSimpleRight (D.baseChange K) i' :=
      TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun v => ⟨fun r => c * algebraMap k K (v.val r)⟩
              map_add' := fun v₁ v₂ => congrArg SplitSimpleRight.mk (by
                funext r
                change c * algebraMap k K (v₁.val r + v₂.val r) =
                  c * algebraMap k K (v₁.val r) + c * algebraMap k K (v₂.val r)
                rw [map_add, mul_add])
              map_smul' := fun a v => congrArg SplitSimpleRight.mk (by
                funext r
                change c * algebraMap k K (a * v.val r) = algebraMap k K a * (c * algebraMap k K (v.val r))
                rw [map_mul, mul_left_comm]) }
          map_add' := fun c₁ c₂ => LinearMap.ext fun v => congrArg SplitSimpleRight.mk (by
            funext r
            change (c₁ + c₂) * algebraMap k K (v.val r) =
              c₁ * algebraMap k K (v.val r) + c₂ * algebraMap k K (v.val r)
            rw [add_mul])
          map_smul' := fun a c => LinearMap.ext fun v => congrArg SplitSimpleRight.mk (by
            funext r
            change (a • c) * algebraMap k K (v.val r) = algebraMap k K a * (c * algebraMap k K (v.val r))
            rw [Algebra.smul_def, mul_assoc]) }
    { toFun := toS
      invFun := fun w => ∑ r : Fin (D.d i), w.val r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k))
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          have hv : v = ∑ r : Fin (D.d i), v.val r • SplitSimpleRight.mk (Pi.single r (1 : k)) := by
            apply (SplitSimpleRight.toFunEquiv D i).injective
            rw [map_sum]
            funext r₀
            rw [Finset.sum_apply]
            change v.val r₀ = ∑ r : Fin (D.d i), v.val r * (Pi.single r (1 : k) : Fin (D.d i) → k) r₀
            rw [Finset.sum_eq_single r₀]
            · simp
            · intro r _ hne; simp [Pi.single_eq_of_ne hne.symm]
            · intro h; exact absurd (Finset.mem_univ r₀) h
          conv_rhs => rw [hv]
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
          refine Finset.sum_congr rfl fun r _ => ?_
          change (c * algebraMap k K (v.val r)) ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)) =
            v.val r • (c ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)))
          rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        | add z₁ z₂ h₁ h₂ =>
          change ∑ r : Fin (D.d i), (toS (z₁ + z₂)).val r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)) = z₁ + z₂
          rw [map_add]
          have hterm : ∀ r : Fin (D.d i),
              (toS z₁ + toS z₂).val r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)) =
                (toS z₁).val r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)) +
                (toS z₂).val r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)) := fun r =>
            TensorProduct.add_tmul ((toS z₁).val r) ((toS z₂).val r) _
          rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) h₁ h₂
      right_inv := fun w => by
        cases w with | mk wf =>
        apply congrArg SplitSimpleRight.mk
        funext (r₀ : Fin (D.d i))
        change (toS (∑ r : Fin (D.d i), wf r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)))).val r₀ = wf r₀
        rw [map_sum]
        have hsum_val : ∀ (f : Fin (D.d i) → SplitSimpleRight (D.baseChange K) i'),
            (∑ r, f r).val r₀ = ∑ r, (f r).val r₀ := fun f => by
          classical
          induction (Finset.univ : Finset (Fin (D.d i))) using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg ((f a).val r₀ + ·) ih
        rw [hsum_val (fun r => toS (wf r ⊗ₜ[k] SplitSimpleRight.mk (Pi.single r (1 : k)))),
          Finset.sum_eq_single r₀]
        · change wf r₀ * algebraMap k K ((Pi.single r₀ (1 : k) : Fin (D.d i) → k) r₀) = wf r₀
          simp
        · intro r _ hrr₀
          change wf r * algebraMap k K ((Pi.single r (1 : k) : Fin (D.d i) → k) r₀) = 0
          simp [Pi.single_eq_of_ne hrr₀.symm]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      map_add' := toS.map_add
      map_smul' := fun d z => by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          apply congrArg SplitSimpleRight.mk; funext r
          change (d * c) * algebraMap k K (v.val r) = d * (c * algebraMap k K (v.val r))
          rw [mul_assoc]
        | add z₁ z₂ h₁ h₂ =>
          change toS (d • (z₁ + z₂)) = d • toS (z₁ + z₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  have heSimple_act : ∀ (c₁ c₂ : K) (x : Γ) (v : SplitSimpleRight D i),
      MulOpposite.op (c₁ ⊗ₜ[k] x : K ⊗[k] Γ) • eSimple (c₂ ⊗ₜ[k] v) =
        eSimple ((c₁ * c₂) ⊗ₜ[k] (MulOpposite.op x • v)) := fun c₁ c₂ x v => by
    apply congrArg SplitSimpleRight.mk; funext (r : Fin (D.d i))
    change Matrix.vecMul (fun s => c₂ * algebraMap k K (v.val s))
        ((D.baseChange K).wed (Ideal.Quotient.mk _ (c₁ ⊗ₜ[k] x)) i) r =
      (c₁ * c₂) * algebraMap k K (Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ x) i) r)
    rw [D.baseChange_wed_mk K c₁ x i]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change c₂ * algebraMap k K (v.val s) * (c₁ * algebraMap k K (D.wed (Ideal.Quotient.mk _ x) i s r)) =
      c₁ * c₂ * (algebraMap k K (v.val s) * algebraMap k K (D.wed (Ideal.Quotient.mk _ x) i s r))
    ring
  let : Module k (BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B)) :=
    Module.compHom _ (algebraMap k K)
  have : IsScalarTower k K
      (BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B)) :=
    ⟨fun a c z => by
      change (a • c) • z = algebraMap k K a • (c • z)
      rw [Algebra.smul_def, mul_smul]⟩
  let bilTo : SplitSimpleRight D i →ₗ[k] B →ₗ[k]
      BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) :=
    { toFun := fun v =>
        { toFun := fun b =>
            BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))
          map_add' := fun b₁ b₂ => by
            have : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (b₁ + b₂)) =
                BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₁) + BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b₂) :=
              BimodBaseChange.ext (TensorProduct.tmul_add 1 b₁ b₂)
            rw [this, tmul_add_right]
          map_smul' := fun a b => by
            have h1 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • b)) =
                algebraMap k K a • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b) := by
              apply BimodBaseChange.ext
              change (1 : K) ⊗ₜ[k] (a • b) = (algebraMap k K a * 1) ⊗ₜ[k] b
              rw [mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
            change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (a • b))) =
              algebraMap k K a • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))
            exact (congrArg (BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] v))) h1).trans
              (tmul_smul_right (k := K) (Γ := K ⊗[k] Γ) (algebraMap k K a)
                (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))) }
      map_add' := fun v₁ v₂ => LinearMap.ext fun b => by
        change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] (v₁ + v₂))) _ = _
        rw [TensorProduct.tmul_add, map_add, tmul_add_left]; rfl
      map_smul' := fun a v => LinearMap.ext fun b => by
        have h1 : eSimple ((1 : K) ⊗ₜ[k] (a • v)) = algebraMap k K a • eSimple ((1 : K) ⊗ₜ[k] v) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          have : (algebraMap k K a) ⊗ₜ[k] v = algebraMap k K a • ((1 : K) ⊗ₜ[k] v) := by
            change (algebraMap k K a) ⊗ₜ[k] v = (algebraMap k K a * 1) ⊗ₜ[k] v; rw [mul_one]
          rw [this, map_smul]
        change BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] (a • v))) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) =
          algebraMap k K a • BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))
        exact (congrArg (BalancedTensor.tmul (k := K) (Γ := K ⊗[k] Γ) · (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))) h1).trans
          (tmul_smul_left (k := K) (Γ := K ⊗[k] Γ) (algebraMap k K a)
            (eSimple ((1 : K) ⊗ₜ[k] v)) (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))) }
  let toF0 : BalancedTensor k Γ (SplitSimpleRight D i) B →ₗ[k]
      BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) :=
    balancedLift bilTo fun v x b => by
      change BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] (MulOpposite.op x • v)))
          (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) =
        BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
          (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (x • b)))
      have h1 : eSimple ((1 : K) ⊗ₜ[k] (MulOpposite.op x • v)) =
          MulOpposite.op ((1 : K) ⊗ₜ[k] x) • eSimple ((1 : K) ⊗ₜ[k] v) := by
        rw [heSimple_act 1 1 x v, one_mul]
      have h2 : BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (x • b)) =
          ((1 : K) ⊗ₜ[k] x) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b) := by
        apply BimodBaseChange.ext; change (1 : K) ⊗ₜ[k] (x • b) = (1 * 1 : K) ⊗ₜ[k] (x • b); rw [one_mul]
      rw [h1, h2, tmul_balanced]
  let toF : (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) →ₗ[K]
      BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) :=
    let toFk : (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) →ₗ[k]
        BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) :=
      TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun z => c • toF0 z
              map_add' := fun z₁ z₂ => by rw [map_add, smul_add]
              map_smul' := fun a z => by change c • toF0 (a • z) = a • (c • toF0 z); rw [map_smul, smul_comm] }
          map_add' := fun c₁ c₂ => LinearMap.ext fun z => add_smul c₁ c₂ (toF0 z)
          map_smul' := fun a c => LinearMap.ext fun z => by
            change (a • c) • toF0 z = a • (c • toF0 z); rw [smul_assoc] }
    { toFun := toFk
      map_add' := toFk.map_add
      map_smul' := fun d w => by
        induction w using TensorProduct.inductionOn with
        | tmul c z => change (d * c) • toF0 z = d • (c • toF0 z); rw [mul_smul]
        | add w₁ w₂ h₁ h₂ => simp only [smul_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let rawBil := BimodBaseChange.balancedTensorInvBil (k := k) (K := K) (Γ := Γ)
      (M₁ := SplitSimpleRight D i) (M₂ := B)
  let bilInv : SplitSimpleRight (D.baseChange K) i' →ₗ[K] BimodBaseChange k K B →ₗ[K]
      (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) :=
    { toFun := fun w =>
        { toFun := fun u => rawBil (eSimple.symm w) u.val
          map_add' := fun u₁ u₂ => map_add (rawBil (eSimple.symm w)) u₁.val u₂.val
          map_smul' := fun d u => map_smul (rawBil (eSimple.symm w)) d u.val }
      map_add' := fun w₁ w₂ => LinearMap.ext fun u => by
        change rawBil (eSimple.symm (w₁ + w₂)) u.val = _
        rw [map_add, map_add, LinearMap.add_apply]; rfl
      map_smul' := fun d w => LinearMap.ext fun u => by
        change rawBil (eSimple.symm (d • w)) u.val = _
        rw [map_smul, map_smul, LinearMap.smul_apply]; rfl }
  let invF : BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) →ₗ[K]
      (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) :=
    balancedLift bilInv fun w u ⟨uB⟩ => by
      induction u using TensorProduct.inductionOn with
      | tmul c₀ x₀ =>
        have hstep : ∀ z : K ⊗[k] SplitSimpleRight D i,
            bilInv (MulOpposite.op (c₀ ⊗ₜ[k] x₀) • eSimple z) ⟨uB⟩ =
              bilInv (eSimple z) ((c₀ ⊗ₜ[k] x₀) • ⟨uB⟩) := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul c₁ v =>
            rw [heSimple_act c₀ c₁ x₀ v]
            induction uB using TensorProduct.inductionOn with
            | tmul c₂ b =>
              change rawBil (eSimple.symm (eSimple ((c₀ * c₁) ⊗ₜ[k] (MulOpposite.op x₀ • v)))) (c₂ ⊗ₜ[k] b) =
                rawBil (eSimple.symm (eSimple (c₁ ⊗ₜ[k] v))) ((c₀ * c₂) ⊗ₜ[k] (x₀ • b))
              rw [eSimple.symm_apply_apply, eSimple.symm_apply_apply,
                BimodBaseChange.balancedTensorInvBil_tmul, BimodBaseChange.balancedTensorInvBil_tmul,
                tmul_balanced, mul_left_comm c₁ c₀ c₂, mul_assoc]
            | add u₁ u₂ h₁ h₂ =>
              change bilInv _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂) =
                bilInv _ ((c₀ ⊗ₜ[k] x₀) • (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂))
              rw [smul_add, map_add, map_add, h₁, h₂]
          | add z₁ z₂ h₁ h₂ =>
            rw [map_add, smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
        simpa [eSimple.apply_symm_apply] using hstep (eSimple.symm w)
      | add u₁ u₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, add_smul, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  let eTens : (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) ≃ₗ[K]
      BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B) :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply balancedTensor_linearMap_ext; intro w ⟨uB⟩
        have hstep : ∀ z : K ⊗[k] SplitSimpleRight D i,
            toF (invF (BalancedTensor.tmul (eSimple z) ⟨uB⟩)) =
              BalancedTensor.tmul (eSimple z) ⟨uB⟩ := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul c₁ v =>
            induction uB using TensorProduct.inductionOn with
            | tmul c₂ b =>
              change toF (rawBil (eSimple.symm (eSimple (c₁ ⊗ₜ[k] v))) (c₂ ⊗ₜ[k] b)) = _
              rw [eSimple.symm_apply_apply, BimodBaseChange.balancedTensorInvBil_tmul]
              have htoF : toF ((c₁ * c₂) ⊗ₜ[k] BalancedTensor.tmul v b) =
                  (c₁ * c₂) • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
                    (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) :=
                TensorProduct.lift.tmul (c₁ * c₂) (BalancedTensor.tmul v b)
              rw [htoF]
              have h1 : eSimple (c₁ ⊗ₜ[k] v) = c₁ • eSimple ((1 : K) ⊗ₜ[k] v) := by
                rw [← map_smul]; congr 1; change c₁ ⊗ₜ[k] v = (c₁ * 1) ⊗ₜ[k] v; rw [mul_one]
              have h2 : BimodBaseChange.mk (c₂ ⊗ₜ[k] b) = c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b) := by
                apply BimodBaseChange.ext; change c₂ ⊗ₜ[k] b = (c₂ * 1) ⊗ₜ[k] b; rw [mul_one]
              calc (c₁ * c₂) • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
                      (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))
                  = c₁ • (c₂ • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
                      (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))) := mul_smul c₁ c₂ _
                _ = c₁ • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
                      (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) :=
                    congrArg (c₁ • ·) (tmul_smul_right (k := K) (Γ := K ⊗[k] Γ) c₂ _ _).symm
                _ = BalancedTensor.tmul (c₁ • eSimple ((1 : K) ⊗ₜ[k] v))
                      (c₂ • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) :=
                    (tmul_smul_left (k := K) (Γ := K ⊗[k] Γ) c₁ _ _).symm
                _ = BalancedTensor.tmul (eSimple (c₁ ⊗ₜ[k] v))
                      (BimodBaseChange.mk (c₂ ⊗ₜ[k] b)) := by rw [← h1, ← h2]
            | add u₁ u₂ h₁ h₂ =>
              change toF (invF (BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂))) =
                BalancedTensor.tmul _ (BimodBaseChange.mk u₁ + BimodBaseChange.mk u₂)
              rw [tmul_add_right, map_add, map_add, h₁, h₂]
          | add z₁ z₂ h₁ h₂ =>
            rw [map_add, tmul_add_left, map_add, map_add, h₁, h₂]
        simpa [eSimple.apply_symm_apply] using hstep (eSimple.symm w))
      (by
        apply LinearMap.ext; intro w
        induction w using TensorProduct.inductionOn with
        | tmul c z =>
          induction z using balancedTensor_inductionOn with
          | tmul v b =>
            have htoF : toF (c ⊗ₜ[k] BalancedTensor.tmul v b) =
                c • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
                  (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) :=
              TensorProduct.lift.tmul c (BalancedTensor.tmul v b)
            change invF (toF (c ⊗ₜ[k] BalancedTensor.tmul v b)) = c ⊗ₜ[k] BalancedTensor.tmul v b
            rw [htoF, map_smul]
            change c • (rawBil (eSimple.symm (eSimple ((1 : K) ⊗ₜ[k] v))) ((1 : K) ⊗ₜ[k] b)) = _
            rw [eSimple.symm_apply_apply, BimodBaseChange.balancedTensorInvBil_tmul]
            change (c * (1 * 1)) ⊗ₜ[k] BalancedTensor.tmul v b = c ⊗ₜ[k] BalancedTensor.tmul v b
            rw [mul_one, mul_one]
          | add z₁ z₂ h₁ h₂ =>
            change invF (toF (c ⊗ₜ[k] (z₁ + z₂))) = c ⊗ₜ[k] (z₁ + z₂)
            rw [TensorProduct.tmul_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | add w₁ w₂ h₁ h₂ =>
          change invF (toF (w₁ + w₂)) = w₁ + w₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
  let act (x : Γ) : (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) →ₗ[K]
      (K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B) :=
    LinearMap.baseChange K
      { toFun := fun z => MulOpposite.op x • z
        map_add' := fun z₁ z₂ => smul_add (MulOpposite.op x) z₁ z₂
        map_smul' := fun a z => (smul_comm a (MulOpposite.op x) z).symm }
  have heTens_act : ∀ (x : Γ) (w : K ⊗[k] BalancedTensor k Γ (SplitSimpleRight D i) B),
      eTens (act x w) = MulOpposite.op ((1 : K) ⊗ₜ[k] x) • eTens w := fun x w => by
    induction w using TensorProduct.inductionOn with
    | tmul c z =>
      induction z using balancedTensor_inductionOn with
      | tmul v b =>
        have h1 : toF (c ⊗ₜ[k] BalancedTensor.tmul v (MulOpposite.op x • b)) =
            c • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
              (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op x • b))) :=
          TensorProduct.lift.tmul c (BalancedTensor.tmul v (MulOpposite.op x • b))
        have h2 : toF (c ⊗ₜ[k] BalancedTensor.tmul v b) =
            c • BalancedTensor.tmul (eSimple ((1 : K) ⊗ₜ[k] v))
              (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b)) :=
          TensorProduct.lift.tmul c (BalancedTensor.tmul v b)
        change toF (c ⊗ₜ[k] BalancedTensor.tmul v (MulOpposite.op x • b)) =
          MulOpposite.op ((1 : K) ⊗ₜ[k] x) • toF (c ⊗ₜ[k] BalancedTensor.tmul v b)
        rw [h1, h2, smul_comm]
        congr 1
        change BalancedTensor.tmul _ (BimodBaseChange.mk ((1 : K) ⊗ₜ[k] (MulOpposite.op x • b))) =
          BalancedTensor.tmul _ (MulOpposite.op ((1 : K) ⊗ₜ[k] x) • BimodBaseChange.mk ((1 : K) ⊗ₜ[k] b))
        congr 1; apply BimodBaseChange.ext
        change (1 : K) ⊗ₜ[k] (MulOpposite.op x • b) = (1 * 1 : K) ⊗ₜ[k] (MulOpposite.op x • b)
        rw [one_mul]
      | add z₁ z₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, h₁, h₂]
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, smul_add, h₁, h₂]
  let pr : BalancedTensor k Γ (SplitSimpleRight D i) B →ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j) :=
    { toFun := fun z => ⟨MulOpposite.op (D.p j) • z, ⟨z, rfl⟩⟩
      map_add' := fun z₁ z₂ => Subtype.ext (smul_add _ z₁ z₂)
      map_smul' := fun a z => Subtype.ext (smul_comm _ a z) }
  let inc : SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j) →ₗ[k]
      BalancedTensor k Γ (SplitSimpleRight D i) B := Submodule.subtype _
  let eP : SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γ) (SplitSimpleRight (D.baseChange K) i') (BimodBaseChange k K B))
      ((1 : K) ⊗ₜ[k] D.p j) ≃ₗ[K]
      (K ⊗[k] SplitSimpleRight.rightPeirce (k := k)
        (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j)) :=
    { toFun := fun v => LinearMap.baseChange K pr (eTens.symm v.1)
      invFun := fun w => ⟨eTens (LinearMap.baseChange K inc w), by
        refine ⟨eTens (LinearMap.baseChange K inc w), ?_⟩
        change MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j) • eTens (LinearMap.baseChange K inc w) =
          eTens (LinearMap.baseChange K inc w)
        rw [← heTens_act]
        congr 1
        induction w using TensorProduct.inductionOn with
        | tmul c u =>
          obtain ⟨z, hz⟩ := u.2
          change c ⊗ₜ[k] (MulOpposite.op (D.p j) • u.1) = c ⊗ₜ[k] u.1
          congr 1
          have hz' : MulOpposite.op (D.p j) • z = u.1 := hz
          rw [← hz', smul_smul, ← MulOpposite.op_mul, (D.p_idem j).eq]
        | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]⟩
      left_inv := fun v => by
        apply Subtype.ext
        obtain ⟨z, hz⟩ := v.2
        have hv : eTens.symm v.1 = act (D.p j) (eTens.symm z) := by
          apply eTens.injective
          rw [eTens.apply_symm_apply, heTens_act, eTens.apply_symm_apply]
          exact hz.symm
        change eTens ((LinearMap.baseChange K inc).comp (LinearMap.baseChange K pr) (eTens.symm v.1)) = v.1
        have hcomp : (LinearMap.baseChange K inc).comp (LinearMap.baseChange K pr) = act (D.p j) := by
          apply LinearMap.ext; intro w
          induction w using TensorProduct.inductionOn with
          | tmul c u => rfl
          | add w₁ w₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        rw [hcomp, hv]
        have hidem : ∀ w, act (D.p j) (act (D.p j) w) = act (D.p j) w := fun w => by
          induction w using TensorProduct.inductionOn with
          | tmul c u =>
            change c ⊗ₜ[k] (MulOpposite.op (D.p j) • (MulOpposite.op (D.p j) • u)) =
              c ⊗ₜ[k] (MulOpposite.op (D.p j) • u)
            rw [smul_smul, ← MulOpposite.op_mul, (D.p_idem j).eq]
          | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        rw [hidem, ← hv, eTens.apply_symm_apply]
      right_inv := fun w => by
        dsimp only
        rw [eTens.symm_apply_apply]
        induction w using TensorProduct.inductionOn with
        | tmul c u =>
          obtain ⟨z, hz⟩ := u.2
          change c ⊗ₜ[k] (⟨MulOpposite.op (D.p j) • u.1, ⟨u.1, rfl⟩⟩ :
            SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j)) =
            c ⊗ₜ[k] u
          congr 1; apply Subtype.ext
          have hz' : MulOpposite.op (D.p j) • z = u.1 := hz
          change MulOpposite.op (D.p j) • u.1 = u.1
          rw [← hz', smul_smul, ← MulOpposite.op_mul, (D.p_idem j).eq]
        | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      map_add' := fun v₁ v₂ => by simp
      map_smul' := fun c v => by simp }
  rw [eP.finrank_eq, finrank_baseChange]

/-- Base change preserves the right transition matrix `SplitData.rightMatrix`. -/
theorem SplitData.rightMatrix_baseChange {k K Γ B : Type u} [Field k] [Field K] [Algebra k K]
    [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]
    (D : SplitData k Γ)
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] :
    (D.baseChange K).rightMatrix (BimodBaseChange k K B) = D.rightMatrix B := by
  -- Transport along the `K`-algebra isomorphism `eOp : (K ⊗[k] Γ)ᵐᵒᵖ ≃ₐ[K] K ⊗[k] Γᵐᵒᵖ`.
  unfold SplitData.rightMatrix
  rw [← (D.op).leftMatrix_baseChange (K := K) (B := BimodOp B)]
  -- Compare `((D.baseChange K).op).leftMatrix (BimodOp (BimodBaseChange k K B))` with
  -- `(D.op.baseChange K).leftMatrix (BimodBaseChange k K (BimodOp B))` entrywise.
  refine Matrix.ext fun (i j : Fin D.m) => ?_
  let i1 : Fin (D.baseChange K).op.m := i
  let i2 : Fin (D.op.baseChange K).m := i
  change (Module.finrank K (SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γ)ᵐᵒᵖ (SplitSimpleRight (D.baseChange K).op i1)
        (BimodOp (BimodBaseChange k K B)))
      (MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j))) : ℤ) =
    (Module.finrank K (SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γᵐᵒᵖ) (SplitSimpleRight (D.op.baseChange K) i2)
        (BimodBaseChange k K (BimodOp B)))
      ((1 : K) ⊗ₜ[k] MulOpposite.op (D.p j))) : ℤ)
  congr 1
  have hwed_eq : ∀ (c : K) (x : Γ) (l : Fin D.m),
      (D.baseChange K).op.wed (Ideal.Quotient.mk _ (MulOpposite.op (c ⊗ₜ[k] x))) l =
        (D.op.baseChange K).wed (Ideal.Quotient.mk _ (c ⊗ₜ[k] MulOpposite.op x)) l := fun c x l => by
    have h1 : (D.baseChange K).op.wed (Ideal.Quotient.mk _ (MulOpposite.op (c ⊗ₜ[k] x))) l =
        ((D.baseChange K).wed (Ideal.Quotient.mk _ (c ⊗ₜ[k] x)) l)ᵀ := by
      unfold SplitData.op; dsimp only
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk]
      rfl
    have h2 : D.op.wed (Ideal.Quotient.mk _ (MulOpposite.op x)) l =
        (D.wed (Ideal.Quotient.mk _ x) l)ᵀ := by
      unfold SplitData.op; dsimp only
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv_apply,
        TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk]
      rfl
    let l' : Fin D.op.m := l
    rw [h1, D.baseChange_wed_mk K c x l, D.op.baseChange_wed_mk K c (MulOpposite.op x) l', h2]
    exact Matrix.ext fun (r s : Fin (D.d l)) => rfl
  let eS : SplitSimpleRight (D.baseChange K).op i1 ≃ₗ[K] SplitSimpleRight (D.op.baseChange K) i2 :=
    { toFun := fun v => ⟨v.val⟩
      invFun := fun v => ⟨v.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eB : BimodOp (BimodBaseChange k K B) ≃ₗ[K] BimodBaseChange k K (BimodOp B) :=
    { toFun := fun ⟨⟨w⟩⟩ => ⟨TensorProduct.map LinearMap.id
        { toFun := BimodOp.mk, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } w⟩
      invFun := fun ⟨w⟩ => ⟨⟨TensorProduct.map LinearMap.id
        { toFun := BimodOp.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } w⟩⟩
      left_inv := fun ⟨⟨w⟩⟩ => by
        apply congrArg BimodOp.mk; apply BimodBaseChange.ext
        induction w using TensorProduct.inductionOn with
        | tmul c b => rfl
        | add w₁ w₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      right_inv := fun ⟨w⟩ => by
        apply BimodBaseChange.ext
        induction w using TensorProduct.inductionOn with
        | tmul c b => rfl
        | add w₁ w₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      map_add' := fun ⟨⟨w₁⟩⟩ ⟨⟨w₂⟩⟩ => BimodBaseChange.ext (map_add _ w₁ w₂)
      map_smul' := fun d ⟨⟨w⟩⟩ => BimodBaseChange.ext (by
        induction w using TensorProduct.inductionOn with
        | tmul c b => rfl
        | add w₁ w₂ h₁ h₂ =>
          change TensorProduct.map LinearMap.id _ (d • (w₁ + w₂)) =
            d • TensorProduct.map LinearMap.id _ (w₁ + w₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂) }
  let eTens : BalancedTensor K (K ⊗[k] Γ)ᵐᵒᵖ (SplitSimpleRight (D.baseChange K).op i1)
        (BimodOp (BimodBaseChange k K B)) ≃ₗ[K]
      BalancedTensor K (K ⊗[k] Γᵐᵒᵖ) (SplitSimpleRight (D.op.baseChange K) i2)
        (BimodBaseChange k K (BimodOp B)) := by
    let toF : BalancedTensor K (K ⊗[k] Γ)ᵐᵒᵖ (SplitSimpleRight (D.baseChange K).op i1)
          (BimodOp (BimodBaseChange k K B)) →ₗ[K]
        BalancedTensor K (K ⊗[k] Γᵐᵒᵖ) (SplitSimpleRight (D.op.baseChange K) i2)
          (BimodBaseChange k K (BimodOp B)) :=
      balancedLift
        { toFun := fun v =>
            { toFun := fun b => BalancedTensor.tmul (eS v) (eB b)
              map_add' := fun b₁ b₂ => by rw [map_add, tmul_add_right]
              map_smul' := fun d b => by rw [map_smul, tmul_smul_right]; rfl }
          map_add' := fun v₁ v₂ => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [map_add, tmul_add_left]
          map_smul' := fun d v => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [map_smul, tmul_smul_left] }
        fun v u₀ ⟨⟨w⟩⟩ => by
          induction u₀ using MulOpposite.rec' with | h u =>
          induction u using TensorProduct.inductionOn with
          | tmul c₁ x₁ =>
            have h1 : eS (MulOpposite.op (MulOpposite.op (c₁ ⊗ₜ[k] x₁)) • v) =
                MulOpposite.op (c₁ ⊗ₜ[k] MulOpposite.op x₁) • eS v := by
              apply congrArg SplitSimpleRight.mk; funext r
              change Matrix.vecMul v.val ((D.baseChange K).op.wed (Ideal.Quotient.mk _ (MulOpposite.op (c₁ ⊗ₜ[k] x₁))) i1) r =
                Matrix.vecMul v.val ((D.op.baseChange K).wed (Ideal.Quotient.mk _ (c₁ ⊗ₜ[k] MulOpposite.op x₁)) i2) r
              exact congrFun (congrArg (Matrix.vecMul v.val) (hwed_eq c₁ x₁ i)) r
            have h2 : eB (MulOpposite.op (c₁ ⊗ₜ[k] x₁) • BimodOp.mk (BimodBaseChange.mk w)) =
                (c₁ ⊗ₜ[k] MulOpposite.op x₁) • eB (BimodOp.mk (BimodBaseChange.mk w)) := by
              apply BimodBaseChange.ext
              induction w using TensorProduct.inductionOn with
              | tmul c₂ b => rfl
              | add w₁ w₂ h₁' h₂' =>
                change TensorProduct.map LinearMap.id _ (BimodBaseChange.rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] x₁)) (w₁ + w₂)) =
                  BimodBaseChange.leftActionHom (c₁ ⊗ₜ[k] MulOpposite.op x₁) (TensorProduct.map LinearMap.id _ (w₁ + w₂))
                rw [map_add, map_add, map_add, map_add]
                exact congrArg₂ (· + ·) h₁' h₂'
            change BalancedTensor.tmul (eS (MulOpposite.op (MulOpposite.op (c₁ ⊗ₜ[k] x₁)) • v)) (eB ⟨⟨w⟩⟩) =
              BalancedTensor.tmul (eS v) (eB (MulOpposite.op (c₁ ⊗ₜ[k] x₁) • ⟨⟨w⟩⟩))
            rw [h1, h2, tmul_balanced]
          | add u₁ u₂ h₁ h₂ =>
            rw [MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul, map_add, map_add,
              LinearMap.add_apply]
            exact congrArg₂ (· + ·) h₁ h₂
    let invF : BalancedTensor K (K ⊗[k] Γᵐᵒᵖ) (SplitSimpleRight (D.op.baseChange K) i2)
          (BimodBaseChange k K (BimodOp B)) →ₗ[K]
        BalancedTensor K (K ⊗[k] Γ)ᵐᵒᵖ (SplitSimpleRight (D.baseChange K).op i1)
          (BimodOp (BimodBaseChange k K B)) :=
      balancedLift
        { toFun := fun v =>
            { toFun := fun b => BalancedTensor.tmul (eS.symm v) (eB.symm b)
              map_add' := fun b₁ b₂ => by rw [map_add, tmul_add_right]
              map_smul' := fun d b => by rw [map_smul, tmul_smul_right]; rfl }
          map_add' := fun v₁ v₂ => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [map_add, tmul_add_left]
          map_smul' := fun d v => LinearMap.ext fun b => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            rw [map_smul, tmul_smul_left] }
        fun v u ⟨w⟩ => by
          induction u using TensorProduct.inductionOn with
          | tmul c₁ x₁ =>
            obtain ⟨x₁'⟩ := x₁
            have h1 : eS.symm (MulOpposite.op (c₁ ⊗ₜ[k] MulOpposite.op x₁') • v) =
                MulOpposite.op (MulOpposite.op (c₁ ⊗ₜ[k] x₁')) • eS.symm v := by
              apply congrArg SplitSimpleRight.mk; funext r
              change Matrix.vecMul v.val ((D.op.baseChange K).wed (Ideal.Quotient.mk _ (c₁ ⊗ₜ[k] MulOpposite.op x₁')) i2) r =
                Matrix.vecMul v.val ((D.baseChange K).op.wed (Ideal.Quotient.mk _ (MulOpposite.op (c₁ ⊗ₜ[k] x₁'))) i1) r
              exact congrFun (congrArg (Matrix.vecMul v.val) (hwed_eq c₁ x₁' i).symm) r
            have h2 : eB.symm ((c₁ ⊗ₜ[k] MulOpposite.op x₁') • BimodBaseChange.mk w) =
                MulOpposite.op (c₁ ⊗ₜ[k] x₁') • eB.symm (BimodBaseChange.mk w) := by
              apply congrArg BimodOp.mk; apply BimodBaseChange.ext
              induction w using TensorProduct.inductionOn with
              | tmul c₂ b => rfl
              | add w₁ w₂ h₁' h₂' =>
                change TensorProduct.map LinearMap.id _ (BimodBaseChange.leftActionHom (c₁ ⊗ₜ[k] MulOpposite.op x₁') (w₁ + w₂)) =
                  BimodBaseChange.rightActionHom (MulOpposite.op (c₁ ⊗ₜ[k] x₁')) (TensorProduct.map LinearMap.id _ (w₁ + w₂))
                rw [map_add, map_add, map_add, map_add]
                exact congrArg₂ (· + ·) h₁' h₂'
            change BalancedTensor.tmul (eS.symm (MulOpposite.op (c₁ ⊗ₜ[k] MulOpposite.op x₁') • v)) (eB.symm ⟨w⟩) =
              BalancedTensor.tmul (eS.symm v) (eB.symm ((c₁ ⊗ₜ[k] MulOpposite.op x₁') • ⟨w⟩))
            rw [h1, h2, tmul_balanced]
          | add u₁ u₂ h₁ h₂ =>
            rw [MulOpposite.op_add, add_smul, add_smul, map_add, map_add, LinearMap.add_apply]
            exact congrArg₂ (· + ·) h₁ h₂
    exact LinearEquiv.ofLinearMap toF invF
      (by
        apply balancedTensor_linearMap_ext; intro v b
        change BalancedTensor.tmul (eS (eS.symm v)) (eB (eB.symm b)) = BalancedTensor.tmul v b
        rw [eS.apply_symm_apply, eB.apply_symm_apply])
      (by
        apply balancedTensor_linearMap_ext; intro v b
        change BalancedTensor.tmul (eS.symm (eS v)) (eB.symm (eB b)) = BalancedTensor.tmul v b
        rw [eS.symm_apply_apply, eB.symm_apply_apply])
  have heTens_act : ∀ z,
      eTens (MulOpposite.op (MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j)) • z) =
        MulOpposite.op ((1 : K) ⊗ₜ[k] MulOpposite.op (D.p j)) • eTens z := fun z => by
    induction z using balancedTensor_inductionOn with
    | tmul v b =>
      obtain ⟨⟨w⟩⟩ := b
      change BalancedTensor.tmul (eS v) (eB (MulOpposite.op (MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j)) • ⟨⟨w⟩⟩)) =
        BalancedTensor.tmul (eS v) (MulOpposite.op ((1 : K) ⊗ₜ[k] MulOpposite.op (D.p j)) • eB ⟨⟨w⟩⟩)
      congr 1; apply BimodBaseChange.ext
      induction w using TensorProduct.inductionOn with
      | tmul c b₀ => rfl
      | add w₁ w₂ h₁ h₂ =>
        change TensorProduct.map LinearMap.id _ (BimodBaseChange.leftActionHom ((1 : K) ⊗ₜ[k] D.p j) (w₁ + w₂)) =
          BimodBaseChange.rightActionHom (MulOpposite.op ((1 : K) ⊗ₜ[k] MulOpposite.op (D.p j)))
            (TensorProduct.map LinearMap.id _ (w₁ + w₂))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
    | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  let eP : SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γ)ᵐᵒᵖ (SplitSimpleRight (D.baseChange K).op i1)
        (BimodOp (BimodBaseChange k K B)))
      (MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j)) ≃ₗ[K]
      SplitSimpleRight.rightPeirce (k := K)
      (M := BalancedTensor K (K ⊗[k] Γᵐᵒᵖ) (SplitSimpleRight (D.op.baseChange K) i2)
        (BimodBaseChange k K (BimodOp B)))
      ((1 : K) ⊗ₜ[k] MulOpposite.op (D.p j)) :=
    { toFun := fun v => ⟨eTens v.1, by
        obtain ⟨z, hz⟩ := v.2
        exact ⟨eTens z, (heTens_act z).symm.trans (congrArg eTens hz)⟩⟩
      invFun := fun w => ⟨eTens.symm w.1, by
        obtain ⟨z, hz⟩ := w.2
        refine ⟨eTens.symm z, ?_⟩
        apply eTens.injective
        change eTens (MulOpposite.op (MulOpposite.op ((1 : K) ⊗ₜ[k] D.p j)) • eTens.symm z) =
          eTens (eTens.symm w.1)
        rw [heTens_act, eTens.apply_symm_apply, eTens.apply_symm_apply]
        exact hz⟩
      left_inv := fun v => Subtype.ext (eTens.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (eTens.apply_symm_apply w.1)
      map_add' := fun v₁ v₂ => Subtype.ext (eTens.map_add v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (eTens.map_smul c v.1) }
  exact eP.finrank_eq

end BimodBaseChange

end ExactCategoriesProjectiveInjective.Bimodule
