module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import ExactCategoriesProjectiveInjective.Bimodule.BalancedTensor
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.RingTheory.Idempotents.Semiperfect
public import TauCeti.RingTheory.Jacobson.BaseChange
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.Semisimple.Wedderburn.Split
public import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Split finite-dimensional algebras, primitive idempotents, and simple modules

Over an arbitrary field `k`, a finite-dimensional `k`-algebra `Γ` is split
(`ExactCategoriesProjectiveInjective.Statement.IsSplitAlgebra k Γ`) when every simple right `Γ`-module has
endomorphism ring `k`. This file develops the split Wedderburn data `SplitData k Γ`:

1. Over an algebraically closed field, every finite-dimensional algebra is split.
2. Any split finite-dimensional `k`-algebra admits a split Wedderburn presentation
   `Γ ⧸ J(Γ) ≃ₐ[k] ∏_{i : Fin m} M_{d i}(k)` together with pairwise orthogonal primitive
   idempotents `p : Fin m → Γ` whose images in `Γ ⧸ J(Γ)` are rank-1 idempotents in each block
   (and zero in all other blocks).
3. `SplitData` transfers to `Γᵐᵒᵖ` and to any field base change `K ⊗[k] Γ` with the same block
   count `m` and block degrees `d`.
4. Explicit simple right modules `L i` and left modules `L' i` satisfy
   `finrank k (L i · p j) = δ_{ij}`, `finrank k (p j · L' i) = δ_{ij}`, and
   `tr_k(v ↦ v · r | M) = ∑ i, finrank k (M · p i) · Matrix.trace (wed (mk r) i)` for every
   finite-dimensional right `Γ`-module `M`.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory MulOpposite

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u w

section AlgClosed

/-- Over an algebraically closed field `k`, every finite-dimensional division `k`-algebra `D` has
bijective structure map `k → D`. -/
theorem bijective_algebraMap_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {D : Type*} [DivisionRing D] [Algebra k D] [Module.Finite k D] :
    Function.Bijective (algebraMap k D) := by
  refine ⟨(algebraMap k D).injective, fun x => ?_⟩
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  let p := minpoly k x
  have hdeg : p.degree ≠ 0 := by
    have hpos : 0 < p.natDegree := minpoly.natDegree_pos hint
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact_mod_cast hpos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hdeg
  have hdvd : Polynomial.X - Polynomial.C c ∣ p := Polynomial.dvd_iff_isRoot.mpr hc
  have hirr : Irreducible p := minpoly.irreducible hint
  have hlin : Polynomial.X - Polynomial.C c = p := by
    obtain ⟨q, hq⟩ := hdvd
    have hunit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left
      (Polynomial.irreducible_X_sub_C c).not_isUnit
    have hmonic : q.Monic := by
      have hm1 : p.Monic := minpoly.monic hint
      have hm2 : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
      rw [hq] at hm1
      exact hm2.of_mul_monic_left hm1
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic
      (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    rw [hq, hq1, mul_one]
  have haeval : Polynomial.aeval x p = 0 := minpoly.aeval k x
  rw [← hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haeval
  exact ⟨c, haeval.symm⟩

/-- Over an algebraically closed field `k`, every finite-dimensional `k`-algebra is split. -/
theorem isSplitAlgebra_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (Γ : Type u) [Ring Γ] [Algebra k Γ] [Module.Finite k Γ] :
    IsSplitAlgebra k Γ := by
  classical
  intro I hI
  have : IsSimpleModule Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl _ _⟩⟩
  have : Module.Finite k (Γᵐᵒᵖ ⧸ I) :=
    Module.Finite.of_surjective (I.mkQ.restrictScalars k) (Submodule.mkQ_surjective I)
  have : Module.Finite k (Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I)) := by
    let incl : Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I) →ₗ[k] Module.End k (Γᵐᵒᵖ ⧸ I) :=
      { toFun := fun f => f.restrictScalars k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun f g h =>
      LinearMap.ext fun x => LinearMap.congr_fun h x
    exact Module.Finite.of_injective incl hinj
  exact bijective_algebraMap_of_isAlgClosed (k := k) (D := Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I))

end AlgClosed

section MatrixHelpers

variable {k : Type u} [Field k]

/-- Transpose equivalence `(Matrix (Fin d) (Fin d) k)ᵐᵒᵖ ≃ₐ[k] Matrix (Fin d) (Fin d) k`. -/
def matrixMulOppositeAlgEquiv (d : ℕ) :
    (Matrix (Fin d) (Fin d) k)ᵐᵒᵖ ≃ₐ[k] Matrix (Fin d) (Fin d) k where
  toFun A := A.unop.transpose
  invFun A := op A.transpose
  left_inv A := by cases A; simp
  right_inv A := by simp
  map_mul' A B := by simp [Matrix.transpose_mul]
  map_add' A B := by simp [Matrix.transpose_add]
  map_smul' c A := by simp [Matrix.transpose_smul]

/-- A symmetric `k`-linear functional on `Matrix (Fin d) (Fin d) k` is a scalar multiple of
`Matrix.trace`. -/
theorem eq_smul_trace_of_mul_comm {d : ℕ} [NeZero d]
    (φ : Matrix (Fin d) (Fin d) k →ₗ[k] k)
    (hsym : ∀ A B, φ (A * B) = φ (B * A)) :
    ∃ c : k, ∀ A, φ A = c * Matrix.trace A := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨φ (Matrix.single i₀ i₀ 1), fun A => ?_⟩
  have hdecomp : A = ∑ i : Fin d, ∑ j : Fin d, A i j • Matrix.single i j (1 : k) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro i _ hir
      apply Finset.sum_eq_zero; intro j _; simp [hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  have hinner : ∀ i : Fin d,
      φ (∑ j : Fin d, A i j • Matrix.single i j (1 : k)) =
        A i i * φ (Matrix.single i₀ i₀ 1) := by
    intro i
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
      congr 1
      have h1 : Matrix.single i i (1 : k) =
          Matrix.single i i₀ (1 : k) * Matrix.single i₀ i (1 : k) := by
        simp [Matrix.single_mul_single_same]
      have h2 : Matrix.single i₀ i₀ (1 : k) =
          Matrix.single i₀ i (1 : k) * Matrix.single i i₀ (1 : k) := by
        simp [Matrix.single_mul_single_same]
      rw [h1, hsym, ← h2]
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      have h1 : Matrix.single i j (1 : k) =
          Matrix.single i i (1 : k) * Matrix.single i j (1 : k) := by
        simp [Matrix.single_mul_single_same]
      have h2 : Matrix.single i j (1 : k) * Matrix.single i i (1 : k) = 0 := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro t _
        split_ifs <;> simp_all
      rw [h1, hsym, h2, map_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← Finset.sum_mul, mul_comm]
  rfl

/-- An idempotent matrix `E : Matrix (Fin d) (Fin d) k` whose corner `E M_d(k) E` is a local ring
has `finrank k (LinearMap.range E.mulVecLin) = 1`, `finrank k (LinearMap.range E.transpose.mulVecLin) = 1`,
and `Matrix.trace E = 1`. -/
theorem matrix_idempotent_rank_one_of_local_corner {d : ℕ}
    (E : Matrix (Fin d) (Fin d) k) (hE : IsIdempotentElem E)
    (hloc : IsLocalRing hE.Corner) :
    Module.finrank k (LinearMap.range E.mulVecLin) = 1 ∧
    Module.finrank k (LinearMap.range E.transpose.mulVecLin) = 1 ∧
    Matrix.trace E = 1 := by
  let V := LinearMap.range E.mulVecLin
  have hE_idem_lin : E.mulVecLin.comp E.mulVecLin = E.mulVecLin := by
    apply LinearMap.ext; intro x
    change E.mulVec (E.mulVec x) = E.mulVec x
    rw [Matrix.mulVec_mulVec, hE.eq]
  have hE_on_V : ∀ v : V, E.mulVec v.1 = v.1 := by
    rintro ⟨_, ⟨w, rfl⟩⟩
    change (E.mulVecLin (E.mulVecLin w)) = E.mulVecLin w
    exact LinearMap.congr_fun hE_idem_lin w
  -- Corner ring `hE.Corner` is ring-isomorphic to `Module.End k V`.
  let toEnd : hE.Corner →+* Module.End k V :=
    { toFun := fun x =>
        { toFun := fun v => ⟨x.1.mulVec v.1, by
            have h1 : E * x.1 = x.1 := hE.mul_corner_val x
            refine ⟨x.1.mulVec v.1, ?_⟩
            change E.mulVec (x.1.mulVec v.1) = x.1.mulVec v.1
            rw [Matrix.mulVec_mulVec, h1]⟩
          map_add' := fun a b => Subtype.ext (Matrix.mulVec_add x.1 a.1 b.1)
          map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul x.1 c a.1) }
      map_one' := by
        apply LinearMap.ext; intro v
        exact Subtype.ext (hE_on_V v)
      map_mul' := fun x y => by
        apply LinearMap.ext; intro v
        exact Subtype.ext (Matrix.mulVec_mulVec v.1 x.1 y.1).symm
      map_zero' := by
        apply LinearMap.ext; intro v
        exact Subtype.ext (Matrix.zero_mulVec v.1)
      map_add' := fun x y => by
        apply LinearMap.ext; intro v
        exact Subtype.ext (Matrix.add_mulVec x.1 y.1 v.1) }
  have htoEnd_bij : Function.Bijective toEnd := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      ext i j
      have hxE : x.1 * E = x.1 := hE.corner_val_mul x
      have hyE : y.1 * E = y.1 := hE.corner_val_mul y
      have hv : E.mulVec (Pi.single j 1) ∈ V := ⟨Pi.single j 1, rfl⟩
      have hfun := congrFun (congrArg (fun f : Module.End k V => (f ⟨_, hv⟩).1) hxy) i
      change x.1.mulVec (E.mulVec (Pi.single j 1)) i = y.1.mulVec (E.mulVec (Pi.single j 1)) i at hfun
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hxE, hyE] at hfun
      simpa [Matrix.mulVec_single] using hfun
    · intro f
      let fExt : (Fin d → k) →ₗ[k] (Fin d → k) :=
        V.subtype.comp (f.comp (E.mulVecLin.codRestrict V fun w => ⟨w, rfl⟩))
      let A : Matrix (Fin d) (Fin d) k := LinearMap.toMatrix' fExt
      have hA_mulVec : ∀ w, A.mulVec w = fExt w := fun w => by
        simp [A]
      have hEA : E * A = A := by
        ext i j
        have h1 : (E * A).mulVec (Pi.single j 1) = A.mulVec (Pi.single j 1) := by
          rw [← Matrix.mulVec_mulVec, hA_mulVec]
          exact hE_on_V (f ⟨E.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩)
        have h2 := congrFun h1 i
        simpa [Matrix.mulVec_single] using h2
      have hAE : A * E = A := by
        ext i j
        have h1 : (A * E).mulVec (Pi.single j 1) = A.mulVec (Pi.single j 1) := by
          rw [← Matrix.mulVec_mulVec, hA_mulVec, hA_mulVec]
          change (f ⟨E.mulVec (E.mulVec (Pi.single j 1)), _⟩).1 =
            (f ⟨E.mulVec (Pi.single j 1), _⟩).1
          congr 2
          apply Subtype.ext
          change E.mulVec (E.mulVec (Pi.single j 1)) = E.mulVec (Pi.single j 1)
          rw [Matrix.mulVec_mulVec, hE.eq]
        have h2 := congrFun h1 i
        simpa [Matrix.mulVec_single] using h2
      refine ⟨⟨A, ⟨A, by dsimp; rw [hEA, hAE]⟩⟩, ?_⟩
      apply LinearMap.ext; intro v
      apply Subtype.ext
      change (A.mulVec v.1) = (f v).1
      rw [hA_mulVec]
      change (f ⟨E.mulVec v.1, _⟩).1 = (f v).1
      congr 2
      exact Subtype.ext (hE_on_V v)
  let eEnd : hE.Corner ≃+* Module.End k V := RingEquiv.ofBijective toEnd htoEnd_bij
  have hlocEnd : IsLocalRing (Module.End k V) := eEnd.isLocalRing
  -- A finite-dimensional vector space `V` has `End k V` local iff `finrank k V = 1`.
  have hdimV : Module.finrank k V = 1 := by
    have hnt : Nontrivial (Module.End k V) := inferInstance
    have hpos : 0 < Module.finrank k V := by
      by_contra h0
      have hdim0 : Module.finrank k V = 0 := by omega
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim0
      have : Subsingleton (Module.End k V) := inferInstance
      exact not_subsingleton (Module.End k V) this
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank k V := by omega
    let b := Module.finBasis k V
    let i0 : Fin (Module.finrank k V) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank k V) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let p : Module.End k V := b.constr k (fun i => if i = i0 then b i0 else 0)
    have hp_not_unit : ¬ IsUnit p := by
      intro hu
      have hinj : Function.Injective p := ((Module.End.isUnit_iff p).mp hu).1
      have h0 : p (b i1) = 0 := by simp [p, hi01.symm]
      have hbi1 : b i1 = 0 := hinj (h0.trans (map_zero p).symm)
      exact b.ne_zero i1 hbi1
    have h1p_not_unit : ¬ IsUnit ((1 : Module.End k V) - p) := by
      intro hu
      have hinj : Function.Injective ((1 : Module.End k V) - p) :=
        ((Module.End.isUnit_iff ((1 : Module.End k V) - p)).mp hu).1
      have h0 : ((1 : Module.End k V) - p) (b i0) = 0 := by simp [p]
      have hbi0 : b i0 = 0 := hinj (h0.trans (map_zero ((1 : Module.End k V) - p)).symm)
      exact b.ne_zero i0 hbi0
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self p with h | h
    · exact hp_not_unit h
    · exact h1p_not_unit h
  -- Since `E` is an idempotent of rank 1, `trace E = finrank k V = 1` and `rank(Eᵀ) = 1`.
  have htr : Matrix.trace E = 1 := by
    have hW : IsCompl V (LinearMap.ker E.mulVecLin) := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨hxV, hxK⟩
        have h1 : E.mulVec x = x := hE_on_V ⟨x, hxV⟩
        rw [← h1]
        exact LinearMap.mem_ker.mp hxK
      · rw [codisjoint_iff, Submodule.eq_top_iff']
        intro x
        rw [← add_sub_cancel (E.mulVec x) x]
        refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
        rw [LinearMap.mem_ker, map_sub]
        change E.mulVec x - E.mulVec (E.mulVec x) = 0
        rw [Matrix.mulVec_mulVec, hE.eq, sub_self]
    let eProd : (V × LinearMap.ker E.mulVecLin) ≃ₗ[k] (Fin d → k) :=
      Submodule.prodEquivOfIsCompl V (LinearMap.ker E.mulVecLin) hW
    let bV := Module.finBasis k V
    let bK := Module.finBasis k (LinearMap.ker E.mulVecLin)
    let b := (bV.prod bK).map eProd
    have htr_lin : LinearMap.trace k (Fin d → k) E.mulVecLin = Matrix.trace E := by
      rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin d)) E.mulVecLin]
      congr 1
      ext i j
      simp [Matrix.mulVec_single]
    rw [← htr_lin, LinearMap.trace_eq_matrix_trace k b E.mulVecLin]
    unfold Matrix.trace Matrix.diag
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin (Module.finrank k V),
        LinearMap.toMatrix b b E.mulVecLin (Sum.inl i) (Sum.inl i) = (Module.finrank k V : k) := by
      have hterm : ∀ i : Fin (Module.finrank k V),
          LinearMap.toMatrix b b E.mulVecLin (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        rw [LinearMap.toMatrix_apply]
        have hbi : E.mulVecLin (b (Sum.inl i)) = b (Sum.inl i) := by
          simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
            Function.comp_apply, LinearMap.inl_apply]
          change E.mulVec ((bV i).1 + 0) = (bV i).1 + 0
          rw [add_zero]
          exact hE_on_V (bV i)
        rw [hbi, Module.Basis.repr_self, Finsupp.single_eq_same]
      simp [hterm]
    have h2 : ∑ j : Fin (Module.finrank k (LinearMap.ker E.mulVecLin)),
        LinearMap.toMatrix b b E.mulVecLin (Sum.inr j) (Sum.inr j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [LinearMap.toMatrix_apply]
      have hbj : E.mulVecLin (b (Sum.inr j)) = 0 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.inr_apply]
        change E.mulVec (0 + (bK j).1) = 0
        rw [zero_add]
        exact LinearMap.mem_ker.mp (bK j).2
      rw [hbj, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [h1, h2, add_zero, hdimV, Nat.cast_one]
  -- And `finrank k (range Eᵀ.mulVecLin) = finrank k (range E.mulVecLin) = 1`.
  have hdim_row : Module.finrank k (LinearMap.range E.transpose.mulVecLin) = 1 := by
    have hrank_eq : Module.finrank k (LinearMap.range E.transpose.mulVecLin) =
        Module.finrank k (LinearMap.range E.mulVecLin) := by
      let b0 := Pi.basisFun k (Fin d)
      let eD : Module.Dual k (Fin d → k) ≃ₗ[k] (Fin d → k) := b0.dualBasis.equivFun
      have hcomm : eD.toLinearMap.comp E.mulVecLin.dualMap = E.transpose.mulVecLin.comp eD.toLinearMap := by
        ext φ i
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eD,
          Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr, LinearMap.dualMap_apply]
        have hcol : E.mulVecLin (b0 i) = ∑ j : Fin d, E j i • b0 j := by
          ext r
          simp [b0, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
        rw [hcol, map_sum]
        change ∑ j : Fin d, φ (E j i • b0 j) = ∑ j : Fin d, E.transpose i j * (b0.dualBasis.repr φ j)
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_eq_mul, Matrix.transpose_apply, Module.Basis.dualBasis_repr]
      have hrange : LinearMap.range E.transpose.mulVecLin =
          Submodule.map eD.toLinearMap (LinearMap.range E.mulVecLin.dualMap) := by
        ext y
        simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨E.mulVecLin.dualMap (eD.symm x), ⟨eD.symm x, rfl⟩, ?_⟩
          have h := LinearMap.congr_fun hcomm (eD.symm x)
          simpa using h
        · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
          refine ⟨eD φ, ?_⟩
          have h := LinearMap.congr_fun hcomm φ
          simpa using h.symm
      rw [hrange, LinearEquiv.finrank_map_eq]
      have hker : LinearMap.ker E.mulVecLin.dualMap = (LinearMap.range E.mulVecLin).dualAnnihilator := by
        ext φ
        simp [Submodule.mem_dualAnnihilator, LinearMap.mem_ker, LinearMap.dualMap_apply,
          LinearMap.ext_iff]
      have h3 := LinearMap.finrank_range_add_finrank_ker E.mulVecLin.dualMap
      have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range E.mulVecLin)
      rw [hker] at h3
      rw [Subspace.dual_finrank_eq] at h3
      omega
    rw [hrank_eq, hdimV]
  exact ⟨hdimV, hdim_row, htr⟩

end MatrixHelpers

section SplitDataDef

/-- Concrete split Wedderburn data for a split finite-dimensional `k`-algebra `Γ`:
a product decomposition `Γ ⧸ J(Γ) ≃ₐ[k] ∏_{i : Fin m} M_{d i}(k)` together with pairwise
orthogonal primitive idempotents `p : Fin m → Γ` whose images modulo `J(Γ)` lie purely in
block `i` and have rank 1 (and trace 1). -/
structure SplitData (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ] where
  /-- Number of simple modules (Wedderburn blocks). -/
  m : ℕ
  /-- Matrix degree of each block. -/
  d : Fin m → ℕ
  /-- Every block has positive degree. -/
  [hd : ∀ i, NeZero (d i)]
  /-- Split Wedderburn isomorphism `Γ ⧸ J(Γ) ≃ₐ[k] ∏_i M_{d i}(k)`. -/
  wed : (Γ ⧸ Ring.jacobson Γ) ≃ₐ[k] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) k
  /-- Representative primitive orthogonal idempotents `p_1, ..., p_m ∈ Γ`. -/
  p : Fin m → Γ
  p_idem : ∀ i, IsIdempotentElem (p i)
  p_ortho : ∀ i j, i ≠ j → p i * p j = 0
  p_block_ne : ∀ i j, i ≠ j → wed (Ideal.Quotient.mk (Ring.jacobson Γ) (p i)) j = 0
  p_rank_col : ∀ i, Module.finrank k
    (LinearMap.range (wed (Ideal.Quotient.mk (Ring.jacobson Γ) (p i)) i).mulVecLin) = 1
  p_rank_row : ∀ i, Module.finrank k
    (LinearMap.range (wed (Ideal.Quotient.mk (Ring.jacobson Γ) (p i)) i).transpose.mulVecLin) = 1
  p_trace : ∀ i, Matrix.trace (wed (Ideal.Quotient.mk (Ring.jacobson Γ) (p i)) i) = 1

attribute [instance] SplitData.hd

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Existence of `SplitData k Γ` for every split finite-dimensional `k`-algebra `Γ`. -/
theorem SplitData.ofIsSplitAlgebra [Module.Finite k Γ] (hsplit : IsSplitAlgebra k Γ) :
    Nonempty (SplitData k Γ) := by
  classical
  have : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  have : IsArtinianRing Γᵐᵒᵖ := IsArtinianRing.of_finite k Γᵐᵒᵖ
  have : IsSemiprimaryRing Γ := inferInstance
  have : IsSemiprimaryRing Γᵐᵒᵖ := inferInstance
  have : TauCeti.IsSemiperfectRing Γ := TauCeti.IsSemiperfectRing.of_finite k Γ
  -- Step 1: Split Wedderburn presentation of `Γᵐᵒᵖ ⧸ J(Γᵐᵒᵖ)`.
  have hfin_op : ∀ S : Ideal (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ),
      IsSimpleModule (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) S →
      Module.finrank k (Module.End (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) S) = 1 := by
    intro S hS
    have : IsSimpleModule (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) S := hS
    have : IsSimpleModule Γᵐᵒᵖ S :=
      (TauCeti.isSimpleModule_iff_of_isScalarTower_quotient (I := Ring.jacobson Γᵐᵒᵖ)).2 hS
    have : Nontrivial S := IsSimpleModule.nontrivial Γᵐᵒᵖ S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let φ : Γᵐᵒᵖ →ₗ[Γᵐᵒᵖ] S := LinearMap.toSpanSingleton Γᵐᵒᵖ S s
    have hsurj : Function.Surjective φ := IsSimpleModule.toSpanSingleton_surjective Γᵐᵒᵖ hs
    let I : Ideal Γᵐᵒᵖ := LinearMap.ker φ
    let eS : (Γᵐᵒᵖ ⧸ I) ≃ₗ[Γᵐᵒᵖ] S := φ.quotKerEquivOfSurjective hsurj
    have hI_max : I.IsMaximal := by
      rw [Ideal.isMaximal_def]
      refine ⟨?_, fun J hIJ => ?_⟩
      · intro htop
        have h1 : (1 : Γᵐᵒᵖ) ∈ I := htop ▸ trivial
        have h0 : φ 1 = 0 := LinearMap.mem_ker.mp h1
        exact hs (by simpa [φ] using h0)
      · have hne : Submodule.map φ J ≠ ⊥ := by
          intro hbot
          apply hIJ.ne
          refine le_antisymm hIJ.le fun x hx => ?_
          have h0 : φ x ∈ (⊥ : Submodule Γᵐᵒᵖ S) := hbot ▸ ⟨x, hx, rfl⟩
          exact LinearMap.mem_ker.mpr ((Submodule.mem_bot Γᵐᵒᵖ).mp h0)
        have htopS : Submodule.map φ J = ⊤ := (eq_bot_or_eq_top _).resolve_left hne
        rw [eq_top_iff]
        intro x _
        have hx : φ x ∈ Submodule.map φ J := htopS ▸ trivial
        obtain ⟨y, hyJ, hyx⟩ := hx
        have hdiff : x - y ∈ I := LinearMap.mem_ker.mpr (by rw [map_sub, hyx, sub_self])
        have : x = (x - y) + y := (sub_add_cancel x y).symm
        rw [this]
        exact J.add_mem (hIJ.le hdiff) hyJ
    have hbij := hsplit I hI_max
    have hdim1 : Module.finrank k (Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I)) = 1 := by
      let eAlg : k ≃ₗ[k] Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I) :=
        LinearEquiv.ofBijective (Algebra.linearMap k (Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I))) hbij
      rw [← eAlg.finrank_eq, Module.finrank_self]
    have hdimS : Module.finrank k (Module.End Γᵐᵒᵖ S) = 1 := by
      let eConj : Module.End Γᵐᵒᵖ (Γᵐᵒᵖ ⧸ I) ≃ₗ[k] Module.End Γᵐᵒᵖ S :=
        { toFun := fun f => (eS.toLinearMap.comp f).comp eS.symm.toLinearMap
          invFun := fun g => (eS.symm.toLinearMap.comp g).comp eS.toLinearMap
          left_inv := fun f => LinearMap.ext fun x => by simp
          right_inv := fun g => LinearMap.ext fun x => by simp
          map_add' := fun f g => LinearMap.ext fun x => by simp
          map_smul' := fun c f => LinearMap.ext fun x => by
            change eS (c • f (eS.symm x)) = c • eS (f (eS.symm x))
            rw [← algebraMap_smul Γᵐᵒᵖ c, ← algebraMap_smul Γᵐᵒᵖ c, map_smul] }
      rw [← eConj.finrank_eq, hdim1]
    let eRes : Module.End (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) S ≃ₗ[k] Module.End Γᵐᵒᵖ S :=
      { toFun := fun f => f.restrictScalars Γᵐᵒᵖ
        invFun := fun f =>
          { toFun := f
            map_add' := f.map_add'
            map_smul' := fun r x => by
              induction r using Quotient.inductionOn with
              | h a => exact f.map_smul' a x }
        left_inv := fun f => by ext x; rfl
        right_inv := fun f => by ext x; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eRes.finrank_eq, hdimS]
  obtain ⟨Pop⟩ := IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one
    k (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) hfin_op
  -- Step 2: Transfer to `Γ ⧸ J(Γ)` via opposite + transpose.
  let wed : (Γ ⧸ Ring.jacobson Γ) ≃ₐ[k] ∀ i : Fin Pop.blockCount,
      Matrix (Fin (Pop.degree i)) (Fin (Pop.degree i)) k :=
    ((AlgEquiv.opOp k (Γ ⧸ Ring.jacobson Γ)).trans
      (AlgEquiv.op (TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv Γ k).symm)).trans
      ((AlgEquiv.op Pop.equiv).trans
        ((AlgEquiv.piMulOpposite _ _).trans
          (AlgEquiv.piCongrRight fun i => matrixMulOppositeAlgEquiv (Pop.degree i))))
  -- Step 3: Take a complete orthogonal family of local idempotents in `Γ` and pick one per block.
  obtain ⟨N, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := Γ)
  let π : Γ →ₐ[k] ∀ i : Fin Pop.blockCount,
      Matrix (Fin (Pop.degree i)) (Fin (Pop.degree i)) k :=
    wed.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson Γ))
  have hisLocal_of_surj : ∀ {R S : Type u} [Ring R] [Ring S] [IsLocalRing R] [Nontrivial S]
      (f : R →+* S), Function.Surjective f → IsLocalRing S := fun f hf =>
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => by
      obtain ⟨x, rfl⟩ := hf y
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
      · exact Or.inl (hu.map f)
      · exact Or.inr (by simpa [map_sub, map_one] using hu.map f)
  have hπ_corner_local : ∀ a : Fin N, IsLocalRing ((he.idem a).map π.toRingHom).Corner := by
    intro a
    have hlocal_a : IsLocalRing (he.idem a).Corner := hloc a
    let f : (he.idem a).Corner →+* ((he.idem a).map π.toRingHom).Corner :=
      (he.idem a).cornerMap π.toNonUnitalRingHom
    have hf_surj : Function.Surjective f :=
      (he.idem a).cornerMap_surjective π.toNonUnitalRingHom
        (wed.surjective.comp (Ideal.Quotient.mkₐ_surjective k _))
    have hnt : Nontrivial ((he.idem a).map π.toRingHom).Corner := by
      have hne0 : π (e a) ≠ 0 := by
        intro h0
        have hJ : e a ∈ Ring.jacobson Γ := by
          have h1 : Ideal.Quotient.mk (Ring.jacobson Γ) (e a) = 0 :=
            wed.injective (h0.trans (map_zero wed).symm)
          exact Ideal.Quotient.eq_zero_iff_mem.mp h1
        have hunit : IsUnit (1 - e a) := by
          have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (x := e a)).mp hJ (-1)
          simpa [sub_eq_add_neg] using h1
        have hmul : (1 - e a) * e a = 0 := by rw [sub_mul, one_mul, (he.idem a).eq, sub_self]
        have he0 : e a = 0 := hunit.mul_right_eq_zero.mp hmul
        have htriv : Subsingleton (he.idem a).Corner := ⟨fun x y => by
          apply Subtype.ext
          have hx : e a * x.1 = x.1 := (he.idem a).mul_corner_val x
          have hy : e a * y.1 = y.1 := (he.idem a).mul_corner_val y
          rw [← hx, ← hy]
          set xv : Γ := x.1
          set yv : Γ := y.1
          rw [he0, zero_mul, zero_mul]⟩
        exact not_subsingleton (he.idem a).Corner htriv
      exact ⟨⟨π (e a), ⟨π (e a), by dsimp; rw [← map_mul, ← map_mul, (he.idem a).eq, (he.idem a).eq]⟩⟩, 0,
        fun h => hne0 (congrArg Subtype.val h)⟩
    exact hisLocal_of_surj f hf_surj
  -- For each `a : Fin N`, `π (e a)` is nonzero in a unique block `i`, and in that block its corner is local.
  have hunique_block : ∀ a : Fin N, ∃ i : Fin Pop.blockCount,
      (∀ j, j ≠ i → π (e a) j = 0) ∧
      IsLocalRing ((((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i))).Corner := by
    intro a
    have hloc_a := hπ_corner_local a
    have hproj_idem : ∀ i : Fin Pop.blockCount, IsIdempotentElem (π (e a) i) := fun i =>
      (he.idem a).map ((Pi.evalRingHom _ i).comp π.toRingHom)
    have hne_exists : ∃ i : Fin Pop.blockCount, π (e a) i ≠ 0 := by
      by_contra! hall
      have h0 : π (e a) = 0 := funext hall
      have htriv : Subsingleton ((he.idem a).map π.toRingHom).Corner := ⟨fun x y => by
        apply Subtype.ext
        have hx : π (e a) * x.1 = x.1 := ((he.idem a).map π.toRingHom).mul_corner_val x
        have hy : π (e a) * y.1 = y.1 := ((he.idem a).map π.toRingHom).mul_corner_val y
        rw [← hx, ← hy]
        set xv := x.1
        set yv := y.1
        rw [h0, zero_mul, zero_mul]⟩
      exact not_subsingleton _ htriv
    obtain ⟨i, hi⟩ := hne_exists
    refine ⟨i, fun j hji => ?_, ?_⟩
    · by_contra hj
      let idI : ((he.idem a).map π.toRingHom).Corner :=
        ⟨Pi.single i (π (e a) i), ⟨Pi.single i (π (e a) i), by
          dsimp
          ext r; by_cases hr : r = i
          · subst hr; simp [Pi.single_eq_same, (hproj_idem r).eq]
          · simp [Pi.single_eq_of_ne hr]⟩⟩
      have hidI_ne0 : idI ≠ 0 := fun h => hi (by
        have := congrFun (congrArg Subtype.val h) i
        simpa [idI] using this)
      have hidI_ne1 : idI ≠ 1 := fun h => hj (by
        have := congrFun (congrArg Subtype.val h) j
        simpa [idI, Pi.single_eq_of_ne hji] using this.symm)
      have hidI_idem : idI * idI = idI := by
        apply Subtype.ext; funext r
        change (idI.1 r) * (idI.1 r) = idI.1 r
        by_cases hr : r = i
        · subst hr; simp [idI, (hproj_idem r).eq]
        · simp [idI, Pi.single_eq_of_ne hr]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self idI with hu | hu
      · have : idI * (1 - idI) = 0 := by rw [mul_sub, mul_one, hidI_idem, sub_self]
        exact hidI_ne1 (sub_eq_zero.mp (hu.mul_right_eq_zero.mp this)).symm
      · have : (1 - idI) * idI = 0 := by rw [sub_mul, one_mul, hidI_idem, sub_self]
        exact hidI_ne0 (hu.mul_right_eq_zero.mp this)
    · let g : ((he.idem a).map π.toRingHom).Corner →+*
          (((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i)).Corner :=
        ((he.idem a).map π.toRingHom).cornerMap (Pi.evalRingHom _ i).toNonUnitalRingHom
      have hg_surj : Function.Surjective g :=
        ((he.idem a).map π.toRingHom).cornerMap_surjective (Pi.evalRingHom _ i).toNonUnitalRingHom
          (Function.surjective_eval i)
      have hnt : Nontrivial (((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i)).Corner :=
        ⟨⟨π (e a) i, ⟨π (e a) i, by dsimp; simp [(hproj_idem i).eq]⟩⟩, 0,
          fun h => hi (congrArg Subtype.val h)⟩
      exact hisLocal_of_surj g hg_surj
  -- Every block `i` contains at least one `e a`.
  have hexists_in_block : ∀ i : Fin Pop.blockCount, ∃ a : Fin N,
      (∀ j, j ≠ i → π (e a) j = 0) ∧
      IsLocalRing ((((he.idem a).map π.toRingHom).map (Pi.evalRingHom _ i))).Corner := by
    intro i
    by_contra! hnone
    have hall0 : ∀ a : Fin N, π (e a) i = 0 := by
      intro a
      obtain ⟨j, hj0, hjloc⟩ := hunique_block a
      by_cases hji : i = j
      · subst hji; exact False.elim (hnone a hj0 hjloc)
      · exact hj0 i hji
    have hsum : (∑ a : Fin N, π (e a)) i = 0 := by
      simp [Finset.sum_apply, hall0]
    have hsum1 : (∑ a : Fin N, π (e a)) i = 1 := by
      rw [← map_sum, he.complete, map_one]; rfl
    have h10 : (1 : Matrix (Fin (Pop.degree i)) (Fin (Pop.degree i)) k) = 0 :=
      hsum1.symm.trans hsum
    have h01 := congrFun (congrFun h10 ⟨0, NeZero.pos _⟩) ⟨0, NeZero.pos _⟩
    simp at h01
  choose idx hidx_zero hidx_loc using hexists_in_block
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    by_contra hne
    have h0 : π (e (idx j)) i = 0 := hidx_zero j i hne
    rw [← hij] at h0
    have hnt : Nontrivial ((((he.idem (idx i)).map π.toRingHom).map (Pi.evalRingHom _ i))).Corner :=
      inferInstance
    have htriv : Subsingleton ((((he.idem (idx i)).map π.toRingHom).map (Pi.evalRingHom _ i))).Corner :=
      ⟨fun x y => by
        apply Subtype.ext
        have hx := (((he.idem (idx i)).map π.toRingHom).map (Pi.evalRingHom _ i)).mul_corner_val x
        have hy := (((he.idem (idx i)).map π.toRingHom).map (Pi.evalRingHom _ i)).mul_corner_val y
        change π (e (idx i)) i * x.1 = x.1 at hx
        change π (e (idx i)) i * y.1 = y.1 at hy
        rw [← hx, ← hy, h0, zero_mul, zero_mul]⟩
    exact not_subsingleton _ htriv
  have hrank : ∀ i : Fin Pop.blockCount,
      Module.finrank k (LinearMap.range (π (e (idx i)) i).mulVecLin) = 1 ∧
      Module.finrank k (LinearMap.range (π (e (idx i)) i).transpose.mulVecLin) = 1 ∧
      Matrix.trace (π (e (idx i)) i) = 1 := fun i =>
    matrix_idempotent_rank_one_of_local_corner (π (e (idx i)) i)
      (((he.idem (idx i)).map π.toRingHom).map (Pi.evalRingHom _ i)) (hidx_loc i)
  exact ⟨{
    m := Pop.blockCount
    d := Pop.degree
    wed := wed
    p := fun i => e (idx i)
    p_idem := fun i => he.idem (idx i)
    p_ortho := fun i j hij => he.ortho (fun h => hij (hidx_inj h))
    p_block_ne := fun i j hij => hidx_zero i j hij.symm
    p_rank_col := fun i => (hrank i).1
    p_rank_row := fun i => (hrank i).2.1
    p_trace := fun i => (hrank i).2.2 }⟩

/-- Opposite `SplitData` for `Γᵐᵒᵖ`, preserving `m`, `d`, and mapping `p i ↦ op (p i)`. -/
noncomputable def SplitData.op (D : SplitData k Γ) : SplitData k Γᵐᵒᵖ :=
  let wedOp : (Γᵐᵒᵖ ⧸ Ring.jacobson Γᵐᵒᵖ) ≃ₐ[k] ∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) k :=
    (TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv Γ k).trans
      ((AlgEquiv.op D.wed).trans
        ((AlgEquiv.piMulOpposite _ _).trans
          (AlgEquiv.piCongrRight fun i => matrixMulOppositeAlgEquiv (D.d i))))
  have hwedOp : ∀ (x : Γ) (j : Fin D.m),
      wedOp (Ideal.Quotient.mk (Ring.jacobson Γᵐᵒᵖ) (MulOpposite.op x)) j =
        (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) x) j).transpose := fun x j => by
    simp only [wedOp, AlgEquiv.trans_apply, TauCeti.Ring.quotientJacobsonMulOppositeAlgEquiv_apply,
      TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk,
      AlgEquiv.piCongrRight_apply, matrixMulOppositeAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
    rfl
  { m := D.m
    d := D.d
    wed := wedOp
    p := fun i => MulOpposite.op (D.p i)
    p_idem := fun i => (D.p_idem i).op
    p_ortho := fun i j hij => by
      rw [← MulOpposite.op_mul, D.p_ortho j i hij.symm, MulOpposite.op_zero]
    p_block_ne := fun i j hij => by
      rw [hwedOp, D.p_block_ne i j hij, Matrix.transpose_zero]
    p_rank_col := fun i => by
      rw [hwedOp]
      exact D.p_rank_row i
    p_rank_row := fun i => by
      rw [hwedOp, Matrix.transpose_transpose]
      exact D.p_rank_col i
    p_trace := fun i => by
      rw [hwedOp, Matrix.trace_transpose]
      exact D.p_trace i }

end SplitDataDef

section SimpleModules

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- The `i`-th concrete simple right `Γ`-module `L i = (Fin (D.d i) → k)`, where `r ∈ Γ` acts on
the right by `v ↦ v ᵥ* D.wed (mk r) i`. -/
structure SplitSimpleRight (D : SplitData k Γ) (i : Fin D.m) where
  val : Fin (D.d i) → k

namespace SplitSimpleRight

variable {D : SplitData k Γ} {i : Fin D.m}

instance : AddCommGroup (SplitSimpleRight D i) :=
  (show SplitSimpleRight D i ≃ (Fin (D.d i) → k) from
    ⟨SplitSimpleRight.val, SplitSimpleRight.mk, fun _ => rfl, fun _ => rfl⟩).addCommGroup

instance : Module k (SplitSimpleRight D i) where
  smul c v := ⟨c • v.val⟩
  one_smul v := congrArg mk (one_smul k v.val)
  mul_smul c₁ c₂ v := congrArg mk (mul_smul c₁ c₂ v.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c v w := congrArg mk (smul_add c v.val w.val)
  add_smul c₁ c₂ v := congrArg mk (add_smul c₁ c₂ v.val)
  zero_smul v := congrArg mk (zero_smul k v.val)

noncomputable instance : Module Γᵐᵒᵖ (SplitSimpleRight D i) where
  smul r v := ⟨Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r.unop) i)⟩
  one_smul v := congrArg mk (by simp)
  mul_smul r s v := congrArg mk (by
    change Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ (s.unop * r.unop)) i) =
      Matrix.vecMul (Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ s.unop) i))
        (D.wed (Ideal.Quotient.mk _ r.unop) i)
    rw [map_mul, map_mul, Pi.mul_apply, Matrix.vecMul_vecMul])
  smul_zero r := congrArg mk (Matrix.zero_vecMul _)
  smul_add r v w := congrArg mk (Matrix.add_vecMul _ v.val w.val)
  add_smul r s v := congrArg mk (by
    change Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ (r.unop + s.unop)) i) =
      Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ r.unop) i) +
      Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ s.unop) i)
    rw [map_add, map_add, Pi.add_apply, Matrix.vecMul_add])
  zero_smul v := congrArg mk (by simp)

instance : IsScalarTower k Γᵐᵒᵖ (SplitSimpleRight D i) where
  smul_assoc c r v := congrArg mk (by
    change Matrix.vecMul v.val (D.wed (Ideal.Quotient.mkₐ k (Ring.jacobson Γ) (c • r).unop) i) =
      c • Matrix.vecMul v.val (D.wed (Ideal.Quotient.mkₐ k (Ring.jacobson Γ) r.unop) i)
    rw [MulOpposite.unop_smul, map_smul, map_smul, Pi.smul_apply, Matrix.vecMul_smul])

/-- `k`-linear equivalence identifying `SplitSimpleRight D i` with `Fin (D.d i) → k`. -/
def toFunEquiv (D : SplitData k Γ) (i : Fin D.m) :
    SplitSimpleRight D i ≃ₗ[k] (Fin (D.d i) → k) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite k (SplitSimpleRight D i) :=
  Module.Finite.equiv (toFunEquiv D i).symm

/-- `SplitSimpleRight D i` is a simple right `Γ`-module. -/
instance : IsSimpleModule Γᵐᵒᵖ (SplitSimpleRight D i) := by
  have hnt : Nontrivial (SplitSimpleRight D i) :=
    ⟨⟨⟨fun _ => (1 : k)⟩, 0, fun h => one_ne_zero (congrFun (congrArg val h) ⟨0, NeZero.pos (D.d i)⟩)⟩⟩
  have : Nontrivial (Submodule Γᵐᵒᵖ (SplitSimpleRight D i)) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_val : v.val ≠ 0 := fun h => hv0 (by cases v; exact congrArg mk h)
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_val
    intro w _
    let M : Matrix (Fin (D.d i)) (Fin (D.d i)) k :=
      Matrix.of fun r s => if r = r₀ then (v.val r₀)⁻¹ * w.val s else 0
    have hM : Matrix.vecMul v.val M = w.val := by
      ext s
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
      rw [Finset.sum_eq_single r₀]
      · simp [mul_inv_cancel_left₀ hr₀]
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    obtain ⟨γ, hγ⟩ := (D.wed.surjective.comp (Ideal.Quotient.mk_surjective)) (Pi.single i M)
    change D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) γ) = Pi.single i M at hγ
    have hw : MulOpposite.op γ • v = w := by
      cases w with | mk wv =>
      apply congrArg mk
      change Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) γ) i) = wv
      rw [hγ, Pi.single_eq_same, hM]
    rw [← hw]
    exact N.smul_mem (MulOpposite.op γ) hvN

/-- The Peirce piece `M · p j = LinearMap.range (v ↦ op (p j) • v)` of a right `Γ`-module `M`. -/
def rightPeirce {M : Type*} [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
    [IsScalarTower k Γᵐᵒᵖ M] (e : Γ) : Submodule k M :=
  LinearMap.range
    ({ toFun := fun v : M => MulOpposite.op e • v
       map_add' := fun x y => smul_add _ x y
       map_smul' := fun c x => by
         change MulOpposite.op e • (c • x) = c • (MulOpposite.op e • x)
         rw [← algebraMap_smul Γᵐᵒᵖ c x, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op e • x),
           smul_smul, smul_smul, Algebra.commutes] } : M →ₗ[k] M)

/-- `finrank k ((SplitSimpleRight D i) · p j) = if i = j then 1 else 0`. -/
theorem finrank_rightPeirce_simpleRight (D : SplitData k Γ) (i j : Fin D.m) :
    Module.finrank k (rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j)) =
      if i = j then 1 else 0 := by
  let E := D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p j)) i
  have hvec_eq : ∀ w : Fin (D.d i) → k, Matrix.vecMul w E = E.transpose.mulVec w := fun w => by
    ext s; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hmap : Submodule.map (toFunEquiv D i).toLinearMap
      (rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j)) =
      LinearMap.range E.transpose.mulVecLin := by
    ext v
    simp only [Submodule.mem_map, rightPeirce, LinearMap.mem_range, LinearMap.coe_mk,
      AddHom.coe_mk, toFunEquiv]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w.val, (hvec_eq w.val).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨Matrix.vecMul w E⟩, ⟨⟨w⟩, rfl⟩, hvec_eq w⟩
  rw [← LinearEquiv.finrank_map_eq (toFunEquiv D i), hmap]
  by_cases hij : i = j
  · subst hij
    simpa using D.p_rank_row i
  · have hE0 : E = 0 := D.p_block_ne j i (Ne.symm hij)
    simp [hij, hE0]

/-- Trace of right multiplication by `r : Γ` on `SplitSimpleRight D i` equals
`Matrix.trace (D.wed (mk r) i)`. -/
theorem trace_rightMul_simpleRight (D : SplitData k Γ) (i : Fin D.m) (r : Γ) :
    LinearMap.trace k (SplitSimpleRight D i)
      { toFun := fun v => MulOpposite.op r • v
        map_add' := smul_add _
        map_smul' := fun c v => by
          change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
          rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
            smul_smul, smul_smul, Algebra.commutes] } =
      Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) := by
  let e := toFunEquiv D i
  let A := D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i
  let mS : SplitSimpleRight D i →ₗ[k] SplitSimpleRight D i :=
    { toFun := fun v => MulOpposite.op r • v
      map_add' := smul_add _
      map_smul' := fun c v => by
        change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
        rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
          smul_smul, smul_smul, Algebra.commutes] }
  have hconj : LinearMap.trace k (SplitSimpleRight D i) mS =
      LinearMap.trace k (Fin (D.d i) → k) A.transpose.mulVecLin := by
    have hcomp : A.transpose.mulVecLin = (e.toLinearMap.comp mS).comp e.symm.toLinearMap := by
      apply LinearMap.ext; intro v; funext s
      change A.transpose.mulVec v s = Matrix.vecMul v A s
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hcomp]
    exact (LinearMap.trace_conj' mS e).symm
  change LinearMap.trace k (SplitSimpleRight D i) mS = Matrix.trace A
  rw [hconj, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (D.d i))) A.transpose.mulVecLin]
  have hmat : LinearMap.toMatrix (Pi.basisFun k (Fin (D.d i))) (Pi.basisFun k (Fin (D.d i)))
      A.transpose.mulVecLin = A.transpose := by
    ext r s
    simp
  rw [hmat, Matrix.trace_transpose]

end SplitSimpleRight

/-- Every simple right `Γ`-module is isomorphic to `SplitSimpleRight D i` for some `i : Fin D.m`. -/
theorem exists_iso_splitSimpleRight (D : SplitData k Γ)
    (S : Type*) [AddCommGroup S] [Module Γᵐᵒᵖ S] [IsSimpleModule Γᵐᵒᵖ S] :
    ∃ i : Fin D.m, Nonempty (S ≃ₗ[Γᵐᵒᵖ] SplitSimpleRight D i) := by
  have hnt : Nontrivial S := IsSimpleModule.nontrivial Γᵐᵒᵖ S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  -- `J(Γᵐᵒᵖ)` annihilates `S`.
  have hJ : ∀ r ∈ Ring.jacobson Γ, MulOpposite.op r • s = 0 := fun r hr => by
    have hop : MulOpposite.op r ∈ Ring.jacobson Γᵐᵒᵖ :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hr
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator Γᵐᵒᵖ S hop) s
  -- Pick `i` such that the identity matrix in block `i` does not annihilate `s`.
  have hex : ∃ i : Fin D.m, ∃ r : Γ,
      D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) = Pi.single i 1 ∧
      MulOpposite.op r • s ≠ 0 := by
    by_contra! hall
    have h1 : (1 : ∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) k) =
        ∑ i : Fin D.m, Pi.single i 1 := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro c _ hci; simp [Pi.single_eq_of_ne hci.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    choose γ hγ using fun i : Fin D.m =>
      (D.wed.surjective.comp Ideal.Quotient.mk_surjective) (Pi.single i (1 : Matrix (Fin (D.d i)) (Fin (D.d i)) k))
    have hγ' : ∀ i : Fin D.m, D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (γ i)) = Pi.single i 1 := hγ
    have hdiff : 1 - ∑ i : Fin D.m, γ i ∈ Ring.jacobson Γ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply D.wed.injective
      rw [map_sub, map_one, map_sum, map_sub, map_one, map_sum, map_zero, sub_eq_zero]
      simp_rw [hγ']
      exact h1
    have h0 := hJ _ hdiff
    rw [MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul, Finset.op_sum,
      Finset.sum_smul] at h0
    have hsum0 : ∑ i : Fin D.m, MulOpposite.op (γ i) • s = 0 :=
      Finset.sum_eq_zero fun i _ => hall i (γ i) (hγ' i)
    rw [hsum0, sub_zero] at h0
    exact hs h0
  obtain ⟨i, r₁, hr₁, hs₁⟩ := hex
  choose u hu using fun (a b : Fin (D.d i)) =>
    (D.wed.surjective.comp Ideal.Quotient.mk_surjective)
      (Pi.single i (Matrix.single a b (1 : k)))
  have hu' : ∀ a b : Fin (D.d i),
      D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (u a b)) = Pi.single i (Matrix.single a b (1 : k)) := hu
  have hex_unit : ∃ a b : Fin (D.d i), MulOpposite.op (u a b) • s ≠ 0 := by
    by_contra! hall
    have h1 : r₁ - ∑ a : Fin (D.d i), u a a ∈ Ring.jacobson Γ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply D.wed.injective
      rw [map_sub, map_sum, map_sub, map_sum, map_zero, sub_eq_zero, hr₁]
      simp_rw [hu']
      ext j r c
      simp only [Finset.sum_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same, Matrix.one_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
        by_cases hrc : r = c
        · subst hrc
          symm
          rw [Finset.sum_eq_single r] <;> simp
        · simp only [hrc, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero; intro a _
          split_ifs with h
          · exact False.elim (hrc (h.1.symm.trans h.2))
          · rfl
      · simp [Pi.single_eq_of_ne hji]
    have h0 := hJ _ h1
    rw [MulOpposite.op_sub, sub_smul, Finset.op_sum, Finset.sum_smul] at h0
    have hsum0 : ∑ a : Fin (D.d i), MulOpposite.op (u a a) • s = 0 :=
      Finset.sum_eq_zero fun a _ => hall a a
    rw [hsum0, sub_zero] at h0
    exact hs₁ h0
  obtain ⟨a₀, b₀, hab₀⟩ := hex_unit
  let φ : SplitSimpleRight D i →ₗ[Γᵐᵒᵖ] S :=
    { toFun := fun v => ∑ b : Fin (D.d i),
        MulOpposite.op (algebraMap k Γ (v.val b) * u a₀ b) • s
      map_add' := fun v w => by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        change MulOpposite.op (algebraMap k Γ (v.val b + w.val b) * u a₀ b) • s = _
        rw [map_add, add_mul, MulOpposite.op_add, add_smul]
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        have hstep : ∀ b : Fin (D.d i),
            u a₀ b * r.unop -
              ∑ c : Fin (D.d i),
                algebraMap k Γ (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r.unop) i b c) * u a₀ c ∈
              Ring.jacobson Γ := by
          intro b
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          apply D.wed.injective
          rw [map_sub, map_mul, map_sum, map_sub, map_mul, map_sum, map_zero, sub_eq_zero]
          ext j x y
          simp only [Pi.mul_apply, Finset.sum_apply, map_mul]
          have hmk_alg : ∀ α : k, D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (algebraMap k Γ α)) =
              algebraMap k _ α := fun α => by
            rw [Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes]
          simp_rw [hmk_alg, hu']
          by_cases hji : j = i
          · subst hji
            simp only [Pi.single_eq_same, Matrix.sum_apply, Matrix.mul_apply, Matrix.single,
              Matrix.of_apply, Algebra.algebraMap_eq_smul_one]
            by_cases hxa : x = a₀
            · subst hxa
              rw [Finset.sum_eq_single b]
              · simp only [true_and, ↓reduceIte, one_mul]
                symm
                rw [Finset.sum_eq_single y]
                · rw [Finset.sum_eq_single x] <;> simp
                · intro c _ hcy
                  apply Finset.sum_eq_zero; intro t _
                  split_ifs <;> simp_all
                · intro hy; exact absurd (Finset.mem_univ y) hy
              · intro t _ htb; simp [htb.symm]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · rw [Finset.sum_eq_zero (fun t _ => by simp [Ne.symm hxa])]
              symm
              apply Finset.sum_eq_zero; intro c _
              apply Finset.sum_eq_zero; intro t _
              by_cases hxt : x = t
              · subst hxt; simp [Ne.symm hxa]
              · simp [hxt]
          · simp [Pi.single_eq_of_ne hji]
        change ∑ c : Fin (D.d i),
              MulOpposite.op (algebraMap k Γ (Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ r.unop) i) c) * u a₀ c) • s = _
        calc ∑ c : Fin (D.d i),
              MulOpposite.op (algebraMap k Γ (Matrix.vecMul v.val (D.wed (Ideal.Quotient.mk _ r.unop) i) c) * u a₀ c) • s
            = ∑ b : Fin (D.d i),
              MulOpposite.op (algebraMap k Γ (v.val b) *
                (∑ c : Fin (D.d i),
                  algebraMap k Γ (D.wed (Ideal.Quotient.mk _ r.unop) i b c) * u a₀ c)) • s := by
                simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul,
                  Finset.mul_sum, Finset.op_sum, Finset.sum_smul, mul_assoc]
                rw [Finset.sum_comm]
          _ = ∑ b : Fin (D.d i), MulOpposite.op (algebraMap k Γ (v.val b) * (u a₀ b * r.unop)) • s := by
                apply Finset.sum_congr rfl; intro b _
                have hdiff := hJ _ (Ideal.mul_mem_left _ (algebraMap k Γ (v.val b)) (hstep b))
                rw [mul_sub, MulOpposite.op_sub, sub_smul, sub_eq_zero] at hdiff
                exact hdiff.symm
          _ = ∑ b : Fin (D.d i), r • (MulOpposite.op (algebraMap k Γ (v.val b) * u a₀ b) • s) := by
                apply Finset.sum_congr rfl; intro b _
                rw [smul_smul, ← MulOpposite.op_unop r, ← MulOpposite.op_mul, mul_assoc,
                  MulOpposite.unop_op] }
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 ⟨Pi.single b₀ 1⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
    rw [Finset.sum_eq_single b₀] at hval
    · simp only [Pi.single_eq_same, map_one, one_mul] at hval
      exact hab₀ hval
    · intro b _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hbij : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      exact (eq_bot_or_eq_top (LinearMap.ker φ)).resolve_right fun htop =>
        hφ_ne (LinearMap.ker_eq_top.mp htop)
    · rw [← LinearMap.range_eq_top]
      exact (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot =>
        hφ_ne (LinearMap.range_eq_bot.mp hbot)
  exact ⟨i, ⟨(LinearEquiv.ofBijective φ hbij).symm⟩⟩

/-- Every finite-dimensional right `Γ`-module `M` has right-multiplication trace given by
`∑ i, (finrank k (M · p i) : k) * Matrix.trace (D.wed (mk r) i)`. -/
theorem trace_rightMul_eq_sum_finrank_rightPeirce (D : SplitData k Γ)
    (M : Type w) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M] (r : Γ) :
    LinearMap.trace k M
      { toFun := fun v => MulOpposite.op r • v
        map_add' := smul_add _
        map_smul' := fun c v => by
          change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
          rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
            smul_smul, smul_smul, Algebra.commutes] } =
      ∑ i : Fin D.m,
        (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) : k) *
          Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) := by
  suffices ∀ n : ℕ, ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
      [IsScalarTower k Γᵐᵒᵖ M] [Module.Finite k M], Module.finrank k M = n →
      LinearMap.trace k M
        { toFun := fun v => MulOpposite.op r • v
          map_add' := smul_add _
          map_smul' := fun c v => by
            change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
            rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
              smul_smul, smul_smul, Algebra.commutes] } =
        ∑ i : Fin D.m,
          (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) : k) *
            Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) by
    exact this (Module.finrank k M) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hdim
    let mR : M →ₗ[k] M :=
      { toFun := fun v => MulOpposite.op r • v
        map_add' := smul_add _
        map_smul' := fun c v => by
          change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
          rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
            smul_smul, smul_smul, Algebra.commutes] }
    change LinearMap.trace k M mR = _
    by_cases hn : n = 0
    · subst hn
      have : Subsingleton M := Module.finrank_zero_iff.mp hdim
      have hL : LinearMap.trace k M mR = 0 := by
        rw [LinearMap.trace_eq_matrix_trace k (Module.finBasisOfFinrankEq k M hdim) mR]
        simp [Matrix.trace]
      have hR : ∀ i : Fin D.m,
          Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) = 0 :=
        fun _ => Module.finrank_zero_of_subsingleton
      simp [hL, hR]
    · -- Pick a nonzero `Γᵐᵒᵖ`-submodule `S ≤ M` of minimal `finrank k`; it is simple.
      have hnt : Nontrivial M := (Module.finrank_pos_iff (R := k)).mp (by omega)
      have hex_nonempty : (Set.range fun S : { S : Submodule Γᵐᵒᵖ M // S ≠ ⊥ } =>
          Module.finrank k S.1).Nonempty :=
        ⟨Module.finrank k (⊤ : Submodule Γᵐᵒᵖ M), ⟨⟨⊤, top_ne_bot⟩, rfl⟩⟩
      let dmin := WellFounded.min (wellFounded_lt) _ hex_nonempty
      have hdmin_mem : dmin ∈ Set.range (fun S : { S : Submodule Γᵐᵒᵖ M // S ≠ ⊥ } =>
          Module.finrank k S.1) := WellFounded.min_mem _ _ _
      obtain ⟨⟨S, hS_ne⟩, hS_dim⟩ := hdmin_mem
      have hS_simple : IsSimpleModule Γᵐᵒᵖ S := by
        have hSnt : Nontrivial S := by
          obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
          exact ⟨⟨⟨x, hx⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        have : Nontrivial (Submodule Γᵐᵒᵖ S) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
        rw [isSimpleModule_iff]
        refine ⟨fun T => ?_⟩
        by_cases hT : T = ⊥
        · exact Or.inl hT
        · right
          let T' : Submodule Γᵐᵒᵖ M := T.map S.subtype
          have hT'_ne : T' ≠ ⊥ := by
            intro hbot
            apply hT
            rw [Submodule.eq_bot_iff]
            intro x hx
            have hmem : (x : M) ∈ T' := ⟨x, hx, rfl⟩
            rw [hbot, Submodule.mem_bot] at hmem
            exact Subtype.ext hmem
          have hle_dim : dmin ≤ Module.finrank k T' :=
            not_lt.mp (WellFounded.not_lt_min wellFounded_lt
              (Set.range fun S : { S : Submodule Γᵐᵒᵖ M // S ≠ ⊥ } => Module.finrank k S.1)
              (⟨⟨T', hT'_ne⟩, rfl⟩))
          have hT_eq : Module.finrank k T = Module.finrank k T' := by
            have h1 := (LinearEquiv.ofInjective
              ((S.subtype.restrictScalars k).comp (T.subtype.restrictScalars k))
              (Subtype.val_injective.comp Subtype.val_injective)).finrank_eq
            have hrange : LinearMap.range ((S.subtype.restrictScalars k).comp (T.subtype.restrictScalars k)) =
                T'.restrictScalars k := by
              ext x; simp [T']
            rw [hrange] at h1
            exact h1
          have : Module.Finite k S :=
            Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
          have hS_dim' : Module.finrank k S = dmin := hS_dim
          have hge : Module.finrank k S ≤ Module.finrank k T := by omega
          have hle : Module.finrank k T ≤ Module.finrank k S :=
            Submodule.finrank_le (T.restrictScalars k)
          have heq_k : T.restrictScalars k = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              have : Module.finrank k (T.restrictScalars k) = Module.finrank k S := by
                change Module.finrank k T = Module.finrank k S; omega
              exact this)
          rw [eq_top_iff]
          intro x _
          change x ∈ T.restrictScalars k
          rw [heq_k]
          trivial
      -- `S ≃ₗ[Γᵐᵒᵖ] SplitSimpleRight D i₀` for some `i₀`, hence also `≃ₗ[k]`.
      obtain ⟨i₀, ⟨eS⟩⟩ := exists_iso_splitSimpleRight D S
      have heS_k : ∀ (c : k) (x : S), eS (c • x) = c • eS x := fun c x => by
        rw [← algebraMap_smul Γᵐᵒᵖ c x, ← algebraMap_smul Γᵐᵒᵖ c (eS x), map_smul]
      let eSkS : S ≃ₗ[k] SplitSimpleRight D i₀ :=
        { toFun := eS
          invFun := eS.symm
          left_inv := eS.left_inv
          right_inv := eS.right_inv
          map_add' := eS.map_add'
          map_smul' := heS_k }
      let eSk : S.restrictScalars k ≃ₗ[k] SplitSimpleRight D i₀ :=
        { toFun := fun x => eS ⟨x.1, x.2⟩
          invFun := fun y => ⟨(eS.symm y).1, (eS.symm y).2⟩
          left_inv := fun x => Subtype.ext (congrArg Subtype.val (eS.left_inv ⟨x.1, x.2⟩))
          right_inv := fun y => eS.right_inv y
          map_add' := fun x y => eS.map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
          map_smul' := fun c x => heS_k c ⟨x.1, x.2⟩ }
      have hSk_inv : ∀ x ∈ S.restrictScalars k, mR x ∈ S.restrictScalars k :=
        fun x hx => S.smul_mem (MulOpposite.op r) hx
      have htr_add : LinearMap.trace k M mR =
          LinearMap.trace k (S.restrictScalars k) (mR.restrict hSk_inv) +
          LinearMap.trace k (M ⧸ S.restrictScalars k)
            ((S.restrictScalars k).mapQ (S.restrictScalars k) mR
              (fun x hx => Submodule.mem_comap.mpr (hSk_inv x hx))) := by
        obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (S.restrictScalars k)
        let eProd := Submodule.prodEquivOfIsCompl (S.restrictScalars k) W' hW'
        have heProd_apply : ∀ x y, eProd (x, y) = (x : M) + (y : M) := fun _ _ => rfl
        let b1 := Module.finBasis k (S.restrictScalars k)
        let b2 := Module.finBasis k W'
        let b := (b1.prod b2).map eProd
        let eQ : W' ≃ₗ[k] (M ⧸ S.restrictScalars k) :=
          LinearEquiv.ofBijective ((S.restrictScalars k).mkQ.comp W'.subtype)
            ⟨by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro x hx
              have hbot : (x : M) ∈ S.restrictScalars k ⊓ W' :=
                ⟨(Submodule.Quotient.mk_eq_zero _).mp hx, x.2⟩
              rw [hW'.inf_eq_bot] at hbot
              exact Subtype.ext hbot,
             by
              intro q
              induction q using Submodule.Quotient.induction_on with | H v =>
              have hv : v ∈ S.restrictScalars k ⊔ W' := by rw [hW'.sup_eq_top]; trivial
              obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
              exact ⟨⟨w', hw'⟩, by simp [hw]⟩⟩
        rw [LinearMap.trace_eq_matrix_trace k b mR,
          LinearMap.trace_eq_matrix_trace k b1 (mR.restrict hSk_inv),
          LinearMap.trace_eq_matrix_trace k (b2.map eQ)]
        unfold Matrix.trace Matrix.diag
        rw [Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl; intro i _
          rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
          have hbi : b (Sum.inl i) = (b1 i : M) := by
            simp [b, heProd_apply]
          have hrepr : eProd.symm (mR (b1 i : M)) = (mR.restrict hSk_inv (b1 i), 0) := by
            apply eProd.injective
            rw [eProd.apply_symm_apply, heProd_apply]
            simp
          rw [hbi]
          simp [b, Module.Basis.map_repr, hrepr]
        · apply Finset.sum_congr rfl; intro j _
          rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
          have hbj : b (Sum.inr j) = (b2 j : M) := by
            simp [b, heProd_apply]
          have hsnd : (eProd.symm (mR (b2 j : M))).2 =
              eQ.symm (((S.restrictScalars k).mapQ (S.restrictScalars k) mR
                (fun x hx => Submodule.mem_comap.mpr (hSk_inv x hx))) (eQ (b2 j))) := by
            apply eQ.injective
            rw [eQ.apply_symm_apply]
            have hv := congrArg (S.restrictScalars k).mkQ (eProd.apply_symm_apply (mR (b2 j : M)))
            rw [heProd_apply, map_add, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero _).mpr (eProd.symm (mR (b2 j : M))).1.2, zero_add] at hv
            exact hv
          rw [hbj]
          simp [b, Module.Basis.map_repr, hsnd]
      -- Trace on `S`:
      have htr_S : LinearMap.trace k (S.restrictScalars k) (mR.restrict hSk_inv) =
          Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i₀) := by
        rw [← SplitSimpleRight.trace_rightMul_simpleRight D i₀ r]
        let mS : SplitSimpleRight D i₀ →ₗ[k] SplitSimpleRight D i₀ :=
          { toFun := fun v => MulOpposite.op r • v
            map_add' := smul_add _
            map_smul' := fun c v => by
              change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
              rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
                smul_smul, smul_smul, Algebra.commutes] }
        have hconj : mS = (eSk.toLinearMap.comp (mR.restrict hSk_inv)).comp eSk.symm.toLinearMap := by
          ext v
          change MulOpposite.op r • v = eS (MulOpposite.op r • eS.symm v)
          rw [map_smul, eS.apply_symm_apply]
        change LinearMap.trace k (S.restrictScalars k) (mR.restrict hSk_inv) =
          LinearMap.trace k (SplitSimpleRight D i₀) mS
        rw [hconj]
        exact (LinearMap.trace_conj' (mR.restrict hSk_inv) eSk).symm
      -- Trace on `M ⧸ S` by induction:
      have hS_pos : 0 < Module.finrank k (S.restrictScalars k) := by
        obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
        have : Nontrivial (S.restrictScalars k) :=
          ⟨⟨⟨x, hx⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos (R := k)
      have hdim_sum : Module.finrank k (M ⧸ S.restrictScalars k) +
          Module.finrank k (S.restrictScalars k) = n := by
        rw [← hdim]
        exact Submodule.finrank_quotient_add_finrank (S.restrictScalars k)
      let eQuot : (M ⧸ S) ≃ₗ[k] (M ⧸ S.restrictScalars k) :=
        LinearEquiv.ofLinearMap
          (Submodule.liftQ (S.restrictScalars k) (S.restrictScalars k).mkQ
            (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr hx))
          (Submodule.liftQ (S.restrictScalars k) ((S.mkQ).restrictScalars k)
            (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr hx))
          (by apply LinearMap.ext; intro x; induction x using Submodule.Quotient.induction_on with | H m => rfl)
          (by apply LinearMap.ext; intro x; induction x using Submodule.Quotient.induction_on with | H m => rfl)
      have hQ_lt : Module.finrank k (M ⧸ S) < n := by
        have heq : Module.finrank k (M ⧸ S) = Module.finrank k (M ⧸ S.restrictScalars k) :=
          eQuot.finrank_eq
        omega
      let mQ : (M ⧸ S) →ₗ[k] (M ⧸ S) :=
        { toFun := fun v => MulOpposite.op r • v
          map_add' := smul_add _
          map_smul' := fun c v => by
            change MulOpposite.op r • (c • v) = c • (MulOpposite.op r • v)
            rw [← algebraMap_smul Γᵐᵒᵖ c v, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op r • v),
              smul_smul, smul_smul, Algebra.commutes] }
      have htr_Q : LinearMap.trace k (M ⧸ S.restrictScalars k)
          ((S.restrictScalars k).mapQ (S.restrictScalars k) mR
            (fun x hx => Submodule.mem_comap.mpr (hSk_inv x hx))) =
          ∑ i : Fin D.m,
            (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M ⧸ S) (D.p i)) : k) *
              Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) := by
        rw [← ih (Module.finrank k (M ⧸ S)) hQ_lt (M ⧸ S) rfl]
        have hconj : ((S.restrictScalars k).mapQ (S.restrictScalars k) mR
            (fun x hx => Submodule.mem_comap.mpr (hSk_inv x hx))) =
            (eQuot.toLinearMap.comp mQ).comp eQuot.symm.toLinearMap := by
          ext v; rfl
        rw [hconj]
        exact LinearMap.trace_conj' mQ eQuot
      -- Additivity of `finrank k (rightPeirce (D.p i))` on `0 → S → M → M ⧸ S → 0`:
      have hpeirce_add : ∀ i : Fin D.m,
          Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) =
          Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := S) (D.p i)) +
          Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M ⧸ S) (D.p i)) := by
        intro i
        let q : SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i) →ₗ[k]
            SplitSimpleRight.rightPeirce (k := k) (M := M ⧸ S) (D.p i) :=
          { toFun := fun ⟨x, hx⟩ => ⟨Submodule.Quotient.mk x, by
              obtain ⟨y, rfl⟩ := hx
              exact ⟨Submodule.Quotient.mk y, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hq_surj : Function.Surjective q := by
          rintro ⟨_, ⟨y, rfl⟩⟩
          induction y using Submodule.Quotient.induction_on with | H m =>
          exact ⟨⟨MulOpposite.op (D.p i) • m, ⟨m, rfl⟩⟩, rfl⟩
        let ι : SplitSimpleRight.rightPeirce (k := k) (M := S) (D.p i) →ₗ[k]
            LinearMap.ker q :=
          { toFun := fun ⟨⟨x, hxS⟩, hxP⟩ => ⟨⟨x, by
              obtain ⟨⟨y, hyS⟩, hy⟩ := hxP
              exact ⟨y, congrArg Subtype.val hy⟩⟩, by
              rw [LinearMap.mem_ker]
              apply Subtype.ext
              exact (Submodule.Quotient.mk_eq_zero S).mpr hxS⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hι_bij : Function.Bijective ι := by
          constructor
          · intro a b hab
            apply Subtype.ext; apply Subtype.ext
            exact congrArg (fun z => z.1.1) hab
          · rintro ⟨⟨x, ⟨y, rfl⟩⟩, hker⟩
            have hxS : MulOpposite.op (D.p i) • y ∈ S :=
              (Submodule.Quotient.mk_eq_zero S).mp (congrArg Subtype.val hker)
            refine ⟨⟨⟨MulOpposite.op (D.p i) • y, hxS⟩,
              ⟨⟨MulOpposite.op (D.p i) • y, hxS⟩, Subtype.ext ?_⟩⟩, rfl⟩
            change MulOpposite.op (D.p i) • (MulOpposite.op (D.p i) • y) = MulOpposite.op (D.p i) • y
            rw [smul_smul, ← MulOpposite.op_mul, (D.p_idem i).eq]
        have h1 := LinearMap.finrank_range_add_finrank_ker q
        rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top] at h1
        rw [(LinearEquiv.ofBijective ι hι_bij).finrank_eq]
        omega
      have hpeirce_S : ∀ i : Fin D.m,
          Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := S) (D.p i)) =
            if i₀ = i then 1 else 0 := by
        intro i
        rw [← SplitSimpleRight.finrank_rightPeirce_simpleRight D i₀ i]
        have hmap : Submodule.map eSkS.toLinearMap
            (SplitSimpleRight.rightPeirce (k := k) (M := S) (D.p i)) =
            SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i₀) (D.p i) := by
          ext v
          simp only [Submodule.mem_map, SplitSimpleRight.rightPeirce, LinearMap.mem_range,
            LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
            exact ⟨eSkS w, (eS.map_smul (MulOpposite.op (D.p i)) w).symm⟩
          · rintro ⟨w, rfl⟩
            exact ⟨MulOpposite.op (D.p i) • eSkS.symm w, ⟨eSkS.symm w, rfl⟩, by
              change eS (MulOpposite.op (D.p i) • eS.symm w) = _
              rw [map_smul, eS.apply_symm_apply]⟩
        rw [← hmap, LinearEquiv.finrank_map_eq]
      rw [htr_add, htr_S, htr_Q]
      simp_rw [hpeirce_add, hpeirce_S, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i₀) h

end SimpleModules

end ExactCategoriesProjectiveInjective.Bimodule
