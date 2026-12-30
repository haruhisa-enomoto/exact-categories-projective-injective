module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import ExactCategoriesProjectiveInjective.Bimodule.BalancedTensor
public import ExactCategoriesProjectiveInjective.Bimodule.SplitAlgebra
public import ExactCategoriesProjectiveInjective.Statement
public import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.RingTheory.Idempotents.Semiperfect
public import TauCeti.RingTheory.KrullSchmidt.Existence
public import TauCeti.RingTheory.KrullSchmidt.Uniqueness

/-!
# Projective Grothendieck groups, bimodule trace matrices, and stable invariance

Over a split finite-dimensional `k`-algebra `Γ` with split Wedderburn data `D : SplitData k Γ`,
this file develops:

1. A Krull–Schmidt summand decomposition theorem (`exists_iso_pi_of_direct_summand_of_iSupIndep`)
   for direct summands of finite-length modules decomposed into indecomposable submodules.
2. Explicit isomorphisms `PropSplitK0 (isLeftProj Γ) ≃+ (Fin D.m → ℤ)` and
   `PropSplitK0 (isRightProj Γ) ≃+ (Fin D.m → ℤ)` via the pairing with the simple modules
   `SplitSimpleRight D i` and `SplitSimpleRight D.op i`.
3. The integer transition matrices `leftMatrix D B` and `rightMatrix D B` of a biprojective
   `Γ`-bimodule `B`, together with the induced endomorphisms on `PropSplitK0 (isLeftProj Γ)` and
   `PropSplitK0 (isRightProj Γ)`, matching traces (`trace_leftProjEnd`, `trace_rightProjEnd`),
   multiplicativity under `BalancedTensor`, equality `tr(leftMatrix D P) = tr(rightMatrix D P)`
   for every projective `Γ`-bimodule `P`, and **stable invariance** of
   `tr(leftMatrix D B) - tr(rightMatrix D B)` under `IsStablyIso k Γ`.
-/

@[expose] public section

open scoped TensorProduct DirectSum
open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u w

/-! ### 1. Krull–Schmidt summand decomposition -/

section KrullSchmidtSummand

variable {A : Type u} [Ring A]

/-- If a finite-length `A`-module `M` is an internal direct sum `⨁_{i : ι} P i` of indecomposable
submodules, then every direct summand `N` of `M` is isomorphic to a finite product `∀ j, P (f j)`. -/
theorem exists_iso_pi_of_direct_summand_of_iSupIndep
    {M : Type u} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    {ι : Type*} [Fintype ι] {P : ι → Submodule A M}
    (hP : iSupIndep P) (hPt : ⨆ i, P i = ⊤) (hPind : ∀ i, TauCeti.IsIndecomposableModule A (P i))
    {N : Type u} [AddCommGroup N] [Module A N]
    (s : N →ₗ[A] M) (r : M →ₗ[A] N) (hrs : r.comp s = LinearMap.id) :
    ∃ (n : ℕ) (f : Fin n → ι), Nonempty (N ≃ₗ[A] ∀ j : Fin n, P (f j)) := by
  classical
  let R := LinearMap.range s
  let K := LinearMap.ker r
  have hRK : IsCompl R K := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro _ ⟨⟨x, rfl⟩, hxK⟩
      have hx : r (s x) = x := LinearMap.congr_fun hrs x
      rw [LinearMap.mem_ker.mp hxK] at hx
      rw [← hx, map_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [← add_sub_cancel (s (r x)) x]
      refine Submodule.add_mem_sup ⟨r x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hx : r (s (r x)) = r x := LinearMap.congr_fun hrs (r x)
      rw [hx, sub_self]
  obtain ⟨sR, hsR_ind, hsR_indep, hsR_sup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc R
      (Submodule.acc_isProperDirectSummand_of_isArtinian R)
  obtain ⟨sK, hsK_ind, hsK_indep, hsK_sup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc K
      (Submodule.acc_isProperDirectSummand_of_isArtinian K)
  let Q : sR ⊕ sK → Submodule A M := Sum.elim (fun x => x.1) (fun y => y.1)
  have hQ_ind : ∀ q, TauCeti.IsIndecomposableModule A (Q q) := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact hsR_ind x hx
    · exact hsK_ind y hy
  have hQ_top : ⨆ q, Q q = ⊤ := by
    rw [iSup_sum]
    have h1 : (⨆ x : sR, (x : Submodule A M)) = R := by
      rw [← hsR_sup, Finset.sup_eq_iSup, iSup_subtype]; rfl
    have h2 : (⨆ y : sK, (y : Submodule A M)) = K := by
      rw [← hsK_sup, Finset.sup_eq_iSup, iSup_subtype]; rfl
    change (⨆ x : sR, (x : Submodule A M)) ⊔ (⨆ y : sK, (y : Submodule A M)) = ⊤
    rw [h1, h2, hRK.sup_eq_top]
  have hQ_indep : iSupIndep Q := by
    rw [iSupIndep_def]
    intro q
    cases q with
    | inl x =>
      have hsub : (⨆ (q' : sR ⊕ sK) (_ : q' ≠ Sum.inl x), Q q') ≤
          (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) ⊔ K := by
        refine iSup_le fun q' => iSup_le fun hq' => ?_
        cases q' with
        | inl x' =>
          have hne : x' ≠ x := fun h => hq' (congrArg Sum.inl h)
          exact le_trans (le_iSup₂ (f := fun (y : sR) (_ : y ≠ x) => (y : Submodule A M)) x' hne)
            le_sup_left
        | inr y' =>
          have hyK : (y' : Submodule A M) ≤ K := by
            rw [← hsK_sup]; exact Finset.le_sup (f := id) y'.2
          exact le_trans hyK le_sup_right
      refine Disjoint.mono_right hsub ?_
      have hxR : (x : Submodule A M) ≤ R := by
        rw [← hsR_sup]; exact Finset.le_sup (f := id) x.2
      have hrestR : (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) ≤ R := by
        refine iSup_le fun x' => iSup_le fun _ => ?_
        rw [← hsR_sup]; exact Finset.le_sup (f := id) x'.2
      have hd1 : Disjoint (x : Submodule A M) (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) := by
        have h := (Finset.supIndep_iff_disjoint_erase.mp hsR_indep) x.1 x.2
        refine Disjoint.mono_right ?_ h
        refine iSup_le fun x' => iSup_le fun hne => ?_
        have hmem : x'.1 ∈ sR.erase x.1 := Finset.mem_erase.mpr ⟨fun heq => hne (Subtype.ext heq), x'.2⟩
        exact Finset.le_sup (f := id) hmem
      -- Use modularity: if `z ∈ x ∩ (rest + K)`, write `z = a + b`, then `z - a = b ∈ R ∩ K = 0`.
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro z ⟨hzx, hzsup⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hzsup
      have hbR : b ∈ R := by
        have h1 : a + b ∈ R := hxR hzx
        have h2 : a ∈ R := hrestR ha
        have h3 : (a + b) - a ∈ R := R.sub_mem h1 h2
        simpa using h3
      have hb0 : b = 0 := by
        have hbot : b ∈ R ⊓ K := ⟨hbR, hb⟩
        rw [hRK.inf_eq_bot] at hbot
        exact hbot
      subst hb0
      rw [add_zero] at hzx ⊢
      have hbot : a ∈ (x : Submodule A M) ⊓ (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) :=
        ⟨hzx, ha⟩
      rw [hd1.eq_bot] at hbot
      exact hbot
    | inr y =>
      have hsub : (⨆ (q' : sR ⊕ sK) (_ : q' ≠ Sum.inr y), Q q') ≤
          R ⊔ (⨆ (y' : sK) (_ : y' ≠ y), (y' : Submodule A M)) := by
        refine iSup_le fun q' => iSup_le fun hq' => ?_
        cases q' with
        | inl x' =>
          have hxR : (x' : Submodule A M) ≤ R := by
            rw [← hsR_sup]; exact Finset.le_sup (f := id) x'.2
          exact le_trans hxR le_sup_left
        | inr y' =>
          have hne : y' ≠ y := fun h => hq' (congrArg Sum.inr h)
          exact le_trans (le_iSup₂ (f := fun (z : sK) (_ : z ≠ y) => (z : Submodule A M)) y' hne)
            le_sup_right
      refine Disjoint.mono_right hsub ?_
      have hyK : (y : Submodule A M) ≤ K := by
        rw [← hsK_sup]; exact Finset.le_sup (f := id) y.2
      have hrestK : (⨆ (y' : sK) (_ : y' ≠ y), (y' : Submodule A M)) ≤ K := by
        refine iSup_le fun y' => iSup_le fun _ => ?_
        rw [← hsK_sup]; exact Finset.le_sup (f := id) y'.2
      have hd1 : Disjoint (y : Submodule A M) (⨆ (y' : sK) (_ : y' ≠ y), (y' : Submodule A M)) := by
        have h := (Finset.supIndep_iff_disjoint_erase.mp hsK_indep) y.1 y.2
        refine Disjoint.mono_right ?_ h
        refine iSup_le fun y' => iSup_le fun hne => ?_
        have hmem : y'.1 ∈ sK.erase y.1 := Finset.mem_erase.mpr ⟨fun heq => hne (Subtype.ext heq), y'.2⟩
        exact Finset.le_sup (f := id) hmem
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro z ⟨hzy, hzsup⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hzsup
      have haK : a ∈ K := by
        have h1 : a + b ∈ K := hyK hzy
        have h2 : b ∈ K := hrestK hb
        have h3 : (a + b) - b ∈ K := K.sub_mem h1 h2
        simpa using h3
      have ha0 : a = 0 := by
        have hbot : a ∈ R ⊓ K := ⟨ha, haK⟩
        rw [hRK.inf_eq_bot] at hbot
        exact hbot
      subst ha0
      rw [zero_add] at hzy ⊢
      have hbot : b ∈ (y : Submodule A M) ⊓ (⨆ (y' : sK) (_ : y' ≠ y), (y' : Submodule A M)) :=
        ⟨hzy, hb⟩
      rw [hd1.eq_bot] at hbot
      exact hbot
  obtain ⟨eKS, heKS⟩ := TauCeti.exists_equiv_linearEquiv_of_iSupIndep
    hQ_indep hQ_top hQ_ind hP hPt hPind
  -- `N ≃ₗ[A] R ≃ₗ[A] ⨁ x : sR, x ≃ₗ[A] ∀ j : Fin sR.card, P (eKS (Sum.inl (eIdx j)))`.
  let eNR : N ≃ₗ[A] R := LinearEquiv.ofInjective s (Function.LeftInverse.injective (LinearMap.congr_fun hrs))
  let Rsub : sR → Submodule A R := fun x => x.1.comap R.subtype
  have hRsub_eq : ∀ x : sR, Nonempty (Rsub x ≃ₗ[A] x.1) := fun x => by
    have hxR : x.1 ≤ R := by rw [← hsR_sup]; exact Finset.le_sup (f := id) x.2
    exact ⟨{ toFun := fun v => ⟨v.1.1, v.2⟩
             invFun := fun w => ⟨⟨w.1, hxR w.2⟩, w.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }⟩
  have hRsub_internal : DirectSum.IsInternal Rsub := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro x
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro z ⟨hzx, hzrest⟩
      have hval : z.1 ∈ x.1 ⊓ (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) := by
        refine ⟨hzx, ?_⟩
        have hmem : z.1 ∈ (⨆ (x' : sR) (_ : x' ≠ x), Rsub x').map R.subtype := ⟨z, hzrest, rfl⟩
        rw [Submodule.map_iSup] at hmem
        have hle : (⨆ x' : sR, (⨆ (_ : x' ≠ x), Rsub x').map R.subtype) ≤
            (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) := by
          refine iSup_le fun x' => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hne => ?_
          exact le_trans (Submodule.map_comap_le R.subtype x'.1)
            (le_iSup₂ (f := fun (y : sR) (_ : y ≠ x) => (y : Submodule A M)) x' hne)
        exact hle hmem
      have hd1 : Disjoint (x : Submodule A M) (⨆ (x' : sR) (_ : x' ≠ x), (x' : Submodule A M)) := by
        have h := (Finset.supIndep_iff_disjoint_erase.mp hsR_indep) x.1 x.2
        refine Disjoint.mono_right ?_ h
        refine iSup_le fun x' => iSup_le fun hne => ?_
        have hmem : x'.1 ∈ sR.erase x.1 := Finset.mem_erase.mpr ⟨fun heq => hne (Subtype.ext heq), x'.2⟩
        exact Finset.le_sup (f := id) hmem
      rw [hd1.eq_bot] at hval
      exact Subtype.ext hval
    · rw [eq_top_iff]
      intro z _
      have hz : z.1 ∈ ⨆ x : sR, (x : Submodule A M) := by
        have h1 : (⨆ x : sR, (x : Submodule A M)) = R := by
          rw [← hsR_sup, Finset.sup_eq_iSup, iSup_subtype]; rfl
        rw [h1]; exact z.2
      have hmap : (⨆ x : sR, Rsub x).map R.subtype = ⨆ x : sR, (x : Submodule A M) := by
        rw [Submodule.map_iSup]
        congr 1; funext x
        have hxR : x.1 ≤ R := by rw [← hsR_sup]; exact Finset.le_sup (f := id) x.2
        ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Rsub, Submodule.coe_subtype]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hxR hv⟩, hv, rfl⟩⟩
      rw [← hmap] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have : w = z := Subtype.ext hwz
      exact this ▸ hw
  let eIdx : Fin sR.card ≃ sR := (Fintype.equivFinOfCardEq (Fintype.card_coe sR)).symm
  let f : Fin sR.card → ι := fun j => eKS (Sum.inl (eIdx j))
  refine ⟨sR.card, f, ⟨?_⟩⟩
  let eDirect : (⨁ x : sR, Rsub x) ≃ₗ[A] R :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap Rsub) hRsub_internal
  let ePi : (⨁ x : sR, Rsub x) ≃ₗ[A] (∀ x : sR, Rsub x) :=
    DirectSum.linearEquivFunOnFintype A sR (fun x => Rsub x)
  let eSingle : ∀ x : sR, Rsub x ≃ₗ[A] P (eKS (Sum.inl x)) := fun x =>
    (hRsub_eq x).some.trans (heKS (Sum.inl x)).some
  let eCoord1 : (∀ x : sR, Rsub x) ≃ₗ[A] (∀ x : sR, P (eKS (Sum.inl x))) :=
    LinearEquiv.piCongrRight eSingle
  let eCoord2 : (∀ x : sR, P (eKS (Sum.inl x))) ≃ₗ[A] (∀ j : Fin sR.card, P (f j)) :=
    LinearEquiv.piCongrLeft' A (fun x : sR => P (eKS (Sum.inl x))) eIdx.symm
  exact (eNR.trans eDirect.symm).trans (ePi.trans (eCoord1.trans eCoord2))

end KrullSchmidtSummand

/-! ### 2. Idempotent classification and `PropSplitK0` for split algebras -/

section ProjectiveK0

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Two idempotents `e, p ∈ Γ` whose images modulo `J(Γ)` lie purely in block `i` and have rank 1
generate isomorphic principal left ideals `Γ e ≃ₗ[Γ] Γ p`. -/
theorem leftIdealEquiv_of_same_block [Module.Finite k Γ] (D : SplitData k Γ)
    (e : Γ) (he : IsIdempotentElem e) (i : Fin D.m)
    (hzero : ∀ j, j ≠ i → D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) e) j = 0)
    (hrank : Module.finrank k
      (LinearMap.range (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) e) i).mulVecLin) = 1) :
    Nonempty ((Ideal.span {e} : Ideal Γ) ≃ₗ[Γ] (Ideal.span {D.p i} : Ideal Γ)) := by
  have : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  have : IsSemiprimaryRing Γ := inferInstance
  let π := D.wed.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson Γ))
  let E := π e i
  let P := π (D.p i) i
  have hE_idem : E * E = E := by
    have := congrFun (congrArg π he.eq) i; simpa [E, map_mul] using this
  have hP_idem : P * P = P := by
    have := congrFun (congrArg π (D.p_idem i).eq) i; simpa [P, map_mul] using this
  -- Pick nonzero vectors `v ∈ range E`, `w ∈ range P` and dual vectors `u, z` with `E = v uᵀ`, `P = w zᵀ`.
  have hrank_one_factor : ∀ (M : Matrix (Fin (D.d i)) (Fin (D.d i)) k),
      M * M = M → Module.finrank k (LinearMap.range M.mulVecLin) = 1 →
      ∃ (v u : Fin (D.d i) → k), dotProduct u v = 1 ∧ M = Matrix.vecMulVec v u := by
    intro M hM hdim
    have hnt : Nontrivial (LinearMap.range M.mulVecLin) :=
      (Module.finrank_pos_iff (R := k)).mp (by omega)
    obtain ⟨⟨v, ⟨v₀, hv₀⟩⟩, hv_ne⟩ := exists_ne (0 : LinearMap.range M.mulVecLin)
    have hv_val_ne : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hMv : M.mulVec v = v := by
      rw [← hv₀]; change M.mulVec (M.mulVec v₀) = M.mulVec v₀
      rw [Matrix.mulVec_mulVec, hM]
    -- Every column of `M` is a scalar multiple of `v`.
    have hspan : Submodule.span k {v} = LinearMap.range M.mulVecLin := by
      have hle : Submodule.span k {v} ≤ LinearMap.range M.mulVecLin :=
        Submodule.span_singleton_le_iff_mem _ _ |>.mpr ⟨v₀, hv₀⟩
      have hdim_span : Module.finrank k (Submodule.span k {v}) = 1 :=
        finrank_span_singleton hv_val_ne
      exact Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hdim.symm)
    have hcol : ∀ j : Fin (D.d i), ∃ c : k, M.mulVec (Pi.single j 1) = c • v := by
      intro j
      have hmem : M.mulVec (Pi.single j 1) ∈ Submodule.span k {v} :=
        hspan.symm ▸ ⟨Pi.single j 1, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, hc.symm⟩
    choose u hu using hcol
    refine ⟨v, u, ?_, ?_⟩
    · have hM_eq : M = Matrix.vecMulVec v u := by
        ext r s
        have h := congrFun (hu s) r
        simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using h
      have hmul : (dotProduct u v) • v = v := by
        conv_rhs => rw [← hMv]
        rw [hM_eq]
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t _; ring
      have hsub : (dotProduct u v - 1) • v = 0 := by rw [sub_smul, one_smul, hmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_val_ne)
    · ext r s
      have h := congrFun (hu s) r
      simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using h
  obtain ⟨v, u, huv, hE_eq⟩ := hrank_one_factor E hE_idem hrank
  obtain ⟨w, z, hwz, hP_eq⟩ := hrank_one_factor P hP_idem (D.p_rank_col i)
  let A : Matrix (Fin (D.d i)) (Fin (D.d i)) k := Matrix.vecMulVec v z
  let B : Matrix (Fin (D.d i)) (Fin (D.d i)) k := Matrix.vecMulVec w u
  have hAB : A * B = E := by
    rw [hE_eq]; ext r s
    simp only [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ t : Fin (D.d i), v r * z t * (w t * u s)
        = v r * (∑ t : Fin (D.d i), z t * w t) * u s := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; ring
      _ = v r * u s := by change v r * dotProduct z w * u s = _; rw [hwz, mul_one]
  have hBA : B * A = P := by
    rw [hP_eq]; ext r s
    simp only [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ t : Fin (D.d i), w r * u t * (v t * z s)
        = w r * (∑ t : Fin (D.d i), u t * v t) * z s := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; ring
      _ = w r * z s := by change w r * dotProduct u v * z s = _; rw [huv, mul_one]
  have hEAP : E * A * P = A := by
    have hEA : E * A = A := by
      rw [hE_eq]; ext r s
      simp only [A, Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ t : Fin (D.d i), v r * u t * (v t * z s)
          = v r * (∑ t : Fin (D.d i), u t * v t) * z s := by
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
        _ = v r * z s := by change v r * dotProduct u v * z s = _; rw [huv, mul_one]
    rw [hEA, hP_eq]; ext r s
    simp only [A, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ t : Fin (D.d i), v r * z t * (w t * z s)
        = v r * (∑ t : Fin (D.d i), z t * w t) * z s := by
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
      _ = v r * z s := by change v r * dotProduct z w * z s = _; rw [hwz, mul_one]
  have hPBE : P * B * E = B := by
    have hPB : P * B = B := by
      rw [hP_eq]; ext r s
      simp only [B, Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ t : Fin (D.d i), w r * z t * (w t * u s)
          = w r * (∑ t : Fin (D.d i), z t * w t) * u s := by
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
        _ = w r * u s := by change w r * dotProduct z w * u s = _; rw [hwz, mul_one]
    rw [hPB, hE_eq]; ext r s
    simp only [B, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ t : Fin (D.d i), w r * u t * (v t * u s)
        = w r * (∑ t : Fin (D.d i), u t * v t) * u s := by
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
      _ = w r * u s := by change w r * dotProduct u v * u s = _; rw [huv, mul_one]
  have hπ_surj : Function.Surjective π := D.wed.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨a₀, ha₀⟩ := hπ_surj (Pi.single i A)
  obtain ⟨b₀, hb₀⟩ := hπ_surj (Pi.single i B)
  let a := e * a₀ * D.p i
  let b := D.p i * b₀ * e
  have hπa : π a = Pi.single i A := by
    funext j
    simp only [a, map_mul, Pi.mul_apply, ha₀]
    by_cases hji : j = i
    · subst hji; simpa [E, P] using hEAP
    · simp [Pi.single_eq_of_ne hji]
  have hπb : π b = Pi.single i B := by
    funext j
    simp only [b, map_mul, Pi.mul_apply, hb₀]
    by_cases hji : j = i
    · subst hji; simpa [E, P] using hPBE
    · simp [Pi.single_eq_of_ne hji]
  have hab_diff : e - a * b ∈ Ring.jacobson Γ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply D.wed.injective
    rw [map_zero]
    change π (e - a * b) = 0
    rw [map_sub, map_mul, hπa, hπb, sub_eq_zero]
    funext j
    by_cases hji : j = i
    · subst hji; simp [E, hAB]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, mul_zero]; exact hzero j hji
  have hba_diff : D.p i - b * a ∈ Ring.jacobson Γ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply D.wed.injective
    rw [map_zero]
    change π (D.p i - b * a) = 0
    rw [map_sub, map_mul, hπa, hπb, sub_eq_zero]
    funext j
    by_cases hji : j = i
    · subst hji; simp [P, hBA]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, mul_zero]; exact D.p_block_ne i j (Ne.symm hji)
  -- Since `J(Γ)` is nilpotent, `1 - (e - a*b)` is a unit `u₁`, and `a*b = e - (e - a*b)` has a
  -- corner inverse `e * u₁⁻¹ * e` satisfying `a * b * (e * u₁⁻¹ * e) = e`!
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := Γ)
  have hnil1 : IsNilpotent (e - a * b) := by
    refine ⟨N, ?_⟩
    have hmem : (e - a * b) ^ N ∈ Ring.jacobson Γ ^ N := Ideal.pow_mem_pow hab_diff N
    rw [hN] at hmem
    exact hmem
  have hnil2 : IsNilpotent (D.p i - b * a) := by
    refine ⟨N, ?_⟩
    have hmem : (D.p i - b * a) ^ N ∈ Ring.jacobson Γ ^ N := Ideal.pow_mem_pow hba_diff N
    rw [hN] at hmem
    exact hmem
  -- Right multiplication by `a : Γ e →ₗ[Γ] Γ (D.p i)` is bijective:
  let f : (Ideal.span {e} : Ideal Γ) →ₗ[Γ] (Ideal.span {D.p i} : Ideal Γ) :=
    { toFun := fun x => ⟨x.1 * a, by
        rw [Ideal.mem_span_singleton']
        exact ⟨x.1 * e * a₀, by simp [a, mul_assoc]⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 a)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 a) }
  let g : (Ideal.span {D.p i} : Ideal Γ) →ₗ[Γ] (Ideal.span {e} : Ideal Γ) :=
    { toFun := fun y => ⟨y.1 * b, by
        rw [Ideal.mem_span_singleton']
        exact ⟨y.1 * D.p i * b₀, by simp [b, mul_assoc]⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 b)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 b) }
  -- `g ∘ f` is `1 - (right mul by e - a*b)`, which is `1 - nilpotent`, hence a unit in `End_Γ(Γ e)`!
  have hgf_unit : IsUnit (g.comp f) := by
    have hdiff_nil : IsNilpotent ((1 : Module.End Γ (Ideal.span {e} : Ideal Γ)) - g.comp f) := by
      let d := e - a * b
      have hd_right : ∀ x : (Ideal.span {e} : Ideal Γ),
          (((1 : Module.End Γ (Ideal.span {e} : Ideal Γ)) - g.comp f) x).1 = x.1 * d := fun x => by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
        change x.1 - x.1 * a * b = x.1 * (e - a * b)
        rw [mul_sub, mul_assoc, ← hr, mul_assoc r e e, he.eq]
      have hpow : ∀ t : ℕ, ∀ x : (Ideal.span {e} : Ideal Γ),
          ((((1 : Module.End Γ (Ideal.span {e} : Ideal Γ)) - g.comp f) ^ t) x).1 = x.1 * d ^ t := by
        intro t
        induction t with
        | zero => intro x; simp
        | succ t iht =>
          intro x
          rw [pow_succ', mul_apply_eq_comp, hd_right, iht, mul_assoc, ← pow_succ]
      refine ⟨N, ?_⟩
      ext x
      rw [hpow N x]
      have hdN : d ^ N = 0 := hnil1.choose_spec |> fun _ => by
        have hmem : d ^ N ∈ Ring.jacobson Γ ^ N := Ideal.pow_mem_pow hab_diff N
        rw [hN] at hmem; exact hmem
      rw [hdN, mul_zero]
      rfl
    have h1 : g.comp f = 1 - (1 - g.comp f) := by abel
    rw [h1]
    exact hdiff_nil.isUnit_one_sub
  have hfg_unit : IsUnit (f.comp g) := by
    have hdiff_nil : IsNilpotent ((1 : Module.End Γ (Ideal.span {D.p i} : Ideal Γ)) - f.comp g) := by
      let d := D.p i - b * a
      have hd_right : ∀ y : (Ideal.span {D.p i} : Ideal Γ),
          (((1 : Module.End Γ (Ideal.span {D.p i} : Ideal Γ)) - f.comp g) y).1 = y.1 * d := fun y => by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
        change y.1 - y.1 * b * a = y.1 * (D.p i - b * a)
        rw [mul_sub, mul_assoc, ← hr, mul_assoc r (D.p i) (D.p i), (D.p_idem i).eq]
      have hpow : ∀ t : ℕ, ∀ y : (Ideal.span {D.p i} : Ideal Γ),
          ((((1 : Module.End Γ (Ideal.span {D.p i} : Ideal Γ)) - f.comp g) ^ t) y).1 = y.1 * d ^ t := by
        intro t
        induction t with
        | zero => intro y; simp
        | succ t iht =>
          intro y
          rw [pow_succ', mul_apply_eq_comp, hd_right, iht, mul_assoc, ← pow_succ]
      refine ⟨N, ?_⟩
      ext y
      rw [hpow N y]
      have hdN : d ^ N = 0 := by
        have hmem : d ^ N ∈ Ring.jacobson Γ ^ N := Ideal.pow_mem_pow hba_diff N
        rw [hN] at hmem; exact hmem
      rw [hdN, mul_zero]
      rfl
    have h1 : f.comp g = 1 - (1 - f.comp g) := by abel
    rw [h1]
    exact hdiff_nil.isUnit_one_sub
  have hf_inj : Function.Injective f := by
    have hbij : Function.Injective (g ∘ f) := ((Module.End.isUnit_iff _).mp hgf_unit).1
    exact Function.Injective.of_comp hbij
  have hf_surj : Function.Surjective f := by
    have hbij : Function.Surjective (f ∘ g) := ((Module.End.isUnit_iff _).mp hfg_unit).2
    exact Function.Surjective.of_comp hbij
  exact ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

/-- Every finitely generated projective left `Γ`-module is isomorphic to a finite product of
`Ideal.span {D.p (f j)}`. -/
theorem SplitData.exists_iso_pi_indecLeftProj [Module.Finite k Γ] (D : SplitData k Γ)
    (Q : Type u) [AddCommGroup Q] [Module Γ Q] [Module.Finite Γ Q] [Module.Projective Γ Q] :
    ∃ (n : ℕ) (f : Fin n → Fin D.m),
      Nonempty (Q ≃ₗ[Γ] ∀ j : Fin n, (Ideal.span {D.p (f j)} : Ideal Γ)) := by
  classical
  have : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  have : IsSemiprimaryRing Γ := inferInstance
  have : TauCeti.IsSemiperfectRing Γ := TauCeti.IsSemiperfectRing.of_finite k Γ
  -- Decompose `1 = ∑ a, e a` into primitive local idempotents in `Γ`.
  obtain ⟨N, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := Γ)
  -- Each `Γ (e a)` is isomorphic to `Γ (D.p (blk a))` for some `blk a : Fin D.m`.
  let π := D.wed.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson Γ))
  have hisLocal_of_surj : ∀ {R S : Type u} [Ring R] [Ring S] [IsLocalRing R] [Nontrivial S]
      (f : R →+* S), Function.Surjective f → IsLocalRing S := fun f hf =>
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => by
      obtain ⟨x, rfl⟩ := hf y
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
      · exact Or.inl (hu.map f)
      · exact Or.inr (by simpa [map_sub, map_one] using hu.map f)
  have hblk : ∀ a : Fin N, ∃ i : Fin D.m,
      Nonempty ((Ideal.span {e a} : Ideal Γ) ≃ₗ[Γ] (Ideal.span {D.p i} : Ideal Γ)) := by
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
    exact ⟨i, leftIdealEquiv_of_same_block D (e a) (he.idem a) i hzero hrank⟩
  choose blk hblk_iso using hblk
  -- Write `Q` as a direct summand of `Fin d → Γ`.
  obtain ⟨d, b, dual, hdual⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := Q)
  let s : Q →ₗ[Γ] (Fin d → Γ) :=
    { toFun := fun q c => dual c q
      map_add' := fun q₁ q₂ => by funext c; exact map_add (dual c) q₁ q₂
      map_smul' := fun r q => by funext c; exact map_smul (dual c) r q }
  let r : (Fin d → Γ) →ₗ[Γ] Q :=
    { toFun := fun v => ∑ c : Fin d, v c • b c
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_smul] }
  have hrs : r.comp s = LinearMap.id := LinearMap.ext fun q => hdual q
  -- Decompose `Fin d → Γ` as internal direct sum of `single c (Ideal.span {e a})`.
  let P : (Fin d × Fin N) → Submodule Γ (Fin d → Γ) :=
    fun ca => Submodule.map (LinearMap.single Γ (fun _ : Fin d => Γ) ca.1) (Ideal.span {e ca.2})
  have hP_iso : ∀ ca : Fin d × Fin N, Nonempty (P ca ≃ₗ[Γ] (Ideal.span {e ca.2} : Ideal Γ)) := fun ca =>
    ⟨(Submodule.equivMapOfInjective (LinearMap.single Γ (fun _ : Fin d => Γ) ca.1)
      (Pi.single_injective (M := fun _ : Fin d => Γ) ca.1) (Ideal.span {e ca.2})).symm⟩
  have hP_ind : ∀ ca : Fin d × Fin N, TauCeti.IsIndecomposableModule Γ (P ca) := fun ca => by
    have hloc_c : IsLocalRing (he.idem ca.2).Corner := hloc ca.2
    let eEnd : Module.End Γ (Ideal.span {e ca.2} : Ideal Γ) ≃+* (he.idem ca.2).Cornerᵐᵒᵖ :=
      { toFun := fun f => MulOpposite.op ⟨(f ⟨e ca.2, Ideal.subset_span rfl⟩).1, by
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (f ⟨e ca.2, Ideal.subset_span rfl⟩).2
          refine ⟨(f ⟨e ca.2, Ideal.subset_span rfl⟩).1, ?_⟩
          have hleft : e ca.2 * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 =
              (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (f.map_smul (e ca.2) ⟨e ca.2, Ideal.subset_span rfl⟩)
            have hsmul : (e ca.2 • (⟨e ca.2, Ideal.subset_span rfl⟩ : (Ideal.span {e ca.2} : Ideal Γ))) =
                ⟨e ca.2, Ideal.subset_span rfl⟩ := Subtype.ext (he.idem ca.2).eq
            rw [hsmul] at this
            exact this.symm
          dsimp only
          rw [hleft, ← hr, mul_assoc, (he.idem ca.2).eq]⟩
        invFun := fun c =>
          { toFun := fun x => ⟨x.1 * c.unop.1, by
              rw [Ideal.mem_span_singleton']
              exact ⟨x.1 * c.unop.1, by rw [mul_assoc, (he.idem ca.2).corner_val_mul]⟩⟩
            map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 c.unop.1)
            map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 c.unop.1) }
        left_inv := fun f => by
          apply LinearMap.ext; intro x
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
          have hx : x = r • (⟨e ca.2, Ideal.subset_span rfl⟩ : (Ideal.span {e ca.2} : Ideal Γ)) :=
            Subtype.ext hr.symm
          rw [hx, map_smul, map_smul]
          apply Subtype.ext
          change r * (e ca.2 * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1) =
            r * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1
          have hleft : e ca.2 * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 =
              (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (f.map_smul (e ca.2) ⟨e ca.2, Ideal.subset_span rfl⟩)
            have hsmul : (e ca.2 • (⟨e ca.2, Ideal.subset_span rfl⟩ : (Ideal.span {e ca.2} : Ideal Γ))) =
                ⟨e ca.2, Ideal.subset_span rfl⟩ := Subtype.ext (he.idem ca.2).eq
            rw [hsmul] at this
            exact this.symm
          rw [hleft]
        right_inv := fun c => by
          apply MulOpposite.unop_injective; apply Subtype.ext
          exact (he.idem ca.2).mul_corner_val c.unop
        map_mul' := fun f g => by
          apply MulOpposite.unop_injective; apply Subtype.ext
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (g ⟨e ca.2, Ideal.subset_span rfl⟩).2
          have hge : g ⟨e ca.2, Ideal.subset_span rfl⟩ =
              r • (⟨e ca.2, Ideal.subset_span rfl⟩ : (Ideal.span {e ca.2} : Ideal Γ)) :=
            Subtype.ext hr.symm
          change (f (g ⟨e ca.2, Ideal.subset_span rfl⟩)).1 =
            (g ⟨e ca.2, Ideal.subset_span rfl⟩).1 * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1
          rw [hge, map_smul]
          change r * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 =
            (r * e ca.2) * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1
          rw [mul_assoc]
          have hleft : e ca.2 * (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 =
              (f ⟨e ca.2, Ideal.subset_span rfl⟩).1 := by
            have := congrArg Subtype.val (f.map_smul (e ca.2) ⟨e ca.2, Ideal.subset_span rfl⟩)
            have hsmul : (e ca.2 • (⟨e ca.2, Ideal.subset_span rfl⟩ : (Ideal.span {e ca.2} : Ideal Γ))) =
                ⟨e ca.2, Ideal.subset_span rfl⟩ := Subtype.ext (he.idem ca.2).eq
            rw [hsmul] at this
            exact this.symm
          rw [hleft]
        map_add' := fun f g => by
          apply MulOpposite.unop_injective; apply Subtype.ext; rfl }
    have hloc_op : IsLocalRing (he.idem ca.2).Cornerᵐᵒᵖ := by
      have : Nontrivial (he.idem ca.2).Cornerᵐᵒᵖ := MulOpposite.opEquiv.nontrivial
      refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
      have hop_unit : ∀ {y : (he.idem ca.2).Corner}, IsUnit y → IsUnit (MulOpposite.op y) := by
        rintro y ⟨u, rfl⟩
        exact ⟨⟨MulOpposite.op u.1, MulOpposite.op u.2,
          by rw [← MulOpposite.op_mul, u.inv_val]; rfl,
          by rw [← MulOpposite.op_mul, u.val_inv]; rfl⟩, rfl⟩
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x.unop with hu | hu
      · exact Or.inl (by simpa using hop_unit hu)
      · exact Or.inr (by simpa [MulOpposite.op_sub] using hop_unit hu)
    have hloc_end : IsLocalRing (Module.End Γ (Ideal.span {e ca.2} : Ideal Γ)) :=
      eEnd.symm.isLocalRing
    have hloc_P : IsLocalRing (Module.End Γ (P ca)) :=
      ((hP_iso ca).some.conjRingEquiv).symm.isLocalRing
    exact TauCeti.isIndecomposableModule_of_isLocalRing_end
  have hP_top : ⨆ ca, P ca = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ c : Fin d, ∑ a : Fin N, Pi.single c (v c * e a) := by
      funext c
      rw [Finset.sum_apply, Finset.sum_eq_single c]
      · rw [Finset.sum_apply]
        simp_rw [Pi.single_eq_same]
        rw [← Finset.mul_sum, he.complete, mul_one]
      · intro c' _ hcc'; rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro a _; simp [Pi.single_eq_of_ne hcc'.symm]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hv]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun a _ => ?_
    refine Submodule.mem_iSup_of_mem (c, a) ?_
    exact ⟨v c * e a, Ideal.mem_span_singleton'.mpr ⟨v c, rfl⟩, rfl⟩
  have hP_indep : iSupIndep P := by
    rw [iSupIndep_def]
    intro ⟨c, a⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    obtain ⟨x, hx, rfl⟩ := hv1
    have hxe : x * e a = x := by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_assoc, (he.idem a).eq]
    let S : Submodule Γ (Fin d → Γ) :=
      { carrier := {w | w c * e a = 0}
        add_mem' := fun {w₁ w₂} h₁ h₂ => by
          change (w₁ c + w₂ c) * e a = 0; rw [add_mul, h₁, h₂, add_zero]
        zero_mem' := by change (0 : Γ) * e a = 0; rw [zero_mul]
        smul_mem' := fun r {w} hw => by
          change (r * w c) * e a = 0; rw [mul_assoc, hw, mul_zero] }
    have hle : (⨆ (ca' : Fin d × Fin N) (_ : ca' ≠ (c, a)), P ca') ≤ S := by
      refine iSup_le fun ca' => iSup_le fun hne => ?_
      rintro _ ⟨y, hy, rfl⟩
      change (LinearMap.single Γ (fun _ : Fin d => Γ) ca'.1 y) c * e a = 0
      by_cases hcc : ca'.1 = c
      · subst hcc
        have haa : ca'.2 ≠ a := fun h => hne (Prod.ext rfl h)
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        simp [Pi.single_eq_same, mul_assoc, he.ortho haa]
      · simp [Pi.single_eq_of_ne (Ne.symm hcc)]
    have h0 : (LinearMap.single Γ (fun _ : Fin d => Γ) c x) c * e a = 0 := hle hv2
    simp only [LinearMap.single_apply, Pi.single_eq_same, hxe] at h0
    rw [h0, map_zero]
  have : IsNoetherian Γ (Fin d → Γ) := inferInstance
  have : IsArtinian Γ (Fin d → Γ) := inferInstance
  obtain ⟨n, g, ⟨eQ⟩⟩ := exists_iso_pi_of_direct_summand_of_iSupIndep hP_indep hP_top hP_ind s r hrs
  refine ⟨n, fun j => blk (g j).2,
    ⟨eQ.trans (LinearEquiv.piCongrRight fun j => (hP_iso (g j)).some.trans (hblk_iso (g j).2).some)⟩⟩

/-- For any right `Γ`-module `M` and idempotent `e ∈ Γ`, `M ⊗_Γ (Γ e) ≃ₗ[k] M · e`. -/
noncomputable def balancedTensorSpanSingletonEquivRightPeirce
    {M : Type u} [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (e : Γ) (he : IsIdempotentElem e) :
    BalancedTensor k Γ M (Ideal.span {e} : Ideal Γ) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := M) e := by
  let bil : M →ₗ[k] (Ideal.span {e} : Ideal Γ) →ₗ[k] SplitSimpleRight.rightPeirce (k := k) (M := M) e :=
    { toFun := fun m =>
        { toFun := fun x => ⟨MulOpposite.op x.1 • m, by
            obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
            refine ⟨MulOpposite.op r • m, ?_⟩
            change MulOpposite.op e • (MulOpposite.op r • m) = MulOpposite.op x.1 • m
            rw [smul_smul, ← MulOpposite.op_mul, hr]⟩
          map_add' := fun x y => Subtype.ext (by
            change MulOpposite.op (x.1 + y.1) • m = MulOpposite.op x.1 • m + MulOpposite.op y.1 • m
            rw [MulOpposite.op_add, add_smul])
          map_smul' := fun c x => Subtype.ext (by
            change MulOpposite.op (c • x.1) • m = c • (MulOpposite.op x.1 • m)
            rw [MulOpposite.op_smul, smul_assoc]) }
      map_add' := fun m₁ m₂ => LinearMap.ext fun x => Subtype.ext (smul_add (MulOpposite.op x.1) m₁ m₂)
      map_smul' := fun c m => LinearMap.ext fun x => Subtype.ext (by
        change MulOpposite.op x.1 • (c • m) = c • (MulOpposite.op x.1 • m)
        rw [← algebraMap_smul Γᵐᵒᵖ c m, ← algebraMap_smul Γᵐᵒᵖ c (MulOpposite.op x.1 • m),
          smul_smul, smul_smul, Algebra.commutes]) }
  let toFun : BalancedTensor k Γ M (Ideal.span {e} : Ideal Γ) →ₗ[k]
      SplitSimpleRight.rightPeirce (k := k) (M := M) e :=
    balancedLift bil (fun m r x => Subtype.ext (by
      change MulOpposite.op x.1 • (MulOpposite.op r • m) = MulOpposite.op (r * x.1) • m
      rw [smul_smul, ← MulOpposite.op_mul]))
  let invFun : SplitSimpleRight.rightPeirce (k := k) (M := M) e →ₗ[k]
      BalancedTensor k Γ M (Ideal.span {e} : Ideal Γ) :=
    { toFun := fun v => BalancedTensor.tmul v.1 ⟨e, Ideal.mem_span_singleton_self e⟩
      map_add' := fun v₁ v₂ => tmul_add_left v₁.1 v₂.1 _
      map_smul' := fun c v => tmul_smul_left c v.1 _ }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; rintro ⟨_, ⟨m, rfl⟩⟩
    apply Subtype.ext
    change MulOpposite.op e • (MulOpposite.op e • m) = MulOpposite.op e • m
    rw [smul_smul, ← MulOpposite.op_mul, he.eq]
  · apply balancedTensor_linearMap_ext
    intro m x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    change BalancedTensor.tmul (MulOpposite.op x.1 • m) ⟨e, _⟩ = BalancedTensor.tmul m x
    rw [tmul_balanced]
    congr 1
    apply Subtype.ext
    change x.1 * e = x.1
    rw [← hr, mul_assoc, he.eq]

/-- `BalancedTensor k Γ M (N₁ × N₂) ≃ₗ[k] BalancedTensor k Γ M N₁ × BalancedTensor k Γ M N₂`. -/
noncomputable def balancedTensorProdRight
    {M N₁ N₂ : Type u} [AddCommGroup M] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module k M] [Module k N₁] [Module k N₂]
    [Module Γᵐᵒᵖ M] [Module Γ N₁] [Module Γ N₂]
    [IsScalarTower k Γ N₁] [IsScalarTower k Γ N₂] :
    BalancedTensor k Γ M (N₁ × N₂) ≃ₗ[k]
      BalancedTensor k Γ M N₁ × BalancedTensor k Γ M N₂ := by
  let p₁ : BalancedTensor k Γ M (N₁ × N₂) →ₗ[k] BalancedTensor k Γ M N₁ :=
    balancedMap LinearMap.id (LinearMap.fst k N₁ N₂) (fun _ _ => rfl) (fun _ _ => rfl)
  let p₂ : BalancedTensor k Γ M (N₁ × N₂) →ₗ[k] BalancedTensor k Γ M N₂ :=
    balancedMap LinearMap.id (LinearMap.snd k N₁ N₂) (fun _ _ => rfl) (fun _ _ => rfl)
  let i₁ : BalancedTensor k Γ M N₁ →ₗ[k] BalancedTensor k Γ M (N₁ × N₂) :=
    balancedMap LinearMap.id (LinearMap.inl k N₁ N₂) (fun _ _ => rfl) (fun _ _ => by simp)
  let i₂ : BalancedTensor k Γ M N₂ →ₗ[k] BalancedTensor k Γ M (N₁ × N₂) :=
    balancedMap LinearMap.id (LinearMap.inr k N₁ N₂) (fun _ _ => rfl) (fun _ _ => by simp)
  let toFun : BalancedTensor k Γ M (N₁ × N₂) →ₗ[k]
      BalancedTensor k Γ M N₁ × BalancedTensor k Γ M N₂ := LinearMap.prod p₁ p₂
  let invFun : BalancedTensor k Γ M N₁ × BalancedTensor k Γ M N₂ →ₗ[k]
      BalancedTensor k Γ M (N₁ × N₂) := LinearMap.coprod i₁ i₂
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    apply Prod.ext
    · change p₁ (i₁ x₁ + i₂ x₂) = x₁
      rw [map_add]
      have h1 : p₁ (i₁ x₁) = x₁ := by
        induction x₁ using balancedTensor_inductionOn with
        | tmul m n => rfl
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      have h2 : p₁ (i₂ x₂) = 0 := by
        induction x₂ using balancedTensor_inductionOn with
        | tmul m n =>
          simp only [p₁, i₂, balancedMap_tmul, LinearMap.id_apply, LinearMap.inr_apply]
          exact tmul_zero_right m
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      rw [h1, h2, add_zero]
    · change p₂ (i₁ x₁ + i₂ x₂) = x₂
      rw [map_add]
      have h1 : p₂ (i₁ x₁) = 0 := by
        induction x₁ using balancedTensor_inductionOn with
        | tmul m n =>
          simp only [p₂, i₁, balancedMap_tmul, LinearMap.id_apply, LinearMap.inl_apply]
          exact tmul_zero_right m
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      have h2 : p₂ (i₂ x₂) = x₂ := by
        induction x₂ using balancedTensor_inductionOn with
        | tmul m n => rfl
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      rw [h1, h2, zero_add]
  · apply balancedTensor_linearMap_ext
    intro m ⟨n₁, n₂⟩
    change BalancedTensor.tmul (k := k) (Γ := Γ) m (n₁, (0 : N₂)) +
        BalancedTensor.tmul (k := k) (Γ := Γ) m ((0 : N₁), n₂) =
      BalancedTensor.tmul (k := k) (Γ := Γ) m (n₁, n₂)
    exact (tmul_add_right (k := k) (Γ := Γ) m (n₁, (0 : N₂)) ((0 : N₁), n₂)).symm.trans
      (congrArg (BalancedTensor.tmul (k := k) (Γ := Γ) m) (Prod.ext (add_zero n₁) (zero_add n₂)))

/-- The `i`-th representative indecomposable projective left `Γ`-module `Γ p_i` in `LeftMod Γ`. -/
noncomputable def SplitData.indecLeftProj [Module.Finite k Γ] (D : SplitData k Γ) (i : Fin D.m) :
    LeftMod Γ :=
  letI := IsNoetherianRing.of_finite k Γ
  have : Module.Finite Γ (Ideal.span {D.p i} : Ideal Γ) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (D.p i))
  FGModuleCat.of Γ (Ideal.span {D.p i} : Ideal Γ)

/-- An epimorphism in `FGModuleCat R` (over a left Noetherian ring `R`) is surjective. -/
theorem fgModuleCat_surjective_of_epi {R : Type u} [Ring R] [IsNoetherianRing R]
    {E X : FGModuleCat.{u} R} (e : E ⟶ X) [Epi e] : Function.Surjective e.hom.hom := by
  let Q : FGModuleCat.{u} R := FGModuleCat.of R (X.obj ⧸ LinearMap.range e.hom.hom)
  let q : X ⟶ Q := FGModuleCat.ofHom (LinearMap.range e.hom.hom).mkQ
  have hcomp : e ≫ q = 0 := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro y
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
  have hq0 : q = 0 := (cancel_epi e).mp (hcomp.trans (comp_zero.symm))
  intro x
  have hx : (LinearMap.range e.hom.hom).mkQ x = 0 :=
    congrArg (fun f : X ⟶ Q => f.hom.hom x) hq0
  exact (Submodule.Quotient.mk_eq_zero _).mp hx

/-- A finitely generated `R`-module that is `Module.Projective` is `Projective` in `FGModuleCat R`. -/
theorem fgModuleCat_projective_of_module_projective {R : Type u} [Ring R] [IsNoetherianRing R]
    (P : FGModuleCat.{u} R) [Module.Projective R P.obj] : Projective P := by
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom
    (fgModuleCat_surjective_of_epi e)
  exact ⟨FGModuleCat.ofHom g, FGModuleCat.hom_ext hg⟩

theorem SplitData.isLeftProj_indecLeftProj [Module.Finite k Γ] (D : SplitData k Γ) (i : Fin D.m) :
    letI := IsNoetherianRing.of_finite k Γ
    isLeftProj Γ (D.indecLeftProj i) := by
  let _ := IsNoetherianRing.of_finite k Γ
  have : Module.Projective Γ (D.indecLeftProj i).obj := (D.p_idem i).projective_span_singleton
  exact fgModuleCat_projective_of_module_projective (D.indecLeftProj i)

/-- Helper: `FGModuleCat` isomorphism between `X ⊞ Y` and `X.obj × Y.obj`. -/
noncomputable def fgModuleCatBiproductEquiv {R : Type u} [Ring R] [IsNoetherianRing R]
    (X Y : FGModuleCat.{u} R) :
    (X ⊞ Y).obj ≃ₗ[R] (X.obj × Y.obj) :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod (biprod.fst : X ⊞ Y ⟶ X).hom.hom (biprod.snd : X ⊞ Y ⟶ Y).hom.hom)
    (LinearMap.coprod (biprod.inl : X ⟶ X ⊞ Y).hom.hom (biprod.inr : Y ⟶ X ⊞ Y).hom.hom)
    (by
      apply LinearMap.ext; rintro ⟨x, y⟩
      apply Prod.ext
      · change (biprod.fst : X ⊞ Y ⟶ X).hom.hom
            ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = x
        rw [map_add]
        have h1 : (biprod.inl (X := X) (Y := Y) ≫ biprod.fst (X := X) (Y := Y)).hom.hom x = x := by simp
        have h2 : (biprod.inr (X := X) (Y := Y) ≫ biprod.fst (X := X) (Y := Y)).hom.hom y = 0 := by simp
        exact (congrArg₂ (· + ·) h1 h2).trans (add_zero x)
      · change (biprod.snd : X ⊞ Y ⟶ Y).hom.hom
            ((biprod.inl : X ⟶ X ⊞ Y).hom.hom x + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom y) = y
        rw [map_add]
        have h1 : (biprod.inl (X := X) (Y := Y) ≫ biprod.snd (X := X) (Y := Y)).hom.hom x = 0 := by simp
        have h2 : (biprod.inr (X := X) (Y := Y) ≫ biprod.snd (X := X) (Y := Y)).hom.hom y = y := by simp
        exact (congrArg₂ (· + ·) h1 h2).trans (zero_add y))
    (by
      apply LinearMap.ext; intro z
      have h := congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y => f.hom.hom z) (biprod.total (X := X) (Y := Y))
      exact h)

/-- Helper: `FGModuleCat` isomorphism from a `LinearEquiv`. -/
noncomputable def fgModuleCatIsoOfLinearEquiv {R : Type u} [Ring R] [IsNoetherianRing R]
    {X Y : FGModuleCat.{u} R} (e : X.obj ≃ₗ[R] Y.obj) : X ≅ Y where
  hom := FGModuleCat.ofHom e.toLinearMap
  inv := FGModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun y => e.apply_symm_apply y)

/-- Helper: `Module.Projective R Q.obj` from `Projective Q` in `FGModuleCat R`. -/
theorem module_projective_of_fgModuleCat_projective {R : Type u} [Ring R] [IsNoetherianRing R]
    (Q : FGModuleCat.{u} R) (hQ : Projective Q) : Module.Projective R Q.obj := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Q.obj)
  let d := s.card
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let F : FGModuleCat.{u} R := FGModuleCat.of R (Fin d → R)
  let p : (Fin d → R) →ₗ[R] Q.obj :=
    { toFun := fun v => ∑ i, v i • (e i).1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_smul] }
  have hp_surj : Function.Surjective p := by
    intro x
    have hx : x ∈ Submodule.span R (s : Set Q.obj) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => c (e i), ?_⟩
    simp only [p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype c (fun i a => a • (i : Q.obj)) (fun _ => zero_smul R _)]
    exact Fintype.sum_equiv e (fun i => c (e i) • (e i).1) (fun a => c a • (a : Q.obj)) fun _ => rfl
  let pHom : F ⟶ Q := FGModuleCat.ofHom p
  have : Epi pHom := ⟨fun {Z} g₁ g₂ hg => by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := hp_surj x
    exact congrArg (fun h : F ⟶ Z => h.hom.hom v) hg⟩
  let sec : Q ⟶ F := Projective.factorThru (𝟙 Q) pHom
  have hsec : p.comp sec.hom.hom = LinearMap.id := by
    apply LinearMap.ext; intro x
    exact congrArg (fun h : Q ⟶ Q => h.hom.hom x) (Projective.factorThru_comp (𝟙 Q) pHom)
  exact Module.Projective.of_split sec.hom.hom p hsec

/-- The canonical isomorphism `PropSplitK0 (isLeftProj Γ) ≃+ (Fin D.m → ℤ)` sending `[Q]` to
`i ↦ dim_k(L_i ⊗_Γ Q)`. -/
noncomputable def SplitData.leftProjK0Equiv [Module.Finite k Γ] (D : SplitData k Γ) :
    letI := IsNoetherianRing.of_finite k Γ
    PropSplitK0 (isLeftProj Γ) ≃+ (Fin D.m → ℤ) := by
  letI := IsNoetherianRing.of_finite k Γ
  -- Define the `i`-th coordinate on any `Q : LeftMod Γ`.
  let coord (Q : LeftMod Γ) (i : Fin D.m) : ℤ :=
    letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
    (Module.finrank k (BalancedTensor k Γ (SplitSimpleRight D i) Q.obj) : ℤ)
  have hcoord_iso : ∀ {Q₁ Q₂ : LeftMod Γ}, (Q₁ ≅ Q₂) → ∀ i, coord Q₁ i = coord Q₂ i := by
    intro Q₁ Q₂ e i
    let _ : Module k Q₁.obj := Module.compHom Q₁.obj (algebraMap k Γ)
    let _ : Module k Q₂.obj := Module.compHom Q₂.obj (algebraMap k Γ)
    let eLin : Q₁.obj ≃ₗ[k] Q₂.obj :=
      { toFun := e.hom.hom.hom
        invFun := e.inv.hom.hom
        left_inv := fun x => congrArg (fun h : Q₁ ⟶ Q₁ => h.hom.hom x) e.hom_inv_id
        right_inv := fun y => congrArg (fun h : Q₂ ⟶ Q₂ => h.hom.hom y) e.inv_hom_id
        map_add' := e.hom.hom.hom.map_add'
        map_smul' := fun c x => e.hom.hom.hom.map_smul' (algebraMap k Γ c) x }
    let eTens : BalancedTensor k Γ (SplitSimpleRight D i) Q₁.obj ≃ₗ[k]
        BalancedTensor k Γ (SplitSimpleRight D i) Q₂.obj :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eLin.toLinearMap (fun _ _ => rfl) (fun r x => e.hom.hom.hom.map_smul' r x))
        (balancedMap LinearMap.id eLin.symm.toLinearMap (fun _ _ => rfl) (fun r y => e.inv.hom.hom.map_smul' r y))
        (by
          apply balancedTensor_linearMap_ext; intro m y
          change BalancedTensor.tmul m (eLin (eLin.symm y)) = BalancedTensor.tmul m y
          rw [eLin.apply_symm_apply])
        (by
          apply balancedTensor_linearMap_ext; intro m x
          change BalancedTensor.tmul m (eLin.symm (eLin x)) = BalancedTensor.tmul m x
          rw [eLin.symm_apply_apply])
    exact congrArg Nat.cast eTens.finrank_eq
  have hcoord_biprod : ∀ (Q₁ Q₂ : LeftMod Γ) (i : Fin D.m),
      coord (Q₁ ⊞ Q₂) i = coord Q₁ i + coord Q₂ i := by
    intro Q₁ Q₂ i
    let _ : Module k Q₁.obj := Module.compHom Q₁.obj (algebraMap k Γ)
    let _ : Module k Q₂.obj := Module.compHom Q₂.obj (algebraMap k Γ)
    let _ : Module k (Q₁ ⊞ Q₂).obj := Module.compHom (Q₁ ⊞ Q₂).obj (algebraMap k Γ)
    have : IsScalarTower k Γ Q₁.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x)
      rw [Algebra.smul_def, mul_smul]⟩
    have : IsScalarTower k Γ Q₂.obj := ⟨fun c r x => by
      change (c • r) • x = (algebraMap k Γ c) • (r • x)
      rw [Algebra.smul_def, mul_smul]⟩
    have : Module.Finite k Q₁.obj := Module.Finite.trans Γ Q₁.obj
    have : Module.Finite k Q₂.obj := Module.Finite.trans Γ Q₂.obj
    let eBP := fgModuleCatBiproductEquiv Q₁ Q₂
    let eBPk : (Q₁ ⊞ Q₂).obj ≃ₗ[k] (Q₁.obj × Q₂.obj) :=
      { toFun := eBP
        invFun := eBP.symm
        left_inv := eBP.left_inv
        right_inv := eBP.right_inv
        map_add' := eBP.map_add'
        map_smul' := fun c x => eBP.map_smul' (algebraMap k Γ c) x }
    let e1 : BalancedTensor k Γ (SplitSimpleRight D i) (Q₁ ⊞ Q₂).obj ≃ₗ[k]
        BalancedTensor k Γ (SplitSimpleRight D i) (Q₁.obj × Q₂.obj) :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eBPk.toLinearMap (fun _ _ => rfl) (fun r x => eBP.map_smul' r x))
        (balancedMap LinearMap.id eBPk.symm.toLinearMap (fun _ _ => rfl) (fun r y => eBP.symm.map_smul' r y))
        (by apply balancedTensor_linearMap_ext; intro m y; simp [balancedMap_tmul, eBPk])
        (by apply balancedTensor_linearMap_ext; intro m x; simp [balancedMap_tmul, eBPk])
    let e2 := e1.trans balancedTensorProdRight
    dsimp only [coord]
    rw [e2.finrank_eq, Module.finrank_prod, Nat.cast_add]
  -- Descend `coord` from `PropIsoClass (isLeftProj Γ)` to `PropSplitK0 (isLeftProj Γ)`.
  let onIsoClass (c : PropIsoClass (isLeftProj Γ)) : Fin D.m → ℤ :=
    fun i => coord c.2.choose i
  have honIsoClass_of : ∀ (Q : LeftMod Γ) (hQ : isLeftProj Γ Q),
      onIsoClass (propIsoClassOf Q hQ) = fun i => coord Q i := by
    intro Q hQ
    funext i
    have hspec := (propIsoClassOf Q hQ).2.choose_spec
    have hq : isoClassOf Q = isoClassOf (propIsoClassOf Q hQ).2.choose := hspec.1
    have hiso_small : Nonempty (((equivSmallModel.{u} (LeftMod Γ)).functor.obj Q) ≅
        ((equivSmallModel.{u} (LeftMod Γ)).functor.obj (propIsoClassOf Q hQ).2.choose)) :=
      Quotient.exact hq
    have hiso : Nonempty (Q ≅ (propIsoClassOf Q hQ).2.choose) :=
      ⟨(equivSmallModel.{u} (LeftMod Γ)).fullyFaithfulFunctor.preimageIso hiso_small.some⟩
    exact (hcoord_iso hiso.some i).symm
  let liftFree : FreeAddCommGroup (PropIsoClass (isLeftProj Γ)) →+ (Fin D.m → ℤ) :=
    FreeAddCommGroup.lift onIsoClass
  let toFun : PropSplitK0 (isLeftProj Γ) →+ (Fin D.m → ℤ) :=
    QuotientAddGroup.lift (propSplitRelations (isLeftProj Γ)) liftFree (by
      intro r hr
      change r ∈ liftFree.ker
      refine ((AddSubgroup.closure_le liftFree.ker).mpr ?_) hr
      rintro _ ⟨X, Y, hX, hY, hXY, rfl⟩
      change liftFree (FreeAddCommGroup.of (propIsoClassOf (X ⊞ Y) hXY) -
        FreeAddCommGroup.of (propIsoClassOf X hX) - FreeAddCommGroup.of (propIsoClassOf Y hY)) = 0
      funext i
      simp [liftFree, honIsoClass_of, hcoord_biprod X Y i])
  have htoFun_of : ∀ (Q : LeftMod Γ) (hQ : isLeftProj Γ Q) (i : Fin D.m),
      toFun (PropSplitK0.of Q hQ) i = coord Q i := fun Q hQ i => by
    change liftFree (FreeAddCommGroup.of (propIsoClassOf Q hQ)) i = coord Q i
    simp [liftFree, honIsoClass_of]
  have htoFun_gen : ∀ (j i : Fin D.m),
      toFun (PropSplitK0.of (D.indecLeftProj j) (D.isLeftProj_indecLeftProj j)) i =
        if i = j then 1 else 0 := by
    intro j i
    rw [htoFun_of]
    dsimp only [coord]
    -- Show the `Module.compHom` `k`-module structure on `(D.indecLeftProj j).obj` agrees with the standard one.
    let instStd : Module k (Ideal.span {D.p j} : Ideal Γ) := inferInstance
    let instComp : Module k (Ideal.span {D.p j} : Ideal Γ) :=
      Module.compHom (Ideal.span {D.p j} : Ideal Γ) (algebraMap k Γ)
    have hmod_eq : instComp = instStd := by
      ext c x
      change (algebraMap k Γ c) * x.1 = c • x.1
      rw [Algebra.smul_def]
    let e := balancedTensorSpanSingletonEquivRightPeirce (k := k) (Γ := Γ)
      (M := SplitSimpleRight D i) (D.p j) (D.p_idem j)
    have hdim : ∀ (inst : Module k (Ideal.span {D.p j} : Ideal Γ)),
        inst = instStd →
        (@Module.finrank k (@BalancedTensor k _ Γ _ _ (SplitSimpleRight D i) (Ideal.span {D.p j} : Ideal Γ)
          _ _ _ inst _ _) _ _ _) =
        Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D i) (D.p j)) := by
      rintro _ rfl
      exact e.finrank_eq
    have hdim' := hdim instComp hmod_eq
    change ((@Module.finrank k (@BalancedTensor k _ Γ _ _ (SplitSimpleRight D i)
        (Ideal.span {D.p j} : Ideal Γ) _ _ _ instComp _ _) _ _ _) : ℤ) = _
    rw [hdim', SplitSimpleRight.finrank_rightPeirce_simpleRight D i j]
    split_ifs <;> simp
  -- Define the inverse map `v ↦ ∑ j, v j • [Γ p_j]`.
  let invFun : (Fin D.m → ℤ) →+ PropSplitK0 (isLeftProj Γ) :=
    { toFun := fun v => ∑ j : Fin D.m, v j • PropSplitK0.of (D.indecLeftProj j) (D.isLeftProj_indecLeftProj j)
      map_zero' := by simp
      map_add' := fun v w => by simp [add_zsmul, Finset.sum_add_distrib] }
  have hright_inv : ∀ v : Fin D.m → ℤ, toFun (invFun v) = v := by
    intro v
    funext i
    simp only [invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [htoFun_gen i i]; simp
    · intro j _ hji; rw [htoFun_gen j i]; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Show `invFun (toFun x) = x` by showing every generator `PropSplitK0.of Q hQ` lies in the range of `invFun`!
  have hgen_in_range : ∀ (Q : LeftMod Γ) (hQ : isLeftProj Γ Q),
      PropSplitK0.of Q hQ = invFun (toFun (PropSplitK0.of Q hQ)) := by
    intro Q hQ
    have : Module.Projective Γ Q.obj := module_projective_of_fgModuleCat_projective Q hQ
    obtain ⟨n, f, ⟨eQ⟩⟩ := D.exists_iso_pi_indecLeftProj Q.obj
    have hpi_eq : ∀ (n : ℕ) (f : Fin n → Fin D.m) (X : LeftMod Γ) (hX : isLeftProj Γ X),
        Nonempty (X.obj ≃ₗ[Γ] ∀ j : Fin n, (Ideal.span {D.p (f j)} : Ideal Γ)) →
        PropSplitK0.of X hX =
          ∑ j : Fin n, PropSplitK0.of (D.indecLeftProj (f j)) (D.isLeftProj_indecLeftProj (f j)) := by
      intro n
      induction n with
      | zero =>
        intro f X hX ⟨eX⟩
        have hzero : IsZero X := by
          rw [Limits.IsZero.iff_id_eq_zero]
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact eX.injective (Subsingleton.elim _ _)
        have hiso : X ≅ X ⊞ X :=
          { hom := biprod.lift (𝟙 X) (𝟙 X)
            inv := biprod.fst
            hom_inv_id := by simp
            inv_hom_id := by
              apply biprod.hom_ext
              · simp
              · simp only [Category.assoc, biprod.lift_snd, Category.comp_id]
                exact hzero.eq_of_tgt biprod.fst biprod.snd }
        have hXX : isLeftProj Γ (X ⊞ X) := by
          have : Projective X := hX
          change Projective (X ⊞ X)
          exact inferInstance
        have hrel : PropSplitK0.of (X ⊞ X) hXX = PropSplitK0.of X hX + PropSplitK0.of X hX := by
          rw [← sub_eq_zero, sub_add_eq_sub_sub]
          exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
            ⟨X, X, hX, hX, hXX, rfl⟩)
        have hof_iso : PropSplitK0.of (X ⊞ X) hXX = PropSplitK0.of X hX := by
          unfold PropSplitK0.of
          congr 2; apply Subtype.ext
          exact Quotient.sound ⟨(equivSmallModel.{u} (LeftMod Γ)).functor.mapIso hiso.symm⟩
        rw [hof_iso] at hrel
        have h0 : PropSplitK0.of X hX = 0 := by
          have := congrArg (fun z => z - PropSplitK0.of X hX) hrel
          simpa using this.symm
        simpa using h0
      | succ n ih =>
        intro f X hX ⟨eX⟩
        let f' : Fin n → Fin D.m := fun j => f j.castSucc
        let Y : LeftMod Γ := FGModuleCat.of Γ (∀ j : Fin n, (Ideal.span {D.p (f' j)} : Ideal Γ))
        have hY_proj : isLeftProj Γ Y := by
          have : ∀ j : Fin n, Module.Projective Γ (Ideal.span {D.p (f' j)} : Ideal Γ) :=
            fun j => (D.p_idem (f' j)).projective_span_singleton
          have : Module.Projective Γ Y.obj :=
            Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype Γ (Fin n)
              (fun j => (Ideal.span {D.p (f' j)} : Ideal Γ)))
          exact fgModuleCat_projective_of_module_projective Y
        let Z := D.indecLeftProj (f (Fin.last n))
        have hZ_proj : isLeftProj Γ Z := D.isLeftProj_indecLeftProj (f (Fin.last n))
        let eSplit : (∀ j : Fin (n + 1), (Ideal.span {D.p (f j)} : Ideal Γ)) ≃ₗ[Γ]
            ((∀ j : Fin n, (Ideal.span {D.p (f' j)} : Ideal Γ)) × (Ideal.span {D.p (f (Fin.last n))} : Ideal Γ)) :=
          { toFun := fun v => (fun j => v j.castSucc, v (Fin.last n))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun v => by
              funext j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · simp
              · simp
            right_inv := fun ⟨a, b⟩ => by
              apply Prod.ext
              · funext i; simp
              · simp
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let hiso : X ≅ Y ⊞ Z := fgModuleCatIsoOfLinearEquiv
          ((eX.trans eSplit).trans (fgModuleCatBiproductEquiv Y Z).symm)
        have hYZ_proj : isLeftProj Γ (Y ⊞ Z) := by
          have : Projective Y := hY_proj
          have : Projective Z := hZ_proj
          change Projective (Y ⊞ Z)
          exact inferInstance
        have hof_eq : PropSplitK0.of X hX = PropSplitK0.of (Y ⊞ Z) hYZ_proj := by
          unfold PropSplitK0.of
          congr 2; apply Subtype.ext
          exact Quotient.sound ⟨(equivSmallModel.{u} (LeftMod Γ)).functor.mapIso hiso⟩
        have hrel : PropSplitK0.of (Y ⊞ Z) hYZ_proj = PropSplitK0.of Y hY_proj + PropSplitK0.of Z hZ_proj := by
          rw [← sub_eq_zero, sub_add_eq_sub_sub]
          exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
            ⟨Y, Z, hY_proj, hZ_proj, hYZ_proj, rfl⟩)
        rw [hof_eq, hrel, ih f' Y hY_proj ⟨LinearEquiv.refl _ _⟩, Fin.sum_univ_castSucc]
    have hsum := hpi_eq n f Q hQ ⟨eQ⟩
    let v : Fin D.m → ℤ := fun i => (Finset.univ.filter (fun j : Fin n => f j = i)).card
    have hv_eq : PropSplitK0.of Q hQ = invFun v := by
      rw [hsum]
      change _ = ∑ i : Fin D.m, v i • PropSplitK0.of (D.indecLeftProj i) (D.isLeftProj_indecLeftProj i)
      symm
      calc ∑ i : Fin D.m, (Finset.univ.filter (fun j : Fin n => f j = i)).card •
            PropSplitK0.of (D.indecLeftProj i) (D.isLeftProj_indecLeftProj i)
          = ∑ i : Fin D.m, ∑ j ∈ Finset.univ.filter (fun j : Fin n => f j = i),
              PropSplitK0.of (D.indecLeftProj (f j)) (D.isLeftProj_indecLeftProj (f j)) := by
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_const]
            apply Finset.sum_congr rfl; intro j hj
            rw [(Finset.mem_filter.mp hj).2]
        _ = ∑ j : Fin n, PropSplitK0.of (D.indecLeftProj (f j)) (D.isLeftProj_indecLeftProj (f j)) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hv_eq, hright_inv]
  have hleft_inv : ∀ x : PropSplitK0 (isLeftProj Γ), invFun (toFun x) = x := by
    let mk : FreeAddCommGroup (PropIsoClass (isLeftProj Γ)) →+ PropSplitK0 (isLeftProj Γ) :=
      QuotientAddGroup.mk' (propSplitRelations (isLeftProj Γ))
    have hmk : ∀ g, invFun (toFun (mk g)) = mk g := by
      intro g
      induction g using FreeAddCommGroup.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | of c =>
        obtain ⟨Q, hQ_eq, hQ⟩ := c.2
        have hc : c = propIsoClassOf Q hQ := Subtype.ext hQ_eq
        rw [hc]
        exact (hgen_in_range Q hQ).symm
      | neg c hc =>
        rw [map_neg, map_neg, map_neg, hc]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, ha, hb]
    intro x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (propSplitRelations (isLeftProj Γ)) x
    exact hmk g
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft_inv
      right_inv := hright_inv
      map_add' := map_add toFun }

end ProjectiveK0

/-! ### 3. Opposite bimodules, transition matrices, and trace identities -/

section BimoduleMatrices

open scoped BalancedTensorBimod

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- The opposite `Γᵐᵒᵖ`-bimodule `BimodOp B` of a `Γ`-bimodule `B`: left `Γᵐᵒᵖ`-action is the
original right `Γ`-action, and right `Γᵐᵒᵖ`-action (i.e. left `(Γᵐᵒᵖ)ᵐᵒᵖ`-action) is the original
left `Γ`-action. -/
structure BimodOp (B : Type u) where
  val : B

namespace BimodOp

variable {B : Type u} [AddCommGroup B]

instance : AddCommGroup (BimodOp B) :=
  (show BimodOp B ≃ B from ⟨BimodOp.val, BimodOp.mk, fun _ => rfl, fun _ => rfl⟩).addCommGroup

instance [Module k B] : Module k (BimodOp B) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg mk (one_smul k x.val)
  mul_smul c₁ c₂ x := congrArg mk (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg mk (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg mk (zero_smul k x.val)

instance [Module Γᵐᵒᵖ B] : Module Γᵐᵒᵖ (BimodOp B) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg mk (one_smul Γᵐᵒᵖ x.val)
  mul_smul r s x := congrArg mk (mul_smul r s x.val)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.val y.val)
  add_smul r s x := congrArg mk (add_smul r s x.val)
  zero_smul x := congrArg mk (zero_smul Γᵐᵒᵖ x.val)

instance [Module Γ B] : Module (Γᵐᵒᵖ)ᵐᵒᵖ (BimodOp B) where
  smul r x := ⟨r.unop.unop • x.val⟩
  one_smul x := congrArg mk (one_smul Γ x.val)
  mul_smul r s x := congrArg mk (mul_smul r.unop.unop s.unop.unop x.val)
  smul_zero _ := congrArg mk (smul_zero _)
  smul_add _ x y := congrArg mk (smul_add _ x.val y.val)
  add_smul _ _ x := congrArg mk (add_smul _ _ x.val)
  zero_smul x := congrArg mk (zero_smul Γ x.val)

instance [Module Γ B] [Module Γᵐᵒᵖ B] [SMulCommClass Γ Γᵐᵒᵖ B] :
    SMulCommClass Γᵐᵒᵖ (Γᵐᵒᵖ)ᵐᵒᵖ (BimodOp B) where
  smul_comm r s x := congrArg mk (smul_comm s.unop.unop r x.val).symm

instance [Module k B] [Module Γᵐᵒᵖ B] [IsScalarTower k Γᵐᵒᵖ B] :
    IsScalarTower k Γᵐᵒᵖ (BimodOp B) where
  smul_assoc c r x := congrArg mk (smul_assoc c r x.val)

instance [Module k B] [Module Γ B] [IsScalarTower k Γ B] :
    IsScalarTower k (Γᵐᵒᵖ)ᵐᵒᵖ (BimodOp B) where
  smul_assoc c r x := congrArg mk (by
    change (c • r).unop.unop • x.val = c • (r.unop.unop • x.val)
    exact smul_assoc c r.unop.unop x.val)

/-- `k`-linear equivalence `BimodOp B ≃ₗ[k] B`. -/
def equiv [Module k B] : BimodOp B ≃ₗ[k] B where
  toFun := BimodOp.val
  invFun := BimodOp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module k B] [Module.Finite k B] : Module.Finite k (BimodOp B) :=
  Module.Finite.equiv (equiv (k := k) (B := B)).symm

/-- `Γᵐᵒᵖ`-linear equivalence `BimodOp B ≃ₗ[Γᵐᵒᵖ] B`. -/
def equivLeftOp [Module Γᵐᵒᵖ B] : BimodOp B ≃ₗ[Γᵐᵒᵖ] B where
  toFun := BimodOp.val
  invFun := BimodOp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module Γᵐᵒᵖ B] [Module.Projective Γᵐᵒᵖ B] : Module.Projective Γᵐᵒᵖ (BimodOp B) :=
  Module.Projective.of_equiv (equivLeftOp (Γ := Γ) (B := B)).symm

instance [Module Γ B] [Module.Projective Γ B] : Module.Projective (Γᵐᵒᵖ)ᵐᵒᵖ (BimodOp B) := by
  obtain ⟨s₀, hs₀⟩ := Module.projective_def'.mp (inferInstance : Module.Projective Γ B)
  let eΓ : (Γᵐᵒᵖ)ᵐᵒᵖ ≃+* Γ :=
    { toFun := fun r => r.unop.unop
      invFun := fun r => MulOpposite.op (MulOpposite.op r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let p : (B →₀ (Γᵐᵒᵖ)ᵐᵒᵖ) →ₗ[(Γᵐᵒᵖ)ᵐᵒᵖ] BimodOp B :=
    { toFun := fun f => ⟨Finsupp.linearCombination Γ (id : B → B) (f.mapRange eΓ eΓ.map_zero)⟩
      map_add' := fun f g => by
        apply congrArg mk
        rw [Finsupp.mapRange_add (fun _ _ => eΓ.map_add _ _), map_add]
      map_smul' := fun r f => by
        apply congrArg mk
        change Finsupp.linearCombination Γ id ((r • f).mapRange eΓ eΓ.map_zero) =
          eΓ r • Finsupp.linearCombination Γ id (f.mapRange eΓ eΓ.map_zero)
        have hsm : (r • f).mapRange eΓ eΓ.map_zero = eΓ r • f.mapRange eΓ eΓ.map_zero := by
          ext b
          simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact eΓ.map_mul r (f b)
        rw [hsm, map_smul] }
  let s : BimodOp B →ₗ[(Γᵐᵒᵖ)ᵐᵒᵖ] (B →₀ (Γᵐᵒᵖ)ᵐᵒᵖ) :=
    { toFun := fun x => (s₀ x.val).mapRange eΓ.symm eΓ.symm.map_zero
      map_add' := fun x y => by
        change (s₀ (x.val + y.val)).mapRange eΓ.symm eΓ.symm.map_zero = _
        rw [map_add, Finsupp.mapRange_add (fun _ _ => eΓ.symm.map_add _ _)]
      map_smul' := fun r x => by
        change (s₀ (eΓ r • x.val)).mapRange eΓ.symm eΓ.symm.map_zero =
          r • (s₀ x.val).mapRange eΓ.symm eΓ.symm.map_zero
        rw [map_smul]
        ext b
        simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [eΓ.symm.map_mul, eΓ.symm_apply_apply] }
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext; intro x
    apply congrArg mk
    have hcomp : ((s₀ x.val).mapRange eΓ.symm eΓ.symm.map_zero).mapRange eΓ eΓ.map_zero = s₀ x.val := by
      ext b
      simp only [Finsupp.mapRange_apply]
      exact eΓ.apply_symm_apply ((s₀ x.val) b)
    change Finsupp.linearCombination Γ id
        (((s₀ x.val).mapRange eΓ.symm eΓ.symm.map_zero).mapRange eΓ eΓ.map_zero) = x.val
    rw [hcomp]
    exact LinearMap.congr_fun hs₀ x.val
  exact Module.Projective.of_split s p hps

/-- For any right `Γ`-module `P` (viewed as left `Γᵐᵒᵖ`-module) and `Γ`-bimodule `B`,
`BimodOp B ⊗_{Γᵐᵒᵖ} P ≃ₗ[Γᵐᵒᵖ] P ⊗_Γ B` via `b ⊗ p ↦ p ⊗ b`. -/
noncomputable def balancedTensorRightModuleEquiv
    {P : Type u} [AddCommGroup P] [Module k P] [Module Γᵐᵒᵖ P] [IsScalarTower k Γᵐᵒᵖ P]
    [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    letI := BalancedTensor.leftModule k Γᵐᵒᵖ (BimodOp B) P
    letI := BalancedTensor.rightModule k Γ P B
    BalancedTensor k Γᵐᵒᵖ (BimodOp B) P ≃ₗ[Γᵐᵒᵖ] BalancedTensor k Γ P B := by
  letI := BalancedTensor.leftModule k Γᵐᵒᵖ (BimodOp B) P
  letI := BalancedTensor.rightModule k Γ P B
  let bil1 : BimodOp B →ₗ[k] P →ₗ[k] BalancedTensor k Γ P B :=
    { toFun := fun b =>
        { toFun := fun p => BalancedTensor.tmul p b.val
          map_add' := fun p₁ p₂ => tmul_add_left p₁ p₂ b.val
          map_smul' := fun c p => tmul_smul_left c p b.val }
      map_add' := fun b₁ b₂ => LinearMap.ext fun p => tmul_add_right p b₁.val b₂.val
      map_smul' := fun c b => LinearMap.ext fun p => tmul_smul_right c p b.val }
  let toFunK : BalancedTensor k Γᵐᵒᵖ (BimodOp B) P →ₗ[k] BalancedTensor k Γ P B :=
    balancedLift bil1 fun b r p => by
      change BalancedTensor.tmul p (r.unop • b.val) = BalancedTensor.tmul (r • p) b.val
      rw [← tmul_balanced p r.unop b.val]
      rfl
  let bil2 : P →ₗ[k] B →ₗ[k] BalancedTensor k Γᵐᵒᵖ (BimodOp B) P :=
    { toFun := fun p =>
        { toFun := fun b => BalancedTensor.tmul (BimodOp.mk b) p
          map_add' := fun b₁ b₂ => tmul_add_left (BimodOp.mk b₁) (BimodOp.mk b₂) p
          map_smul' := fun c b => tmul_smul_left c (BimodOp.mk b) p }
      map_add' := fun p₁ p₂ => LinearMap.ext fun b => tmul_add_right (BimodOp.mk b) p₁ p₂
      map_smul' := fun c p => LinearMap.ext fun b => tmul_smul_right c (BimodOp.mk b) p }
  let invFunK : BalancedTensor k Γ P B →ₗ[k] BalancedTensor k Γᵐᵒᵖ (BimodOp B) P :=
    balancedLift bil2 fun p r b => by
      change BalancedTensor.tmul (BimodOp.mk b) (MulOpposite.op r • p) =
        BalancedTensor.tmul (BimodOp.mk (r • b)) p
      exact (tmul_balanced (k := k) (Γ := Γᵐᵒᵖ) (BimodOp.mk b) (MulOpposite.op r) p).symm
  exact
    { toFun := toFunK
      invFun := invFunK
      left_inv := fun x => by
        induction x using balancedTensor_inductionOn with
        | tmul b p => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun y => by
        induction y using balancedTensor_inductionOn with
        | tmul p b => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_add' := toFunK.map_add'
      map_smul' := fun r x => by
        induction x using balancedTensor_inductionOn with
        | tmul b p =>
          change toFunK (BalancedTensor.tmul (r • b) p) = r • toFunK (BalancedTensor.tmul b p)
          rfl
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

/-- For `Γ`-bimodules `X, Y`, `BimodOp Y ⊗_{Γᵐᵒᵖ} BimodOp X ≃ₗ[k] BimodOp (X ⊗_Γ Y)` compatibly
with both `Γᵐᵒᵖ`-actions. -/
noncomputable def balancedTensorEquiv
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] :
    letI := BalancedTensor.leftModule k Γ X Y
    letI := BalancedTensor.rightModule k Γ X Y
    letI := BalancedTensor.leftModule k Γᵐᵒᵖ (BimodOp Y) (BimodOp X)
    letI := BalancedTensor.rightModule k Γᵐᵒᵖ (BimodOp Y) (BimodOp X)
    BalancedTensor k Γᵐᵒᵖ (BimodOp Y) (BimodOp X) ≃ₗ[k] BimodOp (BalancedTensor k Γ X Y) := by
  letI := BalancedTensor.leftModule k Γ X Y
  letI := BalancedTensor.rightModule k Γ X Y
  let bil1 : BimodOp Y →ₗ[k] BimodOp X →ₗ[k] BimodOp (BalancedTensor k Γ X Y) :=
    { toFun := fun y =>
        { toFun := fun x => BimodOp.mk (BalancedTensor.tmul x.val y.val)
          map_add' := fun x₁ x₂ => congrArg BimodOp.mk (tmul_add_left x₁.val x₂.val y.val)
          map_smul' := fun c x => congrArg BimodOp.mk (tmul_smul_left c x.val y.val) }
      map_add' := fun y₁ y₂ => LinearMap.ext fun x => congrArg BimodOp.mk (tmul_add_right x.val y₁.val y₂.val)
      map_smul' := fun c y => LinearMap.ext fun x => congrArg BimodOp.mk (tmul_smul_right c x.val y.val) }
  let toFun : BalancedTensor k Γᵐᵒᵖ (BimodOp Y) (BimodOp X) →ₗ[k] BimodOp (BalancedTensor k Γ X Y) :=
    balancedLift bil1 fun y r x => congrArg BimodOp.mk (by
      change BalancedTensor.tmul x.val (r.unop • y.val) = BalancedTensor.tmul (r • x.val) y.val
      exact (tmul_balanced x.val r.unop y.val).symm)
  let bil2 : X →ₗ[k] Y →ₗ[k] BalancedTensor k Γᵐᵒᵖ (BimodOp Y) (BimodOp X) :=
    { toFun := fun x =>
        { toFun := fun y => BalancedTensor.tmul (BimodOp.mk y) (BimodOp.mk x)
          map_add' := fun y₁ y₂ => tmul_add_left (BimodOp.mk y₁) (BimodOp.mk y₂) (BimodOp.mk x)
          map_smul' := fun c y => tmul_smul_left c (BimodOp.mk y) (BimodOp.mk x) }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => tmul_add_right (BimodOp.mk y) (BimodOp.mk x₁) (BimodOp.mk x₂)
      map_smul' := fun c x => LinearMap.ext fun y => tmul_smul_right c (BimodOp.mk y) (BimodOp.mk x) }
  let invFun : BimodOp (BalancedTensor k Γ X Y) →ₗ[k] BalancedTensor k Γᵐᵒᵖ (BimodOp Y) (BimodOp X) :=
    (balancedLift bil2 fun x r y =>
      (tmul_balanced (k := k) (Γ := Γᵐᵒᵖ) (BimodOp.mk y) (MulOpposite.op r) (BimodOp.mk x)).symm).comp
      (BimodOp.equiv (k := k)).toLinearMap
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; rintro ⟨z⟩
    induction z using balancedTensor_inductionOn with
    | tmul x y => rfl
    | add a b ha hb =>
      change toFun (invFun (BimodOp.mk a + BimodOp.mk b)) = BimodOp.mk a + BimodOp.mk b
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
  · apply balancedTensor_linearMap_ext
    intro y x; rfl

end BimodOp

/-- A `Γ`-bimodule isomorphism (bijective `BimodHom`). -/
structure BimodEquiv (Γ : Type u) [Ring Γ]
    (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] where
  toFun : X → Y
  invFun : Y → X
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  map_add' : ∀ x₁ x₂, toFun (x₁ + x₂) = toFun x₁ + toFun x₂
  map_smul_left' : ∀ (r : Γ) (x : X), toFun (r • x) = r • toFun x
  map_smul_right' : ∀ (r : Γᵐᵒᵖ) (x : X), toFun (r • x) = r • toFun x

/-- The left transition matrix `leftMatrix D B` of a `Γ`-bimodule `B`: its `(i, j)` entry is
`dim_k ((L_i ⊗_Γ B) · p_j)`. -/
noncomputable def SplitData.leftMatrix [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    Matrix (Fin D.m) (Fin D.m) ℤ :=
  fun i j =>
    letI := BalancedTensor.rightModule k Γ (SplitSimpleRight D i) B
    (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p j)) : ℤ)

/-- The right transition matrix `rightMatrix D B := D.op.leftMatrix (BimodOp B)`. -/
noncomputable def SplitData.rightMatrix [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    Matrix (Fin D.m) (Fin D.m) ℤ :=
  D.op.leftMatrix (BimodOp B)

/-- Tensoring a finitely generated projective left `Γ`-module `Q` on the left by a finite-dim
left-projective `Γ`-bimodule `B` produces a finitely generated projective left `Γ`-module. -/
theorem balancedTensor_leftProjective [Module.Finite k Γ]
    {B Q : Type u} [AddCommGroup B] [AddCommGroup Q]
    [Module k B] [Module k Q] [Module Γ B] [Module Γᵐᵒᵖ B] [Module Γ Q]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [IsScalarTower k Γ Q]
    [Module.Finite k B] [Module.Projective Γ B]
    [Module.Finite Γ Q] [Module.Projective Γ Q] :
    letI := BalancedTensor.leftModule k Γ B Q
    Module.Projective Γ (BalancedTensor k Γ B Q) := by
  let _ := BalancedTensor.leftModule k Γ B Q
  obtain ⟨d, b, dual, hdual⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := Q)
  let s : BalancedTensor k Γ B Q →ₗ[Γ] (Fin d → B) :=
    { toFun := fun z c =>
        balancedLift
          { toFun := fun x =>
              { toFun := fun q => MulOpposite.op (dual c q) • x
                map_add' := fun q₁ q₂ => by rw [map_add, MulOpposite.op_add, add_smul]
                map_smul' := fun a q => by
                  change MulOpposite.op (dual c (a • q)) • x = a • (MulOpposite.op (dual c q) • x)
                  rw [← algebraMap_smul Γ a q, map_smul, smul_eq_mul,
                    Algebra.commutes a (dual c q), MulOpposite.op_mul, mul_smul]
                  change (algebraMap k Γᵐᵒᵖ a) • (MulOpposite.op (dual c q) • x) = _
                  exact algebraMap_smul Γᵐᵒᵖ a _ }
            map_add' := fun x₁ x₂ => LinearMap.ext fun q => smul_add _ x₁ x₂
            map_smul' := fun a x => LinearMap.ext fun q => smul_comm _ a x }
          (fun x r q => by
            change MulOpposite.op (dual c q) • (MulOpposite.op r • x) =
              MulOpposite.op (dual c (r • q)) • x
            rw [map_smul, smul_eq_mul, MulOpposite.op_mul, smul_smul])
          z
      map_add' := fun z₁ z₂ => by funext c; exact map_add _ z₁ z₂
      map_smul' := fun r z => by
        funext c
        induction z using balancedTensor_inductionOn with
        | tmul x q =>
          change MulOpposite.op (dual c q) • (r • x) = r • (MulOpposite.op (dual c q) • x)
          exact (smul_comm r (MulOpposite.op (dual c q)) x).symm
        | add z₁ z₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂]
          simp only [Pi.smul_apply, map_add, smul_add] }
  let r : (Fin d → B) →ₗ[Γ] BalancedTensor k Γ B Q :=
    { toFun := fun v => ∑ c : Fin d, BalancedTensor.tmul (v c) (b c)
      map_add' := fun v w => by simp [tmul_add_left, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, Finset.smul_sum]
        rfl }
  have hrs : r.comp s = LinearMap.id := by
    apply LinearMap.ext; intro z
    induction z using balancedTensor_inductionOn with
    | tmul x q =>
      change ∑ c : Fin d, BalancedTensor.tmul (MulOpposite.op (dual c q) • x) (b c) =
        BalancedTensor.tmul x q
      simp_rw [tmul_balanced]
      have hsum : ∀ (S : Finset (Fin d)),
          ∑ c ∈ S, BalancedTensor.tmul (k := k) (Γ := Γ) x ((dual c q) • b c) =
            BalancedTensor.tmul (k := k) (Γ := Γ) x (∑ c ∈ S, (dual c q) • b c) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [tmul_zero_right]
        | cons c S hc ih => rw [Finset.sum_cons, Finset.sum_cons, ih, tmul_add_right]
      rw [hsum, hdual q]
    | add z₁ z₂ h₁ h₂ =>
      change r (s (z₁ + z₂)) = z₁ + z₂
      rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
  have : Module.Projective Γ (Fin d → B) :=
    Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype Γ (Fin d) (fun _ => B))
  exact Module.Projective.of_split s r hrs

/-- For any finite-dimensional right `Γ`-module `M`, finite family `F : Fin n → Type u` of left
`Γ`-modules, `M ⊗_Γ (∀ c, F c) ≃ₗ[k] ∀ c, M ⊗_Γ F c`. -/
noncomputable def balancedTensorPiRight {n : ℕ}
    {M : Type u} [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
    (F : Fin n → Type u) [∀ c, AddCommGroup (F c)] [∀ c, Module k (F c)]
    [∀ c, Module Γ (F c)] [∀ c, IsScalarTower k Γ (F c)] :
    BalancedTensor k Γ M (∀ c : Fin n, F c) ≃ₗ[k] ∀ c : Fin n, BalancedTensor k Γ M (F c) := by
  let proj (c : Fin n) : BalancedTensor k Γ M (∀ j, F j) →ₗ[k] BalancedTensor k Γ M (F c) :=
    balancedMap LinearMap.id (LinearMap.proj c) (fun _ _ => rfl) (fun _ _ => rfl)
  let incl (c : Fin n) : BalancedTensor k Γ M (F c) →ₗ[k] BalancedTensor k Γ M (∀ j, F j) :=
    balancedMap LinearMap.id (LinearMap.single k F c) (fun _ _ => rfl) (fun r x => by
      funext j
      by_cases hj : j = c
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj])
  let toFun : BalancedTensor k Γ M (∀ c, F c) →ₗ[k] ∀ c, BalancedTensor k Γ M (F c) :=
    LinearMap.pi proj
  let invFun : (∀ c, BalancedTensor k Γ M (F c)) →ₗ[k] BalancedTensor k Γ M (∀ c, F c) :=
    { toFun := fun v => ∑ c : Fin n, incl c (v c)
      map_add' := fun v w => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [map_smul, Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext; intro v
    funext c
    change proj c (∑ j : Fin n, incl j (v j)) = v c
    rw [map_sum, Finset.sum_eq_single c]
    · induction v c using balancedTensor_inductionOn with
      | tmul m x =>
        change BalancedTensor.tmul m (Pi.single c x c) = BalancedTensor.tmul m x
        rw [Pi.single_eq_same]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    · intro j _ hjc
      induction v j using balancedTensor_inductionOn with
      | tmul m x =>
        change BalancedTensor.tmul m (Pi.single j x c) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hjc)]
        exact tmul_zero_right m
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · apply balancedTensor_linearMap_ext
    intro m v
    change (∑ c : Fin n, BalancedTensor.tmul (k := k) (Γ := Γ) m (Pi.single c (v c))) =
      BalancedTensor.tmul (k := k) (Γ := Γ) m v
    have hsum : ∀ (S : Finset (Fin n)),
        ∑ c ∈ S, BalancedTensor.tmul (k := k) (Γ := Γ) m (Pi.single c (v c)) =
          BalancedTensor.tmul (k := k) (Γ := Γ) m (∑ c ∈ S, Pi.single c (v c)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [tmul_zero_right]
      | cons c S hc ih => rw [Finset.sum_cons, Finset.sum_cons, ih, tmul_add_right]
    rw [hsum]
    congr 1
    funext c
    rw [Finset.sum_apply, Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [Pi.single_eq_of_ne (Ne.symm hjc)]
    · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Key dimension formula: for any finite-dim right `Γ`-module `M`, left-projective `Γ`-bimodule
`B`, and `j : Fin D.m`,
`dim_k ((M ⊗_Γ B) · p_j) = ∑ r, dim_k (M · p_r) * dim_k ((L_r ⊗_Γ B) · p_j)`. -/
theorem SplitData.finrank_rightPeirce_balancedTensor [Module.Finite k Γ] (D : SplitData k Γ)
    {M B : Type u} [AddCommGroup M] [AddCommGroup B]
    [Module k M] [Module k B] [Module Γᵐᵒᵖ M] [Module Γ B] [Module Γᵐᵒᵖ B]
    [IsScalarTower k Γᵐᵒᵖ M] [SMulCommClass Γ Γᵐᵒᵖ B]
    [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k M] [Module.Finite k B] [Module.Projective Γ B]
    (j : Fin D.m) :
    letI := BalancedTensor.rightModule k Γ M B
    (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ M B) (D.p j)) : ℤ) =
      ∑ r : Fin D.m,
        (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p r)) : ℤ) *
          D.leftMatrix B r j := by
  have : IsNoetherianRing Γ := IsNoetherianRing.of_finite k Γ
  have : Module.Finite Γ (Ideal.span {D.p j} : Ideal Γ) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (D.p j))
  have : Module.Projective Γ (Ideal.span {D.p j} : Ideal Γ) := (D.p_idem j).projective_span_singleton
  have : Module.Finite k (BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ)) := inferInstance
  have : Module.Finite Γ (BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ)) :=
    Module.Finite.of_restrictScalars_finite k Γ _
  have : Module.Projective Γ (BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ)) :=
    balancedTensor_leftProjective
  obtain ⟨n, f, ⟨eQ⟩⟩ := D.exists_iso_pi_indecLeftProj
    (BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ))
  have hdim_any : ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module Γᵐᵒᵖ N]
      [IsScalarTower k Γᵐᵒᵖ N] [Module.Finite k N],
      Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ N B) (D.p j)) =
        ∑ c : Fin n, Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := N) (D.p (f c))) := by
    intro N _ _ _ _ _
    let e1 := (balancedTensorSpanSingletonEquivRightPeirce (k := k) (Γ := Γ)
      (M := BalancedTensor k Γ N B) (D.p j) (D.p_idem j)).symm
    let e2 := balancedAssoc (k := k) (Γ := Γ) (X := N) (Y := B) (Z := (Ideal.span {D.p j} : Ideal Γ))
    let eQk : BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ) ≃ₗ[k]
        (∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ)) :=
      { toFun := eQ
        invFun := eQ.symm
        left_inv := eQ.left_inv
        right_inv := eQ.right_inv
        map_add' := eQ.map_add'
        map_smul' := fun a x => by
          change eQ (a • x) = a • eQ x
          rw [← algebraMap_smul Γ a x, ← algebraMap_smul Γ a (eQ x)]
          exact eQ.map_smul (algebraMap k Γ a) x }
    let e3 : BalancedTensor k Γ N (BalancedTensor k Γ B (Ideal.span {D.p j} : Ideal Γ)) ≃ₗ[k]
        BalancedTensor k Γ N (∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ)) :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eQk.toLinearMap (fun _ _ => rfl) (fun r x => eQ.map_smul r x))
        (balancedMap LinearMap.id eQk.symm.toLinearMap (fun _ _ => rfl) (fun r y => eQ.symm.map_smul r y))
        (by
          apply balancedTensor_linearMap_ext; intro x y
          change BalancedTensor.tmul x (eQ (eQ.symm y)) = BalancedTensor.tmul x y
          rw [eQ.apply_symm_apply])
        (by
          apply balancedTensor_linearMap_ext; intro x y
          change BalancedTensor.tmul x (eQ.symm (eQ y)) = BalancedTensor.tmul x y
          rw [eQ.symm_apply_apply])
    let e4 := balancedTensorPiRight (k := k) (Γ := Γ) (M := N)
      (fun c : Fin n => (Ideal.span {D.p (f c)} : Ideal Γ))
    let e5 : (∀ c : Fin n, BalancedTensor k Γ N (Ideal.span {D.p (f c)} : Ideal Γ)) ≃ₗ[k]
        (∀ c : Fin n, SplitSimpleRight.rightPeirce (k := k) (M := N) (D.p (f c))) :=
      LinearEquiv.piCongrRight fun c =>
        balancedTensorSpanSingletonEquivRightPeirce (k := k) (Γ := Γ) (M := N) (D.p (f c)) (D.p_idem (f c))
    have eAll := (((e1.trans e2).trans e3).trans e4).trans e5
    rw [eAll.finrank_eq, Module.finrank_pi_fintype]
  have hM := hdim_any M
  have hLr : ∀ r : Fin D.m,
      D.leftMatrix B r j = (Finset.univ.filter (fun c : Fin n => f c = r)).card := fun r => by
    unfold SplitData.leftMatrix
    rw [hdim_any (SplitSimpleRight D r)]
    simp_rw [SplitSimpleRight.finrank_rightPeirce_simpleRight D r]
    simp only [Finset.sum_boole]
    exact congrArg (fun s : Finset (Fin n) => (s.card : ℤ)) (Finset.filter_congr fun _ _ => eq_comm)
  rw [hM]
  simp_rw [hLr]
  push_cast
  calc (∑ c : Fin n, (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p (f c))) : ℤ))
      = ∑ r : Fin D.m, ∑ c ∈ Finset.univ.filter (fun c : Fin n => f c = r),
          (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p (f c))) : ℤ) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ r : Fin D.m, (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p r)) : ℤ) *
          ((Finset.univ.filter (fun c : Fin n => f c = r)).card : ℤ) := by
        apply Finset.sum_congr rfl; intro r _
        have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Fin n => f c = r),
            (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p (f c))) : ℤ) =
            ∑ _c ∈ Finset.univ.filter (fun c : Fin n => f c = r),
            (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p r)) : ℤ) :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Multiplicativity of `leftMatrix`: `leftMatrix D (B₁ ⊗_Γ B₂) = leftMatrix D B₁ * leftMatrix D B₂`. -/
theorem SplitData.leftMatrix_balancedTensor [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₁] [Module.Finite k B₂] [Module.Projective Γ B₂] :
    D.leftMatrix (BalancedTensor k Γ B₁ B₂) = D.leftMatrix B₁ * D.leftMatrix B₂ := by
  ext i j
  rw [Matrix.mul_apply]
  let eAssoc := (balancedAssoc (k := k) (Γ := Γ) (X := SplitSimpleRight D i) (Y := B₁) (Z := B₂)).symm
  have heAssoc_right : ∀ (r : Γᵐᵒᵖ) (z : BalancedTensor k Γ (SplitSimpleRight D i) (BalancedTensor k Γ B₁ B₂)),
      eAssoc (r • z) = r • eAssoc z := by
    intro r z
    induction z using balancedTensor_inductionOn with
    | tmul m w =>
      induction w using balancedTensor_inductionOn with
      | tmul b₁ b₂ => rfl
      | add w₁ w₂ h₁ h₂ =>
        rw [tmul_add_right, smul_add, map_add, h₁, h₂, map_add, smul_add]
    | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  let ePeirce : SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) (BalancedTensor k Γ B₁ B₂)) (D.p j) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (BalancedTensor k Γ (SplitSimpleRight D i) B₁) B₂) (D.p j) :=
    { toFun := fun v => ⟨eAssoc v.1, by
        obtain ⟨z, hz⟩ := v.2
        refine ⟨eAssoc z, ?_⟩
        change MulOpposite.op (D.p j) • eAssoc z = eAssoc v.1
        rw [← heAssoc_right]; exact congrArg eAssoc hz⟩
      invFun := fun w => ⟨eAssoc.symm w.1, by
        obtain ⟨z, hz⟩ := w.2
        refine ⟨eAssoc.symm z, ?_⟩
        apply eAssoc.injective
        change eAssoc (MulOpposite.op (D.p j) • eAssoc.symm z) = eAssoc (eAssoc.symm w.1)
        rw [heAssoc_right, eAssoc.apply_symm_apply, eAssoc.apply_symm_apply]
        exact hz⟩
      left_inv := fun v => Subtype.ext (eAssoc.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (eAssoc.apply_symm_apply w.1)
      map_add' := fun v₁ v₂ => Subtype.ext (eAssoc.map_add v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (eAssoc.map_smul c v.1) }
  change (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) (BalancedTensor k Γ B₁ B₂)) (D.p j)) : ℤ) = _
  rw [ePeirce.finrank_eq]
  exact D.finrank_rightPeirce_balancedTensor (M := BalancedTensor k Γ (SplitSimpleRight D i) B₁) (B := B₂) j

/-- Invariance of `leftMatrix` under bimodule isomorphisms. -/
theorem SplitData.leftMatrix_of_bimodEquiv [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    (e : BimodEquiv Γ B₁ B₂) :
    D.leftMatrix B₁ = D.leftMatrix B₂ := by
  ext i j
  let ek : B₁ ≃ₗ[k] B₂ :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add'
      map_smul' := fun c x => by
        change e.toFun (c • x) = c • e.toFun x
        rw [← algebraMap_smul Γ c x, ← algebraMap_smul Γ c (e.toFun x)]
        exact e.map_smul_left' (algebraMap k Γ c) x }
  have heinv_left : ∀ (r : Γ) (y : B₂), e.invFun (r • y) = r • e.invFun y := fun r y => by
    apply e.left_inv.injective
    rw [e.right_inv, e.map_smul_left', e.right_inv]
  let eTens : BalancedTensor k Γ (SplitSimpleRight D i) B₁ ≃ₗ[k]
      BalancedTensor k Γ (SplitSimpleRight D i) B₂ :=
    LinearEquiv.ofLinearMap
      (balancedMap LinearMap.id ek.toLinearMap (fun _ _ => rfl) e.map_smul_left')
      (balancedMap LinearMap.id ek.symm.toLinearMap (fun _ _ => rfl) heinv_left)
      (by
        apply balancedTensor_linearMap_ext; intro m y
        change BalancedTensor.tmul m (e.toFun (e.invFun y)) = BalancedTensor.tmul m y
        rw [e.right_inv])
      (by
        apply balancedTensor_linearMap_ext; intro m x
        change BalancedTensor.tmul m (e.invFun (e.toFun x)) = BalancedTensor.tmul m x
        rw [e.left_inv])
  have heTens_right : ∀ (r : Γᵐᵒᵖ) (z : BalancedTensor k Γ (SplitSimpleRight D i) B₁),
      eTens (r • z) = r • eTens z := by
    intro r z
    induction z using balancedTensor_inductionOn with
    | tmul m b =>
      change BalancedTensor.tmul m (e.toFun (r • b)) = BalancedTensor.tmul m (r • e.toFun b)
      rw [e.map_smul_right']
    | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
  let ePeirce : SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B₁) (D.p j) ≃ₗ[k]
      SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B₂) (D.p j) :=
    { toFun := fun v => ⟨eTens v.1, by
        obtain ⟨z, hz⟩ := v.2
        refine ⟨eTens z, ?_⟩
        change MulOpposite.op (D.p j) • eTens z = eTens v.1
        rw [← heTens_right]; exact congrArg eTens hz⟩
      invFun := fun w => ⟨eTens.symm w.1, by
        obtain ⟨z, hz⟩ := w.2
        refine ⟨eTens.symm z, ?_⟩
        apply eTens.injective
        change eTens (MulOpposite.op (D.p j) • eTens.symm z) = eTens (eTens.symm w.1)
        rw [heTens_right, eTens.apply_symm_apply, eTens.apply_symm_apply]
        exact hz⟩
      left_inv := fun v => Subtype.ext (eTens.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (eTens.apply_symm_apply w.1)
      map_add' := fun v₁ v₂ => Subtype.ext (eTens.map_add v₁.1 v₂.1)
      map_smul' := fun c v => Subtype.ext (eTens.map_smul c v.1) }
  exact congrArg Nat.cast ePeirce.finrank_eq

/-- Invariance of `rightMatrix` under bimodule isomorphisms. -/
theorem SplitData.rightMatrix_of_bimodEquiv [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    (e : BimodEquiv Γ B₁ B₂) :
    D.rightMatrix B₁ = D.rightMatrix B₂ :=
  D.op.leftMatrix_of_bimodEquiv
    { toFun := fun x => BimodOp.mk (e.toFun x.val)
      invFun := fun y => BimodOp.mk (e.invFun y.val)
      left_inv := fun x => congrArg BimodOp.mk (e.left_inv x.val)
      right_inv := fun y => congrArg BimodOp.mk (e.right_inv y.val)
      map_add' := fun x₁ x₂ => congrArg BimodOp.mk (e.map_add' x₁.val x₂.val)
      map_smul_left' := fun r x => congrArg BimodOp.mk (e.map_smul_right' r x.val)
      map_smul_right' := fun r x => congrArg BimodOp.mk (e.map_smul_left' r.unop.unop x.val) }

/-- Additivity of `leftMatrix` on binary products. -/
theorem SplitData.leftMatrix_prod [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₁] [Module.Finite k B₂] :
    D.leftMatrix (B₁ × B₂) = D.leftMatrix B₁ + D.leftMatrix B₂ := by
  ext i j
  let e := balancedTensorProdRight (k := k) (Γ := Γ) (M := SplitSimpleRight D i) (N₁ := B₁) (N₂ := B₂)
  have he_right : ∀ (r : Γᵐᵒᵖ) (z : BalancedTensor k Γ (SplitSimpleRight D i) (B₁ × B₂)),
      e (r • z) = (r • (e z).1, r • (e z).2) := by
    intro r z
    induction z using balancedTensor_inductionOn with
    | tmul m b => rfl
    | add z₁ z₂ h₁ h₂ =>
      rw [smul_add, map_add, h₁, h₂, map_add]
      ext <;> simp [smul_add]
  let ePeirce : SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) (B₁ × B₂)) (D.p j) ≃ₗ[k]
      (SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ (SplitSimpleRight D i) B₁) (D.p j) ×
       SplitSimpleRight.rightPeirce (k := k) (M := BalancedTensor k Γ (SplitSimpleRight D i) B₂) (D.p j)) :=
    { toFun := fun v =>
        (⟨(e v.1).1, by
          obtain ⟨z, hz⟩ := v.2
          refine ⟨(e z).1, ?_⟩
          change MulOpposite.op (D.p j) • (e z).1 = (e v.1).1
          exact (congrArg Prod.fst (he_right (MulOpposite.op (D.p j)) z)).symm.trans
            (congrArg (fun u => (e u).1) hz)⟩,
         ⟨(e v.1).2, by
          obtain ⟨z, hz⟩ := v.2
          refine ⟨(e z).2, ?_⟩
          change MulOpposite.op (D.p j) • (e z).2 = (e v.1).2
          exact (congrArg Prod.snd (he_right (MulOpposite.op (D.p j)) z)).symm.trans
            (congrArg (fun u => (e u).2) hz)⟩)
      invFun := fun p => ⟨e.symm (p.1.1, p.2.1), by
        obtain ⟨z₁, hz₁⟩ := p.1.2
        obtain ⟨z₂, hz₂⟩ := p.2.2
        refine ⟨e.symm (z₁, z₂), ?_⟩
        apply e.injective
        change e (MulOpposite.op (D.p j) • e.symm (z₁, z₂)) = e (e.symm (p.1.1, p.2.1))
        rw [he_right, e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext hz₁ hz₂⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun p => Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (p.1.1, p.2.1))))
      map_add' := fun v₁ v₂ => Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.map_add v₁.1 v₂.1)))
        (Subtype.ext (congrArg Prod.snd (e.map_add v₁.1 v₂.1)))
      map_smul' := fun c v => Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.map_smul c v.1)))
        (Subtype.ext (congrArg Prod.snd (e.map_smul c v.1))) }
  change (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) (B₁ × B₂)) (D.p j)) : ℤ) = _
  rw [ePeirce.finrank_eq, Module.finrank_prod, Nat.cast_add]
  rfl

/-- Additivity of `rightMatrix` on binary products. -/
theorem SplitData.rightMatrix_prod [Module.Finite k Γ] (D : SplitData k Γ)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module k B₁] [Module k B₂] [Module Γ B₁] [Module Γᵐᵒᵖ B₁] [Module Γ B₂] [Module Γᵐᵒᵖ B₂]
    [SMulCommClass Γ Γᵐᵒᵖ B₁] [IsScalarTower k Γ B₁] [IsScalarTower k Γᵐᵒᵖ B₁]
    [SMulCommClass Γ Γᵐᵒᵖ B₂] [IsScalarTower k Γ B₂] [IsScalarTower k Γᵐᵒᵖ B₂]
    [Module.Finite k B₁] [Module.Finite k B₂] :
    D.rightMatrix (B₁ × B₂) = D.rightMatrix B₁ + D.rightMatrix B₂ := by
  let e : BimodEquiv Γᵐᵒᵖ (BimodOp (B₁ × B₂)) (BimodOp B₁ × BimodOp B₂) :=
    { toFun := fun x => (BimodOp.mk x.val.1, BimodOp.mk x.val.2)
      invFun := fun p => BimodOp.mk (p.1.val, p.2.val)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul_left' := fun _ _ => rfl
      map_smul_right' := fun _ _ => rfl }
  unfold SplitData.rightMatrix
  rw [D.op.leftMatrix_of_bimodEquiv e, D.op.leftMatrix_prod]
  rfl

/-- Additivity of `leftMatrix` on finite products `∀ c : Fin n, F c`. -/
theorem SplitData.leftMatrix_pi [Module.Finite k Γ] (D : SplitData k Γ) {n : ℕ}
    (F : Fin n → Type u) [∀ c, AddCommGroup (F c)] [∀ c, Module k (F c)]
    [∀ c, Module Γ (F c)] [∀ c, Module Γᵐᵒᵖ (F c)]
    [∀ c, SMulCommClass Γ Γᵐᵒᵖ (F c)] [∀ c, IsScalarTower k Γ (F c)]
    [∀ c, IsScalarTower k Γᵐᵒᵖ (F c)] [∀ c, Module.Finite k (F c)] :
    D.leftMatrix (∀ c : Fin n, F c) = ∑ c : Fin n, D.leftMatrix (F c) := by
  induction n with
  | zero =>
    ext i j
    have hsum0 : (∑ c : Fin 0, D.leftMatrix (F c)) i j = 0 := by simp
    rw [hsum0]
    change (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) (∀ c : Fin 0, F c)) (D.p j)) : ℤ) = 0
    have hsub : Subsingleton (BalancedTensor k Γ (SplitSimpleRight D i) (∀ c : Fin 0, F c)) := by
      refine ⟨fun x y => ?_⟩
      have h0 : ∀ z : BalancedTensor k Γ (SplitSimpleRight D i) (∀ c : Fin 0, F c), z = 0 := by
        intro z
        induction z using balancedTensor_inductionOn with
        | tmul m v =>
          have hv : v = 0 := Subsingleton.elim v 0
          rw [hv, tmul_zero_right]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [h0 x, h0 y]
    have : Subsingleton (SplitSimpleRight.rightPeirce (k := k)
        (M := BalancedTensor k Γ (SplitSimpleRight D i) (∀ c : Fin 0, F c)) (D.p j)) := inferInstance
    simp [Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    let F' : Fin n → Type u := fun c => F c.castSucc
    let e : BimodEquiv Γ (∀ c : Fin (n + 1), F c) ((∀ c : Fin n, F' c) × F (Fin.last n)) :=
      { toFun := fun v => (fun c => v c.castSucc, v (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => by
          funext c
          refine Fin.lastCases ?_ (fun i => ?_) c <;> simp
        right_inv := fun ⟨a, b⟩ => Prod.ext (by funext i; simp) (by simp)
        map_add' := fun _ _ => rfl
        map_smul_left' := fun _ _ => rfl
        map_smul_right' := fun _ _ => rfl }
    rw [D.leftMatrix_of_bimodEquiv e, D.leftMatrix_prod, ih F', Fin.sum_univ_castSucc]

/-- Additivity of `rightMatrix` on finite products `∀ c : Fin n, F c`. -/
theorem SplitData.rightMatrix_pi [Module.Finite k Γ] (D : SplitData k Γ) {n : ℕ}
    (F : Fin n → Type u) [∀ c, AddCommGroup (F c)] [∀ c, Module k (F c)]
    [∀ c, Module Γ (F c)] [∀ c, Module Γᵐᵒᵖ (F c)]
    [∀ c, SMulCommClass Γ Γᵐᵒᵖ (F c)] [∀ c, IsScalarTower k Γ (F c)]
    [∀ c, IsScalarTower k Γᵐᵒᵖ (F c)] [∀ c, Module.Finite k (F c)] :
    D.rightMatrix (∀ c : Fin n, F c) = ∑ c : Fin n, D.rightMatrix (F c) := by
  let e : BimodEquiv Γᵐᵒᵖ (BimodOp (∀ c : Fin n, F c)) (∀ c : Fin n, BimodOp (F c)) :=
    { toFun := fun x c => BimodOp.mk (x.val c)
      invFun := fun v => BimodOp.mk (fun c => (v c).val)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul_left' := fun _ _ => rfl
      map_smul_right' := fun _ _ => rfl }
  unfold SplitData.rightMatrix
  rw [D.op.leftMatrix_of_bimodEquiv e, D.op.leftMatrix_pi (fun c => BimodOp (F c))]
  rfl

/-- The induced endomorphism `Φl : K₀^sp(proj Γ) →ₗ[ℤ] K₀^sp(proj Γ)` given by `B ⊗_Γ -`. -/
noncomputable def SplitData.leftProjEnd [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    letI := IsNoetherianRing.of_finite k Γ
    PropSplitK0 (isLeftProj Γ) →ₗ[ℤ] PropSplitK0 (isLeftProj Γ) :=
  letI := IsNoetherianRing.of_finite k Γ
  let e := D.leftProjK0Equiv.toIntLinearEquiv
  e.symm.toLinearMap.comp ((D.leftMatrix B).mulVecLin.comp e.toLinearMap)

/-- The trace of `leftProjEnd D B` equals `Matrix.trace (D.leftMatrix B)`. -/
theorem SplitData.trace_leftProjEnd [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    letI := IsNoetherianRing.of_finite k Γ
    LinearMap.trace ℤ (PropSplitK0 (isLeftProj Γ)) (D.leftProjEnd B) =
      Matrix.trace (D.leftMatrix B) := by
  let _ := IsNoetherianRing.of_finite k Γ
  let e : PropSplitK0 (isLeftProj Γ) ≃ₗ[ℤ] (Fin D.m → ℤ) := D.leftProjK0Equiv.toIntLinearEquiv
  change LinearMap.trace ℤ (PropSplitK0 (isLeftProj Γ))
      (e.symm.conj (D.leftMatrix B).mulVecLin) = _
  rw [LinearMap.trace_conj' (D.leftMatrix B).mulVecLin e.symm]
  rw [LinearMap.trace_eq_matrix_trace ℤ (Pi.basisFun ℤ (Fin D.m))]
  congr 1
  ext r s
  simp [Matrix.mulVec_single]

/-- `leftProjEnd D B` sends `[Q]` to `[B ⊗_Γ Q]` for every finitely generated projective left
`Γ`-module `Q`. -/
theorem SplitData.leftProjEnd_of [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    (Q : LeftMod Γ)
    (hQ : letI := IsNoetherianRing.of_finite k Γ; isLeftProj Γ Q) :
    letI := IsNoetherianRing.of_finite k Γ
    ∃ (BQ : LeftMod Γ) (hBQ : isLeftProj Γ BQ),
      (letI : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
       letI := BalancedTensor.leftModule k Γ B Q.obj
       Nonempty (BQ.obj ≅ ModuleCat.of Γ (BalancedTensor k Γ B Q.obj))) ∧
      D.leftProjEnd B (PropSplitK0.of Q hQ) = PropSplitK0.of BQ hBQ := by
  let _ := IsNoetherianRing.of_finite k Γ
  let _ : Module k Q.obj := Module.compHom Q.obj (algebraMap k Γ)
  have : IsScalarTower k Γ Q.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k Γ c) • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k Q.obj := Module.Finite.trans Γ Q.obj
  have : Module.Projective Γ Q.obj := module_projective_of_fgModuleCat_projective Q hQ
  have : Module.Finite k (BalancedTensor k Γ B Q.obj) := inferInstance
  have : Module.Finite Γ (BalancedTensor k Γ B Q.obj) :=
    Module.Finite.of_restrictScalars_finite k Γ _
  have : Module.Projective Γ (BalancedTensor k Γ B Q.obj) := balancedTensor_leftProjective
  let BQ : LeftMod Γ := FGModuleCat.of Γ (BalancedTensor k Γ B Q.obj)
  have hBQ : isLeftProj Γ BQ := fgModuleCat_projective_of_module_projective BQ
  refine ⟨BQ, hBQ, ⟨Iso.refl _⟩, ?_⟩
  apply D.leftProjK0Equiv.injective
  funext i
  have hLhs : D.leftProjK0Equiv ((D.leftProjEnd B) (PropSplitK0.of Q hQ)) i =
      ((D.leftMatrix B).mulVec (D.leftProjK0Equiv (PropSplitK0.of Q hQ))) i := by
    simp [SplitData.leftProjEnd]
  rw [hLhs]
  obtain ⟨n, f, ⟨eQ⟩⟩ := D.exists_iso_pi_indecLeftProj Q.obj
  have heval_coord : ∀ (X : LeftMod Γ) (hX : isLeftProj Γ X) (r : Fin D.m),
      D.leftProjK0Equiv (PropSplitK0.of X hX) r =
        letI : Module k X.obj := Module.compHom X.obj (algebraMap k Γ)
        (Module.finrank k (BalancedTensor k Γ (SplitSimpleRight D r) X.obj) : ℤ) := by
    intro X hX r
    simp only [SplitData.leftProjK0Equiv, PropSplitK0.of, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    erw [QuotientAddGroup.lift_mk, FreeAddCommGroup.lift_apply_of]
    have hspec := (propIsoClassOf X hX).2.choose_spec
    have hiso_small : Nonempty (((equivSmallModel.{u} (LeftMod Γ)).functor.obj X) ≅
        ((equivSmallModel.{u} (LeftMod Γ)).functor.obj (propIsoClassOf X hX).2.choose)) :=
      Quotient.exact hspec.1
    let e := (equivSmallModel.{u} (LeftMod Γ)).fullyFaithfulFunctor.preimageIso hiso_small.some
    let _ : Module k X.obj := Module.compHom X.obj (algebraMap k Γ)
    let _ : Module k (propIsoClassOf X hX).2.choose.obj :=
      Module.compHom (propIsoClassOf X hX).2.choose.obj (algebraMap k Γ)
    let eLin : X.obj ≃ₗ[k] (propIsoClassOf X hX).2.choose.obj :=
      { toFun := e.hom.hom.hom
        invFun := e.inv.hom.hom
        left_inv := fun x => congrArg (fun h : X ⟶ X => h.hom.hom x) e.hom_inv_id
        right_inv := fun y => congrArg (fun h => h.hom.hom y) e.inv_hom_id
        map_add' := e.hom.hom.hom.map_add'
        map_smul' := fun c x => e.hom.hom.hom.map_smul' (algebraMap k Γ c) x }
    let eTens : BalancedTensor k Γ (SplitSimpleRight D r) X.obj ≃ₗ[k]
        BalancedTensor k Γ (SplitSimpleRight D r) (propIsoClassOf X hX).2.choose.obj :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eLin.toLinearMap (fun _ _ => rfl) (fun s x => e.hom.hom.hom.map_smul' s x))
        (balancedMap LinearMap.id eLin.symm.toLinearMap (fun _ _ => rfl) (fun s y => e.inv.hom.hom.map_smul' s y))
        (by
          apply balancedTensor_linearMap_ext; intro m y
          change BalancedTensor.tmul m (eLin (eLin.symm y)) = BalancedTensor.tmul m y
          rw [eLin.apply_symm_apply])
        (by
          apply balancedTensor_linearMap_ext; intro m x
          change BalancedTensor.tmul m (eLin.symm (eLin x)) = BalancedTensor.tmul m x
          rw [eLin.symm_apply_apply])
    exact (congrArg Nat.cast eTens.finrank_eq).symm
  have hQ_coord : ∀ r : Fin D.m,
      D.leftProjK0Equiv (PropSplitK0.of Q hQ) r =
        (Finset.univ.filter (fun c : Fin n => f c = r)).card := fun r => by
    rw [heval_coord Q hQ r]
    let eQk : Q.obj ≃ₗ[k] ∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ) :=
      { toFun := eQ
        invFun := eQ.symm
        left_inv := eQ.left_inv
        right_inv := eQ.right_inv
        map_add' := eQ.map_add'
        map_smul' := fun a x => by
          change eQ ((algebraMap k Γ a) • x) = a • eQ x
          rw [eQ.map_smul, algebraMap_smul] }
    let e1 : BalancedTensor k Γ (SplitSimpleRight D r) Q.obj ≃ₗ[k]
        BalancedTensor k Γ (SplitSimpleRight D r) (∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ)) :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eQk.toLinearMap (fun _ _ => rfl) (fun s x => eQ.map_smul s x))
        (balancedMap LinearMap.id eQk.symm.toLinearMap (fun _ _ => rfl) (fun s y => eQ.symm.map_smul s y))
        (by
          apply balancedTensor_linearMap_ext; intro m y
          change BalancedTensor.tmul m (eQ (eQ.symm y)) = BalancedTensor.tmul m y
          rw [eQ.apply_symm_apply])
        (by
          apply balancedTensor_linearMap_ext; intro m x
          change BalancedTensor.tmul m (eQ.symm (eQ x)) = BalancedTensor.tmul m x
          rw [eQ.symm_apply_apply])
    let e2 := balancedTensorPiRight (k := k) (Γ := Γ) (M := SplitSimpleRight D r)
      (fun c : Fin n => (Ideal.span {D.p (f c)} : Ideal Γ))
    let e3 : (∀ c : Fin n, BalancedTensor k Γ (SplitSimpleRight D r) (Ideal.span {D.p (f c)} : Ideal Γ)) ≃ₗ[k]
        (∀ c : Fin n, SplitSimpleRight.rightPeirce (k := k) (M := SplitSimpleRight D r) (D.p (f c))) :=
      LinearEquiv.piCongrRight fun c =>
        balancedTensorSpanSingletonEquivRightPeirce (k := k) (Γ := Γ) (M := SplitSimpleRight D r)
          (D.p (f c)) (D.p_idem (f c))
    rw [((e1.trans e2).trans e3).finrank_eq, Module.finrank_pi_fintype]
    simp_rw [SplitSimpleRight.finrank_rightPeirce_simpleRight D r]
    simp only [Finset.sum_boole]
    exact congrArg (fun s : Finset (Fin n) => (s.card : ℤ)) (Finset.filter_congr fun _ _ => eq_comm)
  rw [heval_coord BQ hBQ i]
  let instStdBQ : Module k (BalancedTensor k Γ B Q.obj) := inferInstance
  let instCompBQ : Module k (BalancedTensor k Γ B Q.obj) :=
    Module.compHom (BalancedTensor k Γ B Q.obj) (algebraMap k Γ)
  have hmodBQ : instCompBQ = instStdBQ := by
    ext c z
    change (algebraMap k Γ c) • z = c • z
    induction z using balancedTensor_inductionOn with
    | tmul b q =>
      change BalancedTensor.tmul ((algebraMap k Γ c) • b) q = c • BalancedTensor.tmul b q
      rw [algebraMap_smul, tmul_smul_left]
    | add z₁ z₂ h₁ h₂ =>
      rw [smul_add, smul_add, h₁, h₂]
  have hdimBQ : ∀ (inst : Module k (BalancedTensor k Γ B Q.obj)), inst = instStdBQ →
      (@Module.finrank k (@BalancedTensor k _ Γ _ _ (SplitSimpleRight D i) (BalancedTensor k Γ B Q.obj)
          _ _ _ inst _ _) _ _ _ : ℤ) =
        ∑ c : Fin n, D.leftMatrix B i (f c) := by
    rintro _ rfl
    let e0 := (balancedAssoc (k := k) (Γ := Γ) (X := SplitSimpleRight D i) (Y := B) (Z := Q.obj)).symm
    let eQk : Q.obj ≃ₗ[k] ∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ) :=
      { toFun := eQ
        invFun := eQ.symm
        left_inv := eQ.left_inv
        right_inv := eQ.right_inv
        map_add' := eQ.map_add'
        map_smul' := fun a x => by
          change eQ ((algebraMap k Γ a) • x) = a • eQ x
          rw [eQ.map_smul, algebraMap_smul] }
    let e1 : BalancedTensor k Γ (BalancedTensor k Γ (SplitSimpleRight D i) B) Q.obj ≃ₗ[k]
        BalancedTensor k Γ (BalancedTensor k Γ (SplitSimpleRight D i) B)
          (∀ c : Fin n, (Ideal.span {D.p (f c)} : Ideal Γ)) :=
      LinearEquiv.ofLinearMap
        (balancedMap LinearMap.id eQk.toLinearMap (fun _ _ => rfl) (fun s x => eQ.map_smul s x))
        (balancedMap LinearMap.id eQk.symm.toLinearMap (fun _ _ => rfl) (fun s y => eQ.symm.map_smul s y))
        (by
          apply balancedTensor_linearMap_ext; intro m y
          change BalancedTensor.tmul m (eQ (eQ.symm y)) = BalancedTensor.tmul m y
          rw [eQ.apply_symm_apply])
        (by
          apply balancedTensor_linearMap_ext; intro m x
          change BalancedTensor.tmul m (eQ.symm (eQ x)) = BalancedTensor.tmul m x
          rw [eQ.symm_apply_apply])
    let e2 := balancedTensorPiRight (k := k) (Γ := Γ)
      (M := BalancedTensor k Γ (SplitSimpleRight D i) B)
      (fun c : Fin n => (Ideal.span {D.p (f c)} : Ideal Γ))
    let e3 : (∀ c : Fin n, BalancedTensor k Γ (BalancedTensor k Γ (SplitSimpleRight D i) B)
          (Ideal.span {D.p (f c)} : Ideal Γ)) ≃ₗ[k]
        (∀ c : Fin n, SplitSimpleRight.rightPeirce (k := k)
          (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p (f c))) :=
      LinearEquiv.piCongrRight fun c =>
        balancedTensorSpanSingletonEquivRightPeirce (k := k) (Γ := Γ)
          (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p (f c)) (D.p_idem (f c))
    rw [(((e0.trans e1).trans e2).trans e3).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    rfl
  change _ = ((@Module.finrank k (@BalancedTensor k _ Γ _ _ (SplitSimpleRight D i)
      (BalancedTensor k Γ B Q.obj) _ _ _ instCompBQ _ _) _ _ _) : ℤ)
  rw [hdimBQ instCompBQ hmodBQ]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hQ_coord]
  calc ∑ j : Fin D.m, D.leftMatrix B i j * ((Finset.univ.filter (fun c : Fin n => f c = j)).card : ℤ)
      = ∑ j : Fin D.m, ∑ c ∈ Finset.univ.filter (fun c : Fin n => f c = j), D.leftMatrix B i (f c) := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    _ = ∑ c : Fin n, D.leftMatrix B i (f c) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- The induced endomorphism `Φr : K₀^sp(proj Γᵒᵖ) →ₗ[ℤ] K₀^sp(proj Γᵒᵖ)` given by `- ⊗_Γ B`,
constructed by duality as `D.op.leftProjEnd (BimodOp B)`. -/
noncomputable def SplitData.rightProjEnd [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    PropSplitK0 (isRightProj Γ) →ₗ[ℤ] PropSplitK0 (isRightProj Γ) :=
  D.op.leftProjEnd (BimodOp B)

/-- The trace of `rightProjEnd D B` equals `Matrix.trace (D.rightMatrix B)`. -/
theorem SplitData.trace_rightProjEnd [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    LinearMap.trace ℤ (PropSplitK0 (isRightProj Γ)) (D.rightProjEnd B) =
      Matrix.trace (D.rightMatrix B) :=
  D.op.trace_leftProjEnd (BimodOp B)

/-- `rightProjEnd D B` sends `[P]` to `[P ⊗_Γ B]` for every finitely generated projective right
`Γ`-module `P`. -/
theorem SplitData.rightProjEnd_of [Module.Finite k Γ] (D : SplitData k Γ)
    (B : Type u) [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (P : RightMod Γ)
    (hP : letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ; isRightProj Γ P) :
    letI := IsNoetherianRing.of_finite k Γᵐᵒᵖ
    ∃ (PB : RightMod Γ) (hPB : isRightProj Γ PB),
      (letI : Module k P.obj := Module.compHom P.obj (algebraMap k Γᵐᵒᵖ)
       letI := BalancedTensor.rightModule k Γ P.obj B
       Nonempty (PB.obj ≅ ModuleCat.of Γᵐᵒᵖ (BalancedTensor k Γ P.obj B))) ∧
      D.rightProjEnd B (PropSplitK0.of P hP) = PropSplitK0.of PB hPB := by
  let _ := IsNoetherianRing.of_finite k Γᵐᵒᵖ
  obtain ⟨PB, hPB, ⟨eIso⟩, hEq⟩ := D.op.leftProjEnd_of (BimodOp B) P hP
  let _ : Module k P.obj := Module.compHom P.obj (algebraMap k Γᵐᵒᵖ)
  have : IsScalarTower k Γᵐᵒᵖ P.obj := ⟨fun c r x => by
    change (c • r) • x = (algebraMap k Γᵐᵒᵖ c) • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩
  let eSwap := BimodOp.balancedTensorRightModuleEquiv (k := k) (Γ := Γ) (P := P.obj) (B := B)
  let eSwapIso : ModuleCat.of Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) P.obj) ≅
      ModuleCat.of Γᵐᵒᵖ (BalancedTensor k Γ P.obj B) :=
    LinearEquiv.toModuleIso eSwap
  exact ⟨PB, hPB, ⟨eIso.trans eSwapIso⟩, hEq⟩

/-! ### 4. Projective bimodules and stable invariance of `tr(leftMatrix) - tr(rightMatrix)` -/

end BimoduleMatrices

end ExactCategoriesProjectiveInjective.Bimodule
