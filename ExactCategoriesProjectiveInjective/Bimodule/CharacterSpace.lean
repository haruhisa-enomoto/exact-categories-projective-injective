module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import ExactCategoriesProjectiveInjective.Bimodule.BalancedTensor
public import ExactCategoriesProjectiveInjective.Bimodule.ProjectiveTrace
public import ExactCategoriesProjectiveInjective.Bimodule.SplitAlgebra

/-!
# Cyclic forms, ordinary module character spaces, and coordinate transfers

Over a finite-dimensional `k`-algebra `Γ`, this file develops the character-space machinery of
Section 5 of the resolving PIC paper (working in arbitrary characteristic):

1. Linear algebra trace helpers (`trace_smulRight`, `trace_eq_zero_of_pow_eq_zero`, `trace_dualMap`).
2. Bimodule tensor functoriality, associativity/unit bimodule equivalences, and stable equivalence
   calculus (including Lemma 5.12: `ε_L` and `ε_R` are stably equal and share a common stable
   inverse `Δ : B → B ⊗_Γ B`).
3. Cyclic forms `CyclicForms k Γ X = { φ : X →ₗ[k] k | ∀ r x, φ (r • x) = φ (op r • x) }`,
   pullback `g^*`, rotation `rot : H(X ⊗ Y) ≃ₗ[k] H(Y ⊗ X)`, opposite identification
   `H_{Γᵐᵒᵖ}(Xᵒᵖ) ≃ₗ[k] H_Γ(X)`, and the free bimodule identification `H(V ⊗ F) ≃ₗ[k] DV`.
4. Ordinary module character spaces `Ch k Γ X ≤ CyclicForms k Γ X` (`chSubCyclic k Γ X`),
   preservation under pullback, rotation, and passage to `Γᵐᵒᵖ`, equality `Ch(V ⊗ F) = H(V ⊗ F)`,
   and the explicit simple-character basis `(χ_{L_1}, ..., χ_{L_m})` of `Ch(Γ)` for a split
   algebra `D : SplitData k Γ`.
5. For a finite-dimensional biprojective `Γ`-bimodule `B` and `f : B ⊗_Γ X → Y ⊗_Γ B`, the
   coordinate transfer `transferOp f : H(Y) →ₗ[k] H(X)` and rotation operator
   `rotOp f : H(B ⊗ Y) →ₗ[k] H(B ⊗ X)`: basis independence, naturality, preservation of `Ch`,
   factorization into `Ch` when `f` factors through a projective bimodule, evaluation on `1_B`
   and `1_{B ⊗ B}`, and the ordinary-trace closing lemma and character formula (proving
   `Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B)` in characteristic zero).
-/

@[expose] public section

open scoped TensorProduct ExactCategoriesProjectiveInjective.Bimodule.BalancedTensorBimod
open MulOpposite

namespace ExactCategoriesProjectiveInjective.Bimodule

open ExactCategoriesProjectiveInjective.Statement

universe u w

/-! ### 1. Linear algebra trace helpers -/

section TraceHelpers

variable {k : Type u} [Field k]

/-- Rectangular trace cyclicity on nested `Submodule`s (such as `chSubCyclic k Γ X ≤ CyclicForms k Γ X`),
matching the nested `Submodule.addCommMonoid` instance syntactically without unfolding `U`. -/
theorem trace_comp_comm_field {U₁ U₂ : Type*} [AddCommGroup U₁] [Module k U₁]
    [AddCommGroup U₂] [Module k U₂]
    {V₁ : Submodule k U₁} {V₂ : Submodule k U₂}
    {S : Submodule k V₁} {T : Submodule k V₂} [Module.Finite k S] [Module.Finite k T]
    (f : S →ₗ[k] T) (g : T →ₗ[k] S) :
    LinearMap.trace k S (g.comp f) = LinearMap.trace k T (f.comp g) := by
  let bS := Module.finBasis k S
  let bT := Module.finBasis k T
  rw [LinearMap.trace_eq_matrix_trace k bS, LinearMap.trace_eq_matrix_trace k bT,
    LinearMap.toMatrix_comp bS bT bS, LinearMap.toMatrix_comp bT bS bT, Matrix.trace_mul_comm]

/-- Trace invariance under a `k`-linear equivalence from a nested `Submodule` `S ≤ V ≤ U` to any
finite-dimensional vector space `W`, avoiding nested `Submodule.addCommMonoid` diamonds. -/
theorem trace_conj_sub_equiv {U W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    {V : Submodule k U} {S : Submodule k V} [Module.Finite k S]
    (e : S ≃ₗ[k] W) (f : S →ₗ[k] S) :
    LinearMap.trace k S f = LinearMap.trace k W ((e.toLinearMap.comp f).comp e.symm.toLinearMap) := by
  let bS := Module.finBasis k S
  let bW := bS.map e
  rw [LinearMap.trace_eq_matrix_trace k bS, LinearMap.trace_eq_matrix_trace k bW]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [bW, LinearMap.comp_apply]

/-- Trace of the identity on a nested finite-dimensional `Submodule` equals `Module.finrank k S`. -/
theorem trace_id_submodule {U : Type*} [AddCommGroup U] [Module k U]
    {V : Submodule k U} (S : Submodule k V) [Module.Finite k S] :
    LinearMap.trace k S (LinearMap.id : S →ₗ[k] S) = (Module.finrank k S : k) := by
  let bS := Module.finBasis k S
  rw [LinearMap.trace_eq_matrix_trace k bS, LinearMap.toMatrix_id, Matrix.trace_one, Fintype.card_fin]

/-- The trace of a rank-one `k`-linear endomorphism `v ↦ α v • w` equals `α w`. -/
theorem trace_smulRight {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (α : V →ₗ[k] k) (w : V) :
    LinearMap.trace k V (α.smulRight w) = α w := by
  let g : k →ₗ[k] V := LinearMap.id.smulRight w
  have hcomp : α.smulRight w = g.comp α := by
    ext v; rfl
  rw [hcomp, LinearMap.trace_comp_comm']
  rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.singleton Unit k)]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, g]

/-- The trace of a nilpotent `k`-linear endomorphism of a finite-dimensional vector space is `0`. -/
theorem trace_eq_zero_of_pow_eq_zero {V : Type w} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (f : V →ₗ[k] V) {n : ℕ} (hf : f ^ n = 0) :
    LinearMap.trace k V f = 0 := by
  suffices ∀ m : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V],
      Module.finrank k V = m → ∀ (f : V →ₗ[k] V), f ^ n = 0 → LinearMap.trace k V f = 0 from
    this (Module.finrank k V) V rfl f hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hdim f hf
    by_cases hm : m = 0
    · subst hm
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have h0 : f = 0 := Subsingleton.elim _ _
      rw [h0, map_zero]
    · let W := LinearMap.ker f
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
        have hpow : ∀ t : ℕ, Function.Injective (f ^ t) := fun t => by
          induction t with
          | zero => exact Function.injective_id
          | succ t iht => rw [pow_succ]; exact iht.comp hinj
        have hsub : Subsingleton V := ⟨fun x y => hpow n (by rw [hf]; rfl)⟩
        exact hm (hdim.symm.trans Module.finrank_zero_of_subsingleton)
      have hW_inv : ∀ x ∈ W, f x ∈ W := fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢; rw [hx, map_zero]
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
      let e : (W × W') ≃ₗ[k] V := Submodule.prodEquivOfIsCompl W W' hW'
      let fQ : (V ⧸ W) →ₗ[k] (V ⧸ W) :=
        W.mapQ W f (fun x hx => Submodule.mem_comap.mpr (hW_inv x hx))
      let eQ : W' ≃ₗ[k] (V ⧸ W) :=
        LinearEquiv.ofBijective (W.mkQ.comp W'.subtype)
          ⟨by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro x hx
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
            have hbot : (x : V) ∈ W ⊓ W' := ⟨hx, x.2⟩
            rw [hW'.inf_eq_bot] at hbot
            exact Subtype.ext hbot,
           by
            intro q
            induction q using Submodule.Quotient.induction_on with
            | H v =>
              have hv : v ∈ W ⊔ W' := by rw [hW'.sup_eq_top]; trivial
              obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
              exact ⟨⟨w', hw'⟩, by simp [hw]⟩⟩
      let f2 : W' →ₗ[k] W' := (eQ.symm.toLinearMap.comp fQ).comp eQ.toLinearMap
      let b1 := Module.finBasis k W
      let b2 := Module.finBasis k W'
      let b := (b1.prod b2).map e
      have htr : LinearMap.trace k V f =
          LinearMap.trace k W (f.restrict hW_inv) + LinearMap.trace k W' f2 := by
        rw [LinearMap.trace_eq_matrix_trace k b f,
          LinearMap.trace_eq_matrix_trace k b1 (f.restrict hW_inv),
          LinearMap.trace_eq_matrix_trace k b2 f2]
        unfold Matrix.trace Matrix.diag
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
          have hbi : b (Sum.inl i) = (b1 i : V) := by
            have he_apply : ∀ (w : W) (w' : W'), e (w, w') = (w : V) + (w' : V) := fun _ _ => rfl
            simp [b, he_apply]
          have hfx : f (b (Sum.inl i)) = 0 := by
            rw [hbi]; exact LinearMap.mem_ker.mp (b1 i).2
          have hfw : f.restrict hW_inv (b1 i) = 0 :=
            Subtype.ext (LinearMap.mem_ker.mp (b1 i).2)
          rw [hfx, hfw, map_zero, map_zero]; rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
          have hbj : b (Sum.inr j) = (b2 j : V) := by
            have he_apply : ∀ (w : W) (w' : W'), e (w, w') = (w : V) + (w' : V) := fun _ _ => rfl
            simp [b, he_apply]
          have hsnd : (e.symm (f (b2 j : V))).2 = f2 (b2 j) := by
            apply eQ.injective
            have hv := e.apply_symm_apply (f (b2 j : V))
            have hmk := congrArg W.mkQ hv
            change W.mkQ ((e.symm (f (b2 j : V))).1.1 + (e.symm (f (b2 j : V))).2.1) =
              W.mkQ (f (b2 j : V)) at hmk
            rw [map_add, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero W).mpr (e.symm (f (b2 j : V))).1.2, zero_add] at hmk
            change W.mkQ (e.symm (f (b2 j : V))).2.1 = eQ (eQ.symm (fQ (eQ (b2 j))))
            rw [eQ.apply_symm_apply]; exact hmk
          rw [hbj]
          change b2.repr (e.symm (f (b2 j : V))).2 j = b2.repr (f2 (b2 j)) j
          rw [hsnd]
      have hfW : f.restrict hW_inv = 0 := by ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx
      have hfQ_pow : fQ ^ n = 0 := by
        have hcomm : ∀ t : ℕ, (fQ ^ t).comp W.mkQ = W.mkQ.comp (f ^ t) := fun t => by
          induction t with
          | zero => ext x; rfl
          | succ t iht =>
            rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
              LinearMap.comp_assoc, iht, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
            congr 1
        ext v
        have h := LinearMap.congr_fun (hcomm n) v
        simpa [hf] using h
      have hW_pos : 0 < Module.finrank k W := by
        obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
        have : Nontrivial W := ⟨⟨⟨w, hw⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos (R := k)
      have hsum_dim : Module.finrank k (V ⧸ W) + Module.finrank k W = m := by
        rw [← hdim]; exact Submodule.finrank_quotient_add_finrank W
      have hQ_lt : Module.finrank k (V ⧸ W) < m := by omega
      have htrQ : LinearMap.trace k (V ⧸ W) fQ = 0 :=
        ih (Module.finrank k (V ⧸ W)) hQ_lt (V ⧸ W) rfl fQ hfQ_pow
      have htr2 : LinearMap.trace k W' f2 = LinearMap.trace k (V ⧸ W) fQ :=
        LinearMap.trace_conj' fQ eQ.symm
      rw [htr, hfW, map_zero, zero_add, htr2, htrQ]

/-- Trace of the dual map equals trace of the original map. -/
theorem trace_dualMap {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] V) :
    LinearMap.trace k (Module.Dual k V) f.dualMap = LinearMap.trace k V f := by
  let b := Module.finBasis k V
  let b' := b.dualBasis
  rw [LinearMap.trace_eq_matrix_trace k b' f.dualMap, LinearMap.trace_eq_matrix_trace k b f]
  have hT : LinearMap.toMatrix b' b' f.dualMap = Matrix.transpose (LinearMap.toMatrix b b f) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    simp [b', Module.Basis.dualBasis_repr, LinearMap.dualMap_apply]
  rw [hT, Matrix.trace_transpose]

end TraceHelpers

/-! ### 2. Bimodule tensor functoriality and stable equivalence calculus -/

section BimodHomOps

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Composition of bimodule homomorphisms (dot-notation projection on `Statement.BimodHom`). -/
abbrev _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.comp {X Y Z : Type u}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    (g : BimodHom Γ Y Z) (f : BimodHom Γ X Y) : BimodHom Γ X Z :=
  ExactCategoriesProjectiveInjective.Bimodule.BimodHom.comp g f

/-- Underlying `k`-linear map of a `BimodHom` (dot-notation projection on `Statement.BimodHom`). -/
abbrev _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.toLinearMap {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [IsScalarTower k Γ X] [IsScalarTower k Γ Y] (f : BimodHom Γ X Y) : X →ₗ[k] Y :=
  ExactCategoriesProjectiveInjective.Bimodule.BimodHom.toLinearMap (k := k) f

/-- Addition of `BimodHom`s. -/
def _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.add {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f g : BimodHom Γ X Y) : BimodHom Γ X Y where
  toFun x := f.toFun x + g.toFun x
  map_add' x₁ x₂ := by rw [f.map_add', g.map_add']; abel
  map_smul_left' r x := by rw [f.map_smul_left', g.map_smul_left', smul_add]
  map_smul_right' r x := by rw [f.map_smul_right', g.map_smul_right', smul_add]

/-- Negation of a `BimodHom`. -/
def _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.neg {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f : BimodHom Γ X Y) : BimodHom Γ X Y where
  toFun x := -f.toFun x
  map_add' x₁ x₂ := by rw [f.map_add', neg_add]
  map_smul_left' r x := by rw [f.map_smul_left', smul_neg]
  map_smul_right' r x := by rw [f.map_smul_right', smul_neg]

/-- Subtraction of `BimodHom`s. -/
def _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.sub {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (f g : BimodHom Γ X Y) : BimodHom Γ X Y where
  toFun x := f.toFun x - g.toFun x
  map_add' x₁ x₂ := by rw [f.map_add', g.map_add']; exact add_sub_add_comm _ _ _ _
  map_smul_left' r x := by rw [f.map_smul_left', g.map_smul_left', smul_sub]
  map_smul_right' r x := by rw [f.map_smul_right', g.map_smul_right', smul_sub]

/-- Scalar multiplication of a `BimodHom` by `c : k`. -/
def _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.smul {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (c : k) (f : BimodHom Γ X Y) : BimodHom Γ X Y where
  toFun x := c • f.toFun x
  map_add' x₁ x₂ := by rw [f.map_add', smul_add]
  map_smul_left' r x := by
    rw [f.map_smul_left', ← algebraMap_smul Γ c (f.toFun x),
      ← algebraMap_smul Γ c (r • f.toFun x), smul_smul, smul_smul, Algebra.commutes]
  map_smul_right' r x := by
    rw [f.map_smul_right', ← algebraMap_smul Γᵐᵒᵖ c (f.toFun x),
      ← algebraMap_smul Γᵐᵒᵖ c (r • f.toFun x), smul_smul, smul_smul, Algebra.commutes]

/-- Zero `BimodHom`. -/
def _root_.ExactCategoriesProjectiveInjective.Statement.BimodHom.zero {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] : BimodHom Γ X Y where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul_left' r _ := (smul_zero r).symm
  map_smul_right' r _ := (smul_zero r).symm

end BimodHomOps

section BimodTensorFun

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Functorial action of `BalancedTensor` on `BimodHom`s. -/
noncomputable def bimodTensorMap {X₁ X₂ Y₁ Y₂ : Type u}
    [AddCommGroup X₁] [Module k X₁] [Module Γ X₁] [Module Γᵐᵒᵖ X₁]
    [SMulCommClass Γ Γᵐᵒᵖ X₁] [IsScalarTower k Γ X₁] [IsScalarTower k Γᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module k X₂] [Module Γ X₂] [Module Γᵐᵒᵖ X₂]
    [SMulCommClass Γ Γᵐᵒᵖ X₂] [IsScalarTower k Γ X₂] [IsScalarTower k Γᵐᵒᵖ X₂]
    [AddCommGroup Y₁] [Module k Y₁] [Module Γ Y₁] [Module Γᵐᵒᵖ Y₁]
    [SMulCommClass Γ Γᵐᵒᵖ Y₁] [IsScalarTower k Γ Y₁] [IsScalarTower k Γᵐᵒᵖ Y₁]
    [AddCommGroup Y₂] [Module k Y₂] [Module Γ Y₂] [Module Γᵐᵒᵖ Y₂]
    [SMulCommClass Γ Γᵐᵒᵖ Y₂] [IsScalarTower k Γ Y₂] [IsScalarTower k Γᵐᵒᵖ Y₂]
    (f : BimodHom Γ X₁ X₂) (g : BimodHom Γ Y₁ Y₂) :
    BimodHom Γ (BalancedTensor k Γ X₁ Y₁) (BalancedTensor k Γ X₂ Y₂) :=
  let φ : BalancedTensor k Γ X₁ Y₁ →ₗ[k] BalancedTensor k Γ X₂ Y₂ :=
    balancedMap (k := k) (Γ := Γ) (f.toLinearMap (k := k)) (g.toLinearMap (k := k))
      f.map_smul_right' g.map_smul_left'
  { toFun := φ
    map_add' := φ.map_add
    map_smul_left' := fun r z => by
      induction z using balancedTensor_inductionOn with
      | tmul x y =>
        change BalancedTensor.tmul (f.toFun (r • x)) (g.toFun y) =
          BalancedTensor.tmul (r • f.toFun x) (g.toFun y)
        rw [f.map_smul_left']
      | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    map_smul_right' := fun r z => by
      induction z using balancedTensor_inductionOn with
      | tmul x y =>
        change BalancedTensor.tmul (f.toFun x) (g.toFun (r • y)) =
          BalancedTensor.tmul (f.toFun x) (r • g.toFun y)
        rw [g.map_smul_right']
      | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

@[simp]
theorem bimodTensorMap_tmul {X₁ X₂ Y₁ Y₂ : Type u}
    [AddCommGroup X₁] [Module k X₁] [Module Γ X₁] [Module Γᵐᵒᵖ X₁]
    [SMulCommClass Γ Γᵐᵒᵖ X₁] [IsScalarTower k Γ X₁] [IsScalarTower k Γᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module k X₂] [Module Γ X₂] [Module Γᵐᵒᵖ X₂]
    [SMulCommClass Γ Γᵐᵒᵖ X₂] [IsScalarTower k Γ X₂] [IsScalarTower k Γᵐᵒᵖ X₂]
    [AddCommGroup Y₁] [Module k Y₁] [Module Γ Y₁] [Module Γᵐᵒᵖ Y₁]
    [SMulCommClass Γ Γᵐᵒᵖ Y₁] [IsScalarTower k Γ Y₁] [IsScalarTower k Γᵐᵒᵖ Y₁]
    [AddCommGroup Y₂] [Module k Y₂] [Module Γ Y₂] [Module Γᵐᵒᵖ Y₂]
    [SMulCommClass Γ Γᵐᵒᵖ Y₂] [IsScalarTower k Γ Y₂] [IsScalarTower k Γᵐᵒᵖ Y₂]
    (f : BimodHom Γ X₁ X₂) (g : BimodHom Γ Y₁ Y₂) (x : X₁) (y : Y₁) :
    (bimodTensorMap (k := k) f g).toFun (BalancedTensor.tmul x y) =
      BalancedTensor.tmul (f.toFun x) (g.toFun y) := rfl

/-- Bimodule associativity isomorphism `(X ⊗_Γ Y) ⊗_Γ Z ≃ X ⊗_Γ (Y ⊗_Γ Z)`. -/
noncomputable def bimodAssoc {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [AddCommGroup Z] [Module k Z] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    [SMulCommClass Γ Γᵐᵒᵖ Z] [IsScalarTower k Γ Z] [IsScalarTower k Γᵐᵒᵖ Z] :
    BimodEquiv Γ (BalancedTensor k Γ (BalancedTensor k Γ X Y) Z)
      (BalancedTensor k Γ X (BalancedTensor k Γ Y Z)) :=
  let e := balancedAssoc (k := k) (Γ := Γ) (X := X) (Y := Y) (Z := Z)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul_left' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul xy z =>
        induction xy using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add a b ha hb =>
          rw [tmul_add_left, smul_add, map_add, map_add, smul_add, ha, hb]
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    map_smul_right' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul xy z =>
        induction xy using balancedTensor_inductionOn with
        | tmul x y => rfl
        | add a b ha hb =>
          rw [tmul_add_left, smul_add, map_add, map_add, smul_add, ha, hb]
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

/-- Bimodule left unit isomorphism `Γ ⊗_Γ X ≃ X`. -/
noncomputable def bimodLid {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    BimodEquiv Γ (BalancedTensor k Γ Γ X) X :=
  let e := balancedLid (k := k) (Γ := Γ) (N := X)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul_left' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul a x => change (r * a) • x = r • (a • x); exact mul_smul r a x
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    map_smul_right' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul a x => change a • (r • x) = r • (a • x); exact smul_comm a r x
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

/-- Bimodule right unit isomorphism `X ⊗_Γ Γ ≃ X`. -/
noncomputable def bimodRid {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    BimodEquiv Γ (BalancedTensor k Γ X Γ) X :=
  let e := balancedRid (k := k) (Γ := Γ) (M := X)
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul_left' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul x a =>
        change MulOpposite.op a • (r • x) = r • (MulOpposite.op a • x)
        exact (smul_comm r _ x).symm
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
    map_smul_right' := fun r w => by
      induction w using balancedTensor_inductionOn with
      | tmul x a =>
        change MulOpposite.op (a * r.unop) • x = r • (MulOpposite.op a • x)
        rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]
      | add w₁ w₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

/-- Convert a `BimodEquiv` to its forward `BimodHom`. -/
def BimodEquiv.toBimodHom {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (e : BimodEquiv Γ X Y) : BimodHom Γ X Y where
  toFun := e.toFun
  map_add' := e.map_add'
  map_smul_left' := e.map_smul_left'
  map_smul_right' := e.map_smul_right'

/-- Inverse of a `BimodEquiv`. -/
def BimodEquiv.symm {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    (e : BimodEquiv Γ X Y) : BimodEquiv Γ Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add' y₁ y₂ := by
    have h : e.toFun (e.invFun y₁ + e.invFun y₂) = y₁ + y₂ := by
      rw [e.map_add', e.right_inv, e.right_inv]
    exact (congrArg e.invFun h.symm).trans (e.left_inv _)
  map_smul_left' r y := by
    have h : e.toFun (r • e.invFun y) = r • y := by rw [e.map_smul_left', e.right_inv]
    exact (congrArg e.invFun h.symm).trans (e.left_inv _)
  map_smul_right' r y := by
    have h : e.toFun (r • e.invFun y) = r • y := by rw [e.map_smul_right', e.right_inv]
    exact (congrArg e.invFun h.symm).trans (e.left_inv _)

theorem factorsThroughProj_zero {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] :
    FactorsThroughProjectiveBimodule k Γ (BimodHom.zero (Γ := Γ) (X := X) (Y := Y)) :=
  ⟨0, ⟨fun _ => Fin.elim0, fun _ _ => funext fun i => Fin.elim0 i,
       fun _ _ => funext fun i => Fin.elim0 i,
       fun _ _ => funext fun i => Fin.elim0 i⟩,
      ⟨fun _ => 0, fun _ _ => (add_zero 0).symm, fun r _ => (smul_zero r).symm,
       fun r _ => (smul_zero r).symm⟩,
      fun _ => rfl⟩

theorem factorsThroughProj_comp_left {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [Module Γ Z] [Module Γᵐᵒᵖ Z]
    {f : BimodHom Γ X Y} (hf : FactorsThroughProjectiveBimodule k Γ f) (g : BimodHom Γ Y Z) :
    FactorsThroughProjectiveBimodule k Γ (g.comp f) := by
  obtain ⟨n, a, b, h⟩ := hf
  exact ⟨n, a, g.comp b, fun x => congrArg g.toFun (h x)⟩

theorem factorsThroughProj_comp_right {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [Module Γ Z] [Module Γᵐᵒᵖ Z]
    (f : BimodHom Γ X Y) {g : BimodHom Γ Y Z} (hg : FactorsThroughProjectiveBimodule k Γ g) :
    FactorsThroughProjectiveBimodule k Γ (g.comp f) := by
  obtain ⟨n, a, b, h⟩ := hg
  exact ⟨n, a.comp f, b, fun x => h (f.toFun x)⟩

theorem factorsThroughProj_neg {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    {f : BimodHom Γ X Y} (hf : FactorsThroughProjectiveBimodule k Γ f) :
    FactorsThroughProjectiveBimodule k Γ f.neg := by
  obtain ⟨n, a, b, h⟩ := hf
  exact ⟨n, a, b.neg, fun x => congrArg Neg.neg (h x)⟩

theorem factorsThroughProj_add {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    {f g : BimodHom Γ X Y} (hf : FactorsThroughProjectiveBimodule k Γ f)
    (hg : FactorsThroughProjectiveBimodule k Γ g) :
    FactorsThroughProjectiveBimodule k Γ (f.add g) := by
  obtain ⟨n₁, a₁, b₁, h₁⟩ := hf
  obtain ⟨n₂, a₂, b₂, h₂⟩ := hg
  refine ⟨n₁ + n₂,
    { toFun := fun x i =>
        match finSumFinEquiv.symm i with
        | Sum.inl i₁ => a₁.toFun x i₁
        | Sum.inr i₂ => a₂.toFun x i₂
      map_add' := fun x₁ x₂ => by
        funext i; dsimp only [Pi.add_apply]; cases h : finSumFinEquiv.symm i with
        | inl i₁ => exact congrFun (a₁.map_add' x₁ x₂) i₁
        | inr i₂ => exact congrFun (a₂.map_add' x₁ x₂) i₂
      map_smul_left' := fun r x => by
        funext i; dsimp only [Pi.smul_apply]; cases h : finSumFinEquiv.symm i with
        | inl i₁ => exact congrFun (a₁.map_smul_left' r x) i₁
        | inr i₂ => exact congrFun (a₂.map_smul_left' r x) i₂
      map_smul_right' := fun r x => by
        funext i; dsimp only [Pi.smul_apply]; cases h : finSumFinEquiv.symm i with
        | inl i₁ => exact congrFun (a₁.map_smul_right' r x) i₁
        | inr i₂ => exact congrFun (a₂.map_smul_right' r x) i₂ },
    { toFun := fun v =>
        b₁.toFun (fun i₁ => v (finSumFinEquiv (Sum.inl i₁))) +
        b₂.toFun (fun i₂ => v (finSumFinEquiv (Sum.inr i₂)))
      map_add' := fun v₁ v₂ => by
        have h1 := b₁.map_add' (fun i₁ => v₁ (finSumFinEquiv (Sum.inl i₁)))
          (fun i₁ => v₂ (finSumFinEquiv (Sum.inl i₁)))
        have h2 := b₂.map_add' (fun i₂ => v₁ (finSumFinEquiv (Sum.inr i₂)))
          (fun i₂ => v₂ (finSumFinEquiv (Sum.inr i₂)))
        change b₁.toFun ((fun i₁ => v₁ (finSumFinEquiv (Sum.inl i₁))) +
            (fun i₁ => v₂ (finSumFinEquiv (Sum.inl i₁)))) +
          b₂.toFun ((fun i₂ => v₁ (finSumFinEquiv (Sum.inr i₂))) +
            (fun i₂ => v₂ (finSumFinEquiv (Sum.inr i₂)))) = _
        rw [h1, h2]; abel
      map_smul_left' := fun r v => by
        have h1 := b₁.map_smul_left' r (fun i₁ => v (finSumFinEquiv (Sum.inl i₁)))
        have h2 := b₂.map_smul_left' r (fun i₂ => v (finSumFinEquiv (Sum.inr i₂)))
        change b₁.toFun (r • fun i₁ => v (finSumFinEquiv (Sum.inl i₁))) +
          b₂.toFun (r • fun i₂ => v (finSumFinEquiv (Sum.inr i₂))) = _
        rw [h1, h2, smul_add]
      map_smul_right' := fun r v => by
        have h1 := b₁.map_smul_right' r (fun i₁ => v (finSumFinEquiv (Sum.inl i₁)))
        have h2 := b₂.map_smul_right' r (fun i₂ => v (finSumFinEquiv (Sum.inr i₂)))
        change b₁.toFun (r • fun i₁ => v (finSumFinEquiv (Sum.inl i₁))) +
          b₂.toFun (r • fun i₂ => v (finSumFinEquiv (Sum.inr i₂))) = _
        rw [h1, h2, smul_add] },
    fun x => ?_⟩
  change f.toFun x + g.toFun x = _
  rw [h₁ x, h₂ x]
  congr 1
  · congr 1; funext i₁; simp
  · congr 1; funext i₂; simp

theorem stablyEq_refl {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] (f : BimodHom Γ X Y) :
    StablyEq k Γ f f := by
  change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub f f)
  have h : BimodHom.sub f f = BimodHom.zero := by ext x; exact sub_self (f.toFun x)
  rw [h]; exact factorsThroughProj_zero (k := k) (Γ := Γ)

theorem stablyEq_symm {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] {f g : BimodHom Γ X Y}
    (h : StablyEq k Γ f g) : StablyEq k Γ g f := by
  change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub g f)
  have heq : BimodHom.sub g f = (BimodHom.sub f g).neg := by
    ext x; exact (neg_sub (f.toFun x) (g.toFun x)).symm
  rw [heq]; exact factorsThroughProj_neg h

theorem stablyEq_trans {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] {f g h : BimodHom Γ X Y}
    (h₁ : StablyEq k Γ f g) (h₂ : StablyEq k Γ g h) : StablyEq k Γ f h := by
  change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub f h)
  have heq : BimodHom.sub f h = (BimodHom.sub f g).add (BimodHom.sub g h) := by
    ext x; exact (sub_add_sub_cancel (f.toFun x) (g.toFun x) (h.toFun x)).symm
  rw [heq]; exact factorsThroughProj_add h₁ h₂

theorem stablyEq_comp_left {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    (g : BimodHom Γ Y Z) {f₁ f₂ : BimodHom Γ X Y} (h : StablyEq k Γ f₁ f₂) :
    StablyEq k Γ (g.comp f₁) (g.comp f₂) := by
  change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub (g.comp f₁) (g.comp f₂))
  have heq : BimodHom.sub (g.comp f₁) (g.comp f₂) = g.comp (BimodHom.sub f₁ f₂) := by
    ext x
    change g.toFun (f₁.toFun x) - g.toFun (f₂.toFun x) = g.toFun (f₁.toFun x - f₂.toFun x)
    have hsub : ∀ y₁ y₂, g.toFun (y₁ - y₂) = g.toFun y₁ - g.toFun y₂ := fun y₁ y₂ => by
      have := g.map_add' (y₁ - y₂) y₂
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    exact (hsub _ _).symm
  rw [heq]; exact factorsThroughProj_comp_left h g

theorem stablyEq_comp_right {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module Γ X] [Module Γᵐᵒᵖ X] [Module Γ Y] [Module Γᵐᵒᵖ Y] [Module Γ Z] [Module Γᵐᵒᵖ Z]
    {g₁ g₂ : BimodHom Γ Y Z} (h : StablyEq k Γ g₁ g₂) (f : BimodHom Γ X Y) :
    StablyEq k Γ (g₁.comp f) (g₂.comp f) := by
  change FactorsThroughProjectiveBimodule k Γ (BimodHom.sub (g₁.comp f) (g₂.comp f))
  have heq : BimodHom.sub (g₁.comp f) (g₂.comp f) = (BimodHom.sub g₁ g₂).comp f := rfl
  rw [heq]; exact factorsThroughProj_comp_right f h

/-- For a left-projective finite-dimensional bimodule `B`, `1_B ⊗ f` factors through a projective
bimodule whenever `f` does. -/
theorem factorsThroughProj_tensor_left {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f : BimodHom Γ X Y} (hf : FactorsThroughProjectiveBimodule k Γ f) :
    FactorsThroughProjectiveBimodule k Γ (bimodTensorMap (k := k) (BimodHom.id B) f) := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  obtain ⟨n, a, c, hac⟩ := hf
  let eIdx : Fin d × Fin n ≃ Fin (d * n) := finProdFinEquiv
  -- `ψ i w (r ⊗_k s) = h i (op r • w) ⊗_k s`.
  let ψ (i : Fin d) (w : B) : FreeBimod k Γ →ₗ[k] FreeBimod k Γ :=
    (TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun s => FreeBimod.mk (h i (MulOpposite.op r • w) ⊗ₜ[k] s)
            map_add' := fun s₁ s₂ => congrArg FreeBimod.mk (TensorProduct.tmul_add _ s₁ s₂)
            map_smul' := fun t s => congrArg FreeBimod.mk (TensorProduct.tmul_smul t _ s) }
        map_add' := fun r₁ r₂ => LinearMap.ext fun s => congrArg FreeBimod.mk (by
          change h i (MulOpposite.op (r₁ + r₂) • w) ⊗ₜ[k] s =
            h i (MulOpposite.op r₁ • w) ⊗ₜ[k] s + h i (MulOpposite.op r₂ • w) ⊗ₜ[k] s
          rw [MulOpposite.op_add, add_smul, map_add, TensorProduct.add_tmul])
        map_smul' := fun t r => LinearMap.ext fun s => congrArg FreeBimod.mk (by
          change h i (MulOpposite.op (t • r) • w) ⊗ₜ[k] s = t • (h i (MulOpposite.op r • w) ⊗ₜ[k] s)
          have h1 : h i (MulOpposite.op (t • r) • w) = t • h i (MulOpposite.op r • w) := by
            rw [MulOpposite.op_smul, smul_assoc, ← algebraMap_smul Γ t, map_smul, algebraMap_smul]
          rw [h1, TensorProduct.smul_tmul']) }).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
  have hψ_add_w : ∀ i w₁ w₂ u, ψ i (w₁ + w₂) u = ψ i w₁ u + ψ i w₂ u := fun i w₁ w₂ ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul r s =>
      apply congrArg FreeBimod.mk
      change h i (MulOpposite.op r • (w₁ + w₂)) ⊗ₜ[k] s =
        h i (MulOpposite.op r • w₁) ⊗ₜ[k] s + h i (MulOpposite.op r • w₂) ⊗ₜ[k] s
      rw [smul_add, map_add, TensorProduct.add_tmul]
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (w₁ + w₂) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        ψ i w₁ (FreeBimod.mk z₁ + FreeBimod.mk z₂) + ψ i w₂ (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, map_add, h₁, h₂]; abel
  have hψ_smul_k : ∀ i (t : k) w u, ψ i (t • w) u = t • ψ i w u := fun i t w ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul r s =>
      apply congrArg FreeBimod.mk
      change h i (MulOpposite.op r • (t • w)) ⊗ₜ[k] s = t • (h i (MulOpposite.op r • w) ⊗ₜ[k] s)
      have h1 : h i (MulOpposite.op r • (t • w)) = t • h i (MulOpposite.op r • w) := by
        rw [smul_comm, ← algebraMap_smul Γ t, map_smul, algebraMap_smul]
      rw [h1, TensorProduct.smul_tmul']
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (t • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        t • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, smul_add, h₁, h₂]
  have hψ_bal : ∀ i w (r : Γ) u, ψ i (MulOpposite.op r • w) u = ψ i w (r • u) := fun i w r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      apply congrArg FreeBimod.mk
      change h i (MulOpposite.op a • (MulOpposite.op r • w)) ⊗ₜ[k] s =
        h i (MulOpposite.op (r * a) • w) ⊗ₜ[k] s
      rw [smul_smul, ← MulOpposite.op_mul]
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (MulOpposite.op r • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        ψ i w (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂))
      rw [smul_add, map_add, map_add, h₁, h₂]
  have hψ_left : ∀ i (r : Γ) w u, ψ i (r • w) u = r • ψ i w u := fun i r w ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      apply congrArg FreeBimod.mk
      change h i (MulOpposite.op a • (r • w)) ⊗ₜ[k] s = (r * h i (MulOpposite.op a • w)) ⊗ₜ[k] s
      rw [← smul_comm r (MulOpposite.op a) w, (h i).map_smul]; rfl
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (r • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        r • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, smul_add, h₁, h₂]
  have hψ_right : ∀ i w (r : Γᵐᵒᵖ) u, ψ i w (r • u) = r • ψ i w u := fun i w r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a s => rfl
    | add z₁ z₂ h₁ h₂ =>
      change ψ i w (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  let aLift : BalancedTensor k Γ B X →ₗ[k] (Fin (d * n) → FreeBimod k Γ) :=
    balancedLift
      { toFun := fun w =>
          { toFun := fun x idx => ψ (eIdx.symm idx).1 w (a.toFun x (eIdx.symm idx).2)
            map_add' := fun x₁ x₂ => by
              funext idx; rw [a.map_add', Pi.add_apply, map_add]; rfl
            map_smul' := fun t x => by
              funext idx
              have ha : a.toFun (t • x) (eIdx.symm idx).2 = t • a.toFun x (eIdx.symm idx).2 := by
                have := congrFun (a.map_smul_left' (algebraMap k Γ t) x) (eIdx.symm idx).2
                simpa [algebraMap_smul] using this
              change ψ _ w (a.toFun (t • x) _) = t • ψ _ w (a.toFun x _)
              rw [ha, map_smul] }
        map_add' := fun w₁ w₂ => LinearMap.ext fun x => by
          funext idx; exact hψ_add_w _ w₁ w₂ _
        map_smul' := fun t w => LinearMap.ext fun x => by
          funext idx; exact hψ_smul_k _ t w _ }
      (fun w r x => by
        funext idx
        change ψ _ (MulOpposite.op r • w) (a.toFun x _) = ψ _ w (a.toFun (r • x) _)
        rw [a.map_smul_left', Pi.smul_apply, hψ_bal])
  let aHom : BimodHom Γ (BalancedTensor k Γ B X) (Fin (d * n) → FreeBimod k Γ) :=
    { toFun := aLift
      map_add' := aLift.map_add
      map_smul_left' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul w x =>
          funext idx; exact hψ_left _ r w (a.toFun x _)
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      map_smul_right' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul w x =>
          funext idx
          change ψ _ w (a.toFun (r • x) _) = r • ψ _ w (a.toFun x _)
          rw [a.map_smul_right', Pi.smul_apply, hψ_right]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
  -- `fromFree : (Fin (d * n) → FreeBimod k Γ) → B ⊗_Γ Y` sending
  -- `v ↦ ∑ i, ∑ j, (a ⊗_k s ↦ (a • b i) ⊗_Γ c (Pi.single j (1 ⊗_k s))) (v (i, j))`.
  let cPiece (i : Fin d) (j : Fin n) : FreeBimod k Γ →ₗ[k] BalancedTensor k Γ B Y :=
    (TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun s =>
              BalancedTensor.tmul (r • b i)
                (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s))))
            map_add' := fun s₁ s₂ => by
              have h1 : Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (s₁ + s₂))) =
                  (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s₁)) : Fin n → FreeBimod k Γ) +
                  Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s₂)) := by
                funext j'; by_cases hj : j' = j
                · subst hj; simp [Pi.single_eq_same]; exact congrArg FreeBimod.mk (TensorProduct.tmul_add 1 s₁ s₂)
                · simp [Pi.single_eq_of_ne hj]
              rw [h1, c.map_add', tmul_add_right]
            map_smul' := fun t s => by
              have h1 : Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (t • s))) =
                  (algebraMap k Γ t) • (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s)) : Fin n → FreeBimod k Γ) := by
                funext j'; by_cases hj : j' = j
                · subst hj; simp only [Pi.single_eq_same, Pi.smul_apply]
                  apply congrArg FreeBimod.mk
                  change (1 : Γ) ⊗ₜ[k] (t • s) = (algebraMap k Γ t * 1) ⊗ₜ[k] s
                  rw [mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
                · simp [Pi.single_eq_of_ne hj]
              change BalancedTensor.tmul (r • b i) (c.toFun _) = t • BalancedTensor.tmul (r • b i) (c.toFun _)
              rw [h1, c.map_smul_left', algebraMap_smul, tmul_smul_right] }
        map_add' := fun r₁ r₂ => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [add_smul, tmul_add_left]
        map_smul' := fun t r => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_assoc, tmul_smul_left] }).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
  have hcPiece_left : ∀ i j (r : Γ) u, cPiece i j (r • u) = r • cPiece i j u := fun i j r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      change BalancedTensor.tmul ((r * a₀) • b i) _ = r • BalancedTensor.tmul (a₀ • b i) _
      rw [mul_smul]; rfl
    | add z₁ z₂ h₁ h₂ =>
      change cPiece i j (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • cPiece i j (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hcPiece_right : ∀ i j (r : Γᵐᵒᵖ) u, cPiece i j (r • u) = r • cPiece i j u := fun i j r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      have h1 : Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (s * r.unop))) =
          r • (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s)) : Fin n → FreeBimod k Γ) := by
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]; rfl
        · simp [Pi.single_eq_of_ne hj]
      change BalancedTensor.tmul (a₀ • b i)
          (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (s * r.unop))))) =
        r • BalancedTensor.tmul (a₀ • b i)
          (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s))))
      rw [h1, c.map_smul_right']; rfl
    | add z₁ z₂ h₁ h₂ =>
      change cPiece i j (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • cPiece i j (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  let cHom : BimodHom Γ (Fin (d * n) → FreeBimod k Γ) (BalancedTensor k Γ B Y) :=
    { toFun := fun v => ∑ idx : Fin (d * n), cPiece (eIdx.symm idx).1 (eIdx.symm idx).2 (v idx)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul_left' := fun r v => by simp [hcPiece_left, Finset.smul_sum]
      map_smul_right' := fun r v => by simp [hcPiece_right, Finset.smul_sum] }
  refine ⟨d * n, aHom, cHom, fun z => ?_⟩
  induction z using balancedTensor_inductionOn with
  | tmul w x =>
    have hcomp : ∀ (j : Fin n) (u : FreeBimod k Γ),
        ∑ i : Fin d, cPiece i j (ψ i w u) = BalancedTensor.tmul w (c.toFun (Pi.single j u)) := by
      intro j ⟨z⟩
      induction z using TensorProduct.inductionOn with
      | tmul r s =>
        have hstep : ∀ i : Fin d,
            cPiece i j (ψ i w (FreeBimod.mk (r ⊗ₜ[k] s))) =
              BalancedTensor.tmul (h i (MulOpposite.op r • w) • b i)
                (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s)))) := fun _ => rfl
        simp_rw [hstep]
        have hsum : ∑ i : Fin d, BalancedTensor.tmul (k := k) (Γ := Γ) (h i (MulOpposite.op r • w) • b i)
              (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s)))) =
            BalancedTensor.tmul (∑ i : Fin d, h i (MulOpposite.op r • w) • b i)
              (c.toFun (Pi.single j (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] s)))) := by
          classical
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | insert i₀ S hi₀ ih =>
            rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ih, tmul_add_left]
        rw [hsum, hbh, tmul_balanced, ← c.map_smul_left']
        congr 2
        funext j'; by_cases hj : j' = j
        · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same]
          apply congrArg FreeBimod.mk
          change (r * 1) ⊗ₜ[k] s = r ⊗ₜ[k] s; rw [mul_one]
        · simp [Pi.single_eq_of_ne hj]
      | add z₁ z₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [hadd]
        simp_rw [map_add, Finset.sum_add_distrib]
        rw [h₁, h₂, ← tmul_add_right, ← c.map_add']
        congr 2
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
    change BalancedTensor.tmul w (f.toFun x) =
      ∑ idx : Fin (d * n), cPiece (eIdx.symm idx).1 (eIdx.symm idx).2 (ψ (eIdx.symm idx).1 w (a.toFun x (eIdx.symm idx).2))
    rw [Fintype.sum_equiv eIdx.symm _ (fun p : Fin d × Fin n => cPiece p.1 p.2 (ψ p.1 w (a.toFun x p.2)))
      (fun _ => rfl), Fintype.sum_prod_type_right]
    simp_rw [hcomp]
    have hsum_r : ∑ j : Fin n, BalancedTensor.tmul (k := k) (Γ := Γ) w (c.toFun (Pi.single j (a.toFun x j))) =
        BalancedTensor.tmul w (c.toFun (∑ j : Fin n, Pi.single j (a.toFun x j))) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hc0 : c.toFun 0 = 0 := by
          have := c.map_add' 0 0; rw [add_zero] at this
          exact add_left_cancel (this.symm.trans (add_zero _).symm)
        rw [hc0, tmul_zero_right]
      | insert j₀ S hj₀ ih =>
        rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, ih, c.map_add', tmul_add_right]
    rw [hsum_r, hac x]
    congr 2
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact (Pi.single_eq_same (M := fun _ : Fin n => FreeBimod k Γ) j (a.toFun x j)).symm
    · intro j' _ hj'
      exact Pi.single_eq_of_ne (M := fun _ : Fin n => FreeBimod k Γ) (Ne.symm hj') (a.toFun x j')
    · intro h'; exact absurd (Finset.mem_univ j) h'
  | add z₁ z₂ h₁ h₂ =>
    rw [(bimodTensorMap _ _).map_add', aHom.map_add', cHom.map_add', h₁, h₂]

/-- Symmetrically, for a right-projective finite-dimensional bimodule `B`, `f ⊗ 1_B` factors
through a projective bimodule whenever `f` does. -/
theorem factorsThroughProj_tensor_right {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f : BimodHom Γ X Y} (hf : FactorsThroughProjectiveBimodule k Γ f) :
    FactorsThroughProjectiveBimodule k Γ (bimodTensorMap (k := k) f (BimodHom.id B)) := by
  have : Module.Finite Γᵐᵒᵖ B := Module.Finite.of_restrictScalars_finite k Γᵐᵒᵖ B
  obtain ⟨d, m, g, hmg⟩ := exists_finite_right_dualBasis (Γ := Γ) (M := B)
  obtain ⟨n, a, c, hac⟩ := hf
  let eIdx : Fin d × Fin n ≃ Fin (d * n) := finProdFinEquiv
  -- `ψ i w (r ⊗_k s) = r ⊗_k (g i (s • w)).unop`.
  let ψ (i : Fin d) (w : B) : FreeBimod k Γ →ₗ[k] FreeBimod k Γ :=
    (TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun s => FreeBimod.mk (r ⊗ₜ[k] (g i (s • w)).unop)
            map_add' := fun s₁ s₂ => congrArg FreeBimod.mk (by
              change r ⊗ₜ[k] (g i ((s₁ + s₂) • w)).unop =
                r ⊗ₜ[k] (g i (s₁ • w)).unop + r ⊗ₜ[k] (g i (s₂ • w)).unop
              rw [add_smul, map_add, MulOpposite.unop_add, TensorProduct.tmul_add])
            map_smul' := fun t s => congrArg FreeBimod.mk (by
              change r ⊗ₜ[k] (g i ((t • s) • w)).unop = t • (r ⊗ₜ[k] (g i (s • w)).unop)
              have h1 : (g i ((t • s) • w)).unop = t • (g i (s • w)).unop := by
                rw [smul_assoc, ← algebraMap_smul Γᵐᵒᵖ t, map_smul, algebraMap_smul, MulOpposite.unop_smul]
              rw [h1, TensorProduct.tmul_smul]) }
        map_add' := fun r₁ r₂ => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          exact congrArg FreeBimod.mk (TensorProduct.add_tmul r₁ r₂ _)
        map_smul' := fun t r => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          exact congrArg FreeBimod.mk (TensorProduct.smul_tmul' t r _) }
    ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
  have hψ_add_w : ∀ i w₁ w₂ u, ψ i (w₁ + w₂) u = ψ i w₁ u + ψ i w₂ u := fun i w₁ w₂ ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul r s =>
      apply congrArg FreeBimod.mk
      change r ⊗ₜ[k] (g i (s • (w₁ + w₂))).unop =
        r ⊗ₜ[k] (g i (s • w₁)).unop + r ⊗ₜ[k] (g i (s • w₂)).unop
      rw [smul_add, map_add, MulOpposite.unop_add, TensorProduct.tmul_add]
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (w₁ + w₂) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        ψ i w₁ (FreeBimod.mk z₁ + FreeBimod.mk z₂) + ψ i w₂ (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, map_add, h₁, h₂]; abel
  have hψ_smul_k : ∀ i (t : k) w u, ψ i (t • w) u = t • ψ i w u := fun i t w ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul r s =>
      apply congrArg FreeBimod.mk
      change r ⊗ₜ[k] (g i (s • (t • w))).unop = t • (r ⊗ₜ[k] (g i (s • w)).unop)
      have h1 : (g i (s • (t • w))).unop = t • (g i (s • w)).unop := by
        rw [smul_comm, ← algebraMap_smul Γᵐᵒᵖ t, map_smul, algebraMap_smul, MulOpposite.unop_smul]
      rw [h1, TensorProduct.tmul_smul]
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (t • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        t • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, smul_add, h₁, h₂]
  have hψ_bal : ∀ i w (r : Γ) u, ψ i w (MulOpposite.op r • u) = ψ i (r • w) u := fun i w r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      apply congrArg FreeBimod.mk
      change a₀ ⊗ₜ[k] (g i ((s * r) • w)).unop = a₀ ⊗ₜ[k] (g i (s • (r • w))).unop
      rw [mul_smul]
    | add z₁ z₂ h₁ h₂ =>
      change ψ i w (MulOpposite.op r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        ψ i (r • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, h₁, h₂]
  have hψ_left : ∀ i (r : Γ) w u, ψ i w (r • u) = r • ψ i w u := fun i r w ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s => rfl
    | add z₁ z₂ h₁ h₂ =>
      change ψ i w (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hψ_right : ∀ i w (r : Γᵐᵒᵖ) u, ψ i (r • w) u = r • ψ i w u := fun i w r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      apply congrArg FreeBimod.mk
      change a₀ ⊗ₜ[k] (g i (s • (r • w))).unop = a₀ ⊗ₜ[k] ((g i (s • w)).unop * r.unop)
      rw [smul_comm, (g i).map_smul]; rfl
    | add z₁ z₂ h₁ h₂ =>
      change ψ i (r • w) (FreeBimod.mk z₁ + FreeBimod.mk z₂) =
        r • ψ i w (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [map_add, map_add, smul_add, h₁, h₂]
  let aLift : BalancedTensor k Γ X B →ₗ[k] (Fin (d * n) → FreeBimod k Γ) :=
    balancedLift
      { toFun := fun x =>
          { toFun := fun w idx => ψ (eIdx.symm idx).1 w (a.toFun x (eIdx.symm idx).2)
            map_add' := fun w₁ w₂ => by funext idx; exact hψ_add_w _ w₁ w₂ _
            map_smul' := fun t w => by funext idx; exact hψ_smul_k _ t w _ }
        map_add' := fun x₁ x₂ => LinearMap.ext fun w => by
          funext idx
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
          rw [a.map_add', Pi.add_apply, map_add]
        map_smul' := fun t x => LinearMap.ext fun w => by
          funext idx
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            Pi.smul_apply]
          have ha : a.toFun (t • x) (eIdx.symm idx).2 = t • a.toFun x (eIdx.symm idx).2 := by
            have := congrFun (a.map_smul_left' (algebraMap k Γ t) x) (eIdx.symm idx).2
            simpa [algebraMap_smul] using this
          rw [ha, map_smul] }
      (fun x r w => by
        funext idx
        change ψ _ w (a.toFun (MulOpposite.op r • x) _) = ψ _ (r • w) (a.toFun x _)
        rw [a.map_smul_right', Pi.smul_apply, hψ_bal])
  let aHom : BimodHom Γ (BalancedTensor k Γ X B) (Fin (d * n) → FreeBimod k Γ) :=
    { toFun := aLift
      map_add' := aLift.map_add
      map_smul_left' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul x w =>
          funext idx
          change ψ _ w (a.toFun (r • x) _) = r • ψ _ w (a.toFun x _)
          rw [a.map_smul_left', Pi.smul_apply, hψ_left]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      map_smul_right' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul x w => funext idx; exact hψ_right _ w r _
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
  let cPiece (i : Fin d) (j : Fin n) : FreeBimod k Γ →ₗ[k] BalancedTensor k Γ Y B :=
    (TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun s =>
              BalancedTensor.tmul
                (c.toFun (Pi.single j (FreeBimod.mk (r ⊗ₜ[k] (1 : Γ)))))
                (MulOpposite.op s • m i)
            map_add' := fun s₁ s₂ => by
              rw [MulOpposite.op_add, add_smul, tmul_add_right]
            map_smul' := fun t s => by
              change BalancedTensor.tmul _ (MulOpposite.op (t • s) • m i) =
                t • BalancedTensor.tmul _ (MulOpposite.op s • m i)
              rw [MulOpposite.op_smul, smul_assoc, tmul_smul_right] }
        map_add' := fun r₁ r₂ => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          have h1 : Pi.single j (FreeBimod.mk ((r₁ + r₂) ⊗ₜ[k] (1 : Γ))) =
              (Pi.single j (FreeBimod.mk (r₁ ⊗ₜ[k] (1 : Γ))) : Fin n → FreeBimod k Γ) +
              Pi.single j (FreeBimod.mk (r₂ ⊗ₜ[k] (1 : Γ))) := by
            funext j'; by_cases hj : j' = j
            · subst hj; simp [Pi.single_eq_same]; exact congrArg FreeBimod.mk (TensorProduct.add_tmul r₁ r₂ 1)
            · simp [Pi.single_eq_of_ne hj]
          rw [h1, c.map_add', tmul_add_left]
        map_smul' := fun t r => LinearMap.ext fun s => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          have h1 : Pi.single j (FreeBimod.mk ((t • r) ⊗ₜ[k] (1 : Γ))) =
              (algebraMap k Γ t) • (Pi.single j (FreeBimod.mk (r ⊗ₜ[k] (1 : Γ))) : Fin n → FreeBimod k Γ) := by
            funext j'; by_cases hj : j' = j
            · subst hj; simp only [Pi.single_eq_same, Pi.smul_apply]
              apply congrArg FreeBimod.mk
              change (t • r) ⊗ₜ[k] (1 : Γ) = (algebraMap k Γ t * r) ⊗ₜ[k] (1 : Γ)
              rw [Algebra.smul_def]
            · simp [Pi.single_eq_of_ne hj]
          rw [h1, c.map_smul_left', algebraMap_smul, tmul_smul_left] }
    ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
  have hcPiece_left : ∀ i j (r : Γ) u, cPiece i j (r • u) = r • cPiece i j u := fun i j r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      have h1 : Pi.single j (FreeBimod.mk ((r * a₀) ⊗ₜ[k] (1 : Γ))) =
          r • (Pi.single j (FreeBimod.mk (a₀ ⊗ₜ[k] (1 : Γ))) : Fin n → FreeBimod k Γ) := by
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]; rfl
        · simp [Pi.single_eq_of_ne hj]
      change BalancedTensor.tmul
          (c.toFun (Pi.single j (FreeBimod.mk ((r * a₀) ⊗ₜ[k] (1 : Γ))))) (MulOpposite.op s • m i) =
        r • BalancedTensor.tmul
          (c.toFun (Pi.single j (FreeBimod.mk (a₀ ⊗ₜ[k] (1 : Γ))))) (MulOpposite.op s • m i)
      rw [h1, c.map_smul_left']; rfl
    | add z₁ z₂ h₁ h₂ =>
      change cPiece i j (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • cPiece i j (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hcPiece_right : ∀ i j (r : Γᵐᵒᵖ) u, cPiece i j (r • u) = r • cPiece i j u := fun i j r ⟨z⟩ => by
    induction z using TensorProduct.inductionOn with
    | tmul a₀ s =>
      change BalancedTensor.tmul _ (MulOpposite.op (s * r.unop) • m i) =
        r • BalancedTensor.tmul _ (MulOpposite.op s • m i)
      rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]; rfl
    | add z₁ z₂ h₁ h₂ =>
      change cPiece i j (r • (FreeBimod.mk z₁ + FreeBimod.mk z₂)) =
        r • cPiece i j (FreeBimod.mk z₁ + FreeBimod.mk z₂)
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  let cHom : BimodHom Γ (Fin (d * n) → FreeBimod k Γ) (BalancedTensor k Γ Y B) :=
    { toFun := fun v => ∑ idx : Fin (d * n), cPiece (eIdx.symm idx).1 (eIdx.symm idx).2 (v idx)
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul_left' := fun r v => by simp [hcPiece_left, Finset.smul_sum]
      map_smul_right' := fun r v => by simp [hcPiece_right, Finset.smul_sum] }
  refine ⟨d * n, aHom, cHom, fun z => ?_⟩
  induction z using balancedTensor_inductionOn with
  | tmul x w =>
    have hcomp : ∀ (j : Fin n) (u : FreeBimod k Γ),
        ∑ i : Fin d, cPiece i j (ψ i w u) = BalancedTensor.tmul (c.toFun (Pi.single j u)) w := by
      intro j ⟨z⟩
      induction z using TensorProduct.inductionOn with
      | tmul r s =>
        have hstep : ∀ i : Fin d,
            cPiece i j (ψ i w (FreeBimod.mk (r ⊗ₜ[k] s))) =
              BalancedTensor.tmul (c.toFun (Pi.single j (FreeBimod.mk (r ⊗ₜ[k] (1 : Γ)))))
                (g i (s • w) • m i) := fun i => by
          change BalancedTensor.tmul _ (MulOpposite.op (g i (s • w)).unop • m i) = _
          rw [MulOpposite.op_unop]
        simp_rw [hstep]
        have hsum : ∑ i : Fin d, BalancedTensor.tmul (k := k) (Γ := Γ)
              (c.toFun (Pi.single j (FreeBimod.mk (r ⊗ₜ[k] (1 : Γ))))) (g i (s • w) • m i) =
            BalancedTensor.tmul (c.toFun (Pi.single j (FreeBimod.mk (r ⊗ₜ[k] (1 : Γ)))))
              (∑ i : Fin d, g i (s • w) • m i) := by
          classical
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | insert i₀ S hi₀ ih =>
            rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ih, tmul_add_right]
        rw [hsum, hmg, ← tmul_balanced, ← c.map_smul_right']
        congr 2
        funext j'; by_cases hj : j' = j
        · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same]
          apply congrArg FreeBimod.mk
          change r ⊗ₜ[k] (1 * s) = r ⊗ₜ[k] s; rw [one_mul]
        · simp [Pi.single_eq_of_ne hj]
      | add z₁ z₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [hadd]
        simp_rw [map_add, Finset.sum_add_distrib]
        rw [h₁, h₂, ← tmul_add_left, ← c.map_add']
        congr 2
        funext j'; by_cases hj : j' = j
        · subst hj; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj]
    change BalancedTensor.tmul (f.toFun x) w =
      ∑ idx : Fin (d * n), cPiece (eIdx.symm idx).1 (eIdx.symm idx).2 (ψ (eIdx.symm idx).1 w (a.toFun x (eIdx.symm idx).2))
    rw [Fintype.sum_equiv eIdx.symm _ (fun p : Fin d × Fin n => cPiece p.1 p.2 (ψ p.1 w (a.toFun x p.2)))
      (fun _ => rfl), Fintype.sum_prod_type_right]
    simp_rw [hcomp]
    have hsum_l : ∑ j : Fin n, BalancedTensor.tmul (k := k) (Γ := Γ) (c.toFun (Pi.single j (a.toFun x j))) w =
        BalancedTensor.tmul (c.toFun (∑ j : Fin n, Pi.single j (a.toFun x j))) w := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hc0 : c.toFun 0 = 0 := by
          have := c.map_add' 0 0; rw [add_zero] at this
          exact add_left_cancel (this.symm.trans (add_zero _).symm)
        rw [hc0, tmul_zero_left]
      | insert j₀ S hj₀ ih =>
        rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, ih, c.map_add', tmul_add_left]
    rw [hsum_l, hac x]
    congr 2
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact (Pi.single_eq_same (M := fun _ : Fin n => FreeBimod k Γ) j (a.toFun x j)).symm
    · intro j' _ hj'
      exact Pi.single_eq_of_ne (M := fun _ : Fin n => FreeBimod k Γ) (Ne.symm hj') (a.toFun x j')
    · intro h'; exact absurd (Finset.mem_univ j) h'
  | add z₁ z₂ h₁ h₂ =>
    rw [(bimodTensorMap _ _).map_add', aHom.map_add', cHom.map_add', h₁, h₂]

theorem stablyEq_tensor_left {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f g : BimodHom Γ X Y} (h : StablyEq k Γ f g) :
    StablyEq k Γ (bimodTensorMap (k := k) (BimodHom.id B) f)
      (bimodTensorMap (k := k) (BimodHom.id B) g) := by
  change FactorsThroughProjectiveBimodule k Γ
    (BimodHom.sub (bimodTensorMap (k := k) (BimodHom.id B) f)
      (bimodTensorMap (k := k) (BimodHom.id B) g))
  have heq : BimodHom.sub (bimodTensorMap (k := k) (BimodHom.id B) f)
        (bimodTensorMap (k := k) (BimodHom.id B) g) =
      bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.sub f g) := by
    ext z
    induction z using balancedTensor_inductionOn with
    | tmul b x =>
      change BalancedTensor.tmul (k := k) (Γ := Γ) b (f.toFun x) -
          BalancedTensor.tmul (k := k) (Γ := Γ) b (g.toFun x) =
        BalancedTensor.tmul (k := k) (Γ := Γ) b (f.toFun x - g.toFun x)
      rw [sub_eq_add_neg, sub_eq_add_neg, tmul_add_right]
      congr 1
      have hneg : BalancedTensor.tmul (k := k) (Γ := Γ) b (-g.toFun x) =
          -BalancedTensor.tmul (k := k) (Γ := Γ) b (g.toFun x) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← tmul_add_right, neg_add_cancel, tmul_zero_right]
      exact hneg.symm
    | add z₁ z₂ h₁ h₂ =>
      dsimp only [BimodHom.sub] at h₁ h₂ ⊢
      rw [(bimodTensorMap _ _).map_add', (bimodTensorMap _ _).map_add',
        (bimodTensorMap _ _).map_add', add_sub_add_comm, h₁, h₂]
  rw [heq]; exact factorsThroughProj_tensor_left (k := k) (B := B) h

theorem stablyEq_tensor_right {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f g : BimodHom Γ X Y} (h : StablyEq k Γ f g) :
    StablyEq k Γ (bimodTensorMap (k := k) f (BimodHom.id B))
      (bimodTensorMap (k := k) g (BimodHom.id B)) := by
  change FactorsThroughProjectiveBimodule k Γ
    (BimodHom.sub (bimodTensorMap (k := k) f (BimodHom.id B))
      (bimodTensorMap (k := k) g (BimodHom.id B)))
  have heq : BimodHom.sub (bimodTensorMap (k := k) f (BimodHom.id B))
        (bimodTensorMap (k := k) g (BimodHom.id B)) =
      bimodTensorMap (k := k) (BimodHom.sub f g) (BimodHom.id B) := by
    ext z
    induction z using balancedTensor_inductionOn with
    | tmul x b =>
      change BalancedTensor.tmul (k := k) (Γ := Γ) (f.toFun x) b -
          BalancedTensor.tmul (k := k) (Γ := Γ) (g.toFun x) b =
        BalancedTensor.tmul (k := k) (Γ := Γ) (f.toFun x - g.toFun x) b
      rw [sub_eq_add_neg, sub_eq_add_neg, tmul_add_left]
      congr 1
    | add z₁ z₂ h₁ h₂ =>
      dsimp only [BimodHom.sub] at h₁ h₂ ⊢
      rw [(bimodTensorMap _ _).map_add', (bimodTensorMap _ _).map_add',
        (bimodTensorMap _ _).map_add', add_sub_add_comm, h₁, h₂]
  rw [heq]; exact factorsThroughProj_tensor_right (k := k) (B := B) h

/-- **Lemma 5.12.** If both contractions `ε_L` and `ε_R : B ⊗_Γ B → B` are stably invertible,
then `ε_L` and `ε_R` are stably equal and admit a common stable inverse `Δ : B → B ⊗_Γ B`. -/
theorem exists_common_stable_inverse {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    StablyEq k Γ εL εR ∧
    ∃ Δ : BimodHom Γ B (BalancedTensor k Γ B B),
      StablyEq k Γ (εL.comp Δ) (BimodHom.id B) ∧
      StablyEq k Γ (Δ.comp εL) (BimodHom.id (BalancedTensor k Γ B B)) ∧
      StablyEq k Γ (εR.comp Δ) (BimodHom.id B) ∧
      StablyEq k Γ (Δ.comp εR) (BimodHom.id (BalancedTensor k Γ B B)) := by
  obtain ⟨ΔL, hΔL_left, hΔL_right⟩ := hIsoL
  obtain ⟨ΔR, hΔR_left, hΔR_right⟩ := hIsoR
  let α : BimodEquiv Γ (BalancedTensor k Γ (BalancedTensor k Γ B B) B)
      (BalancedTensor k Γ B (BalancedTensor k Γ B B)) := bimodAssoc (k := k) (Γ := Γ)
  -- Step 1: `εL ∘ (εL ⊗ 1_B) = εL ∘ (εR ⊗ 1_B)` on `(B ⊗ B) ⊗ B`.
  have hstep1 : εL.comp (bimodTensorMap (k := k) εL (BimodHom.id B)) =
      εL.comp (bimodTensorMap (k := k) εR (BimodHom.id B)) := by
    ext w
    induction w using balancedTensor_inductionOn with
    | tmul xy z =>
      induction xy using balancedTensor_inductionOn with
      | tmul x y =>
        change εL.toFun (BalancedTensor.tmul (εL.toFun (BalancedTensor.tmul x y)) z) =
          εL.toFun (BalancedTensor.tmul (εR.toFun (BalancedTensor.tmul x y)) z)
        rw [hεL, hεR, hεL, hεL, ε.map_smul_left', ε.map_smul_right']
        change (ε.toFun x * ε.toFun y) • z = (ε.toFun x * ε.toFun y) • z; rfl
      | add a b ha hb =>
        rw [tmul_add_left, (εL.comp _).map_add', (εL.comp _).map_add', ha, hb]
    | add w₁ w₂ h₁ h₂ =>
      rw [(εL.comp _).map_add', (εL.comp _).map_add', h₁, h₂]
  -- Cancel `εL` on the left via `ΔL`: `εL ⊗ 1_B ≈ εR ⊗ 1_B`.
  have hLR_right : StablyEq k Γ (bimodTensorMap (k := k) εL (BimodHom.id B))
      (bimodTensorMap (k := k) εR (BimodHom.id B)) := by
    have h1 := stablyEq_comp_right (k := k) hΔL_left (bimodTensorMap (k := k) εL (BimodHom.id B))
    have h2 := stablyEq_comp_right (k := k) hΔL_left (bimodTensorMap (k := k) εR (BimodHom.id B))
    have heq : (ΔL.comp εL).comp (bimodTensorMap (k := k) εL (BimodHom.id B)) =
        (ΔL.comp εL).comp (bimodTensorMap (k := k) εR (BimodHom.id B)) := by
      ext w
      exact congrArg ΔL.toFun (congrFun (congrArg BimodHom.toFun hstep1) w)
    exact stablyEq_trans (stablyEq_symm h1) (heq ▸ h2)
  -- Step 2: `εL ∘ (1_B ⊗ εR) ∘ α = εR ∘ (εL ⊗ 1_B)` and `εR ∘ (εR ⊗ 1_B) = εR ∘ (1_B ⊗ εR) ∘ α`.
  have hcomm1 : (εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom =
      εR.comp (bimodTensorMap (k := k) εL (BimodHom.id B)) := by
    ext w
    induction w using balancedTensor_inductionOn with
    | tmul xy z =>
      induction xy using balancedTensor_inductionOn with
      | tmul x y =>
        change εL.toFun (BalancedTensor.tmul x (εR.toFun (BalancedTensor.tmul y z))) =
          εR.toFun (BalancedTensor.tmul (εL.toFun (BalancedTensor.tmul x y)) z)
        rw [hεR, hεL, hεL, hεR, smul_comm]
      | add a b ha hb =>
        rw [tmul_add_left, ((εL.comp _).comp _).map_add', (εR.comp _).map_add', ha, hb]
    | add w₁ w₂ h₁ h₂ =>
      rw [((εL.comp _).comp _).map_add', (εR.comp _).map_add', h₁, h₂]
  have hcomm2 : εR.comp (bimodTensorMap (k := k) εR (BimodHom.id B)) =
      (εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom := by
    ext w
    induction w using balancedTensor_inductionOn with
    | tmul xy z =>
      induction xy using balancedTensor_inductionOn with
      | tmul x y =>
        change εR.toFun (BalancedTensor.tmul (εR.toFun (BalancedTensor.tmul x y)) z) =
          εR.toFun (BalancedTensor.tmul x (εR.toFun (BalancedTensor.tmul y z)))
        simp_rw [hεR]
        rw [ε.map_smul_right']
        change MulOpposite.op (ε.toFun z) • (MulOpposite.op (ε.toFun y) • x) =
          MulOpposite.op (ε.toFun y * ε.toFun z) • x
        rw [MulOpposite.op_mul, mul_smul]
      | add a b ha hb =>
        rw [tmul_add_left, (εR.comp _).map_add', ((εR.comp _).comp _).map_add', ha, hb]
    | add w₁ w₂ h₁ h₂ =>
      rw [(εR.comp _).map_add', ((εR.comp _).comp _).map_add', h₁, h₂]
  -- Hence `εL ∘ (1_B ⊗ εR) ≈ εR ∘ (1_B ⊗ εR)`.
  have hstep2 : StablyEq k Γ (εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR))
      (εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)) := by
    have hα : StablyEq k Γ
        ((εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom)
        ((εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom) := by
      rw [hcomm1, ← hcomm2]
      exact stablyEq_comp_left (k := k) εR hLR_right
    have hcancel := stablyEq_comp_right (k := k) hα α.symm.toBimodHom
    have hL : ((εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom).comp α.symm.toBimodHom =
        εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR) := by
      ext z; exact congrArg (εL.comp _).toFun (α.right_inv z)
    have hR : ((εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp α.toBimodHom).comp α.symm.toBimodHom =
        εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR) := by
      ext z; exact congrArg (εR.comp _).toFun (α.right_inv z)
    rwa [hL, hR] at hcancel
  -- Cancel `1_B ⊗ εR` on the right via `1_B ⊗ ΔR`: `εL ≈ εR`.
  have h1ΔR : StablyEq k Γ
      ((bimodTensorMap (k := k) (BimodHom.id B) εR).comp (bimodTensorMap (k := k) (BimodHom.id B) ΔR))
      (BimodHom.id (BalancedTensor k Γ B B)) := by
    have hcomp : (bimodTensorMap (k := k) (BimodHom.id B) εR).comp
          (bimodTensorMap (k := k) (BimodHom.id B) ΔR) =
        bimodTensorMap (k := k) (BimodHom.id B) (εR.comp ΔR) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul x y => rfl
      | add z₁ z₂ h₁ h₂ =>
        rw [((bimodTensorMap _ _).comp _).map_add', (bimodTensorMap _ _).map_add', h₁, h₂]
    have hid : bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id B) =
        BimodHom.id (BalancedTensor k Γ B B) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul x y => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    rw [hcomp, ← hid]
    exact stablyEq_tensor_left (k := k) (B := B) hΔR_right
  have hEqLR : StablyEq k Γ εL εR := by
    have hA := stablyEq_comp_left (k := k) εL h1ΔR
    have hB := stablyEq_comp_left (k := k) εR h1ΔR
    have hC := stablyEq_comp_right (k := k) hstep2 (bimodTensorMap (k := k) (BimodHom.id B) ΔR)
    have hAL : εL.comp ((bimodTensorMap (k := k) (BimodHom.id B) εR).comp
          (bimodTensorMap (k := k) (BimodHom.id B) ΔR)) =
        (εL.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp
          (bimodTensorMap (k := k) (BimodHom.id B) ΔR) := rfl
    have hBR : εR.comp ((bimodTensorMap (k := k) (BimodHom.id B) εR).comp
          (bimodTensorMap (k := k) (BimodHom.id B) ΔR)) =
        (εR.comp (bimodTensorMap (k := k) (BimodHom.id B) εR)).comp
          (bimodTensorMap (k := k) (BimodHom.id B) ΔR) := rfl
    exact stablyEq_trans (stablyEq_symm hA) (stablyEq_trans (hAL ▸ hC) (hBR ▸ hB))
  refine ⟨hEqLR, ΔL, hΔL_right, hΔL_left, ?_, ?_⟩
  · exact stablyEq_trans (stablyEq_comp_right (k := k) (stablyEq_symm hEqLR) ΔL) hΔL_right
  · exact stablyEq_trans (stablyEq_comp_left (k := k) ΔL (stablyEq_symm hEqLR)) hΔL_left

end BimodTensorFun

/-! ### 3. Cyclic forms `H(X)` and ordinary module character spaces `Ch(X)` -/

section CyclicAndCharacters

variable (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]

/-- The space `H(X) = { φ : X →ₗ[k] k | ∀ r x, φ (r • x) = φ (op r • x) }` of cyclic `k`-linear
forms on a `Γ`-bimodule `X`. -/
def CyclicForms (X : Type u) [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X] :
    Submodule k (X →ₗ[k] k) where
  carrier := { φ | ∀ (r : Γ) (x : X), φ (r • x) = φ (MulOpposite.op r • x) }
  add_mem' {φ₁ φ₂} h₁ h₂ r x := by
    simp only [LinearMap.add_apply, h₁ r x, h₂ r x]
  zero_mem' _ _ := rfl
  smul_mem' c {φ} h r x := by
    simp only [LinearMap.smul_apply, h r x]

variable {k Γ}

/-- Pullback `g^* : H(Y) →ₗ[k] H(X)` along a bimodule homomorphism `g : X → Y`. -/
def CyclicForms.pullback {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X] [IsScalarTower k Γ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y] [IsScalarTower k Γ Y]
    (g : BimodHom Γ X Y) : CyclicForms k Γ Y →ₗ[k] CyclicForms k Γ X where
  toFun φ := ⟨φ.1.comp (g.toLinearMap (k := k)), fun r x => by
    change φ.1 (g.toFun (r • x)) = φ.1 (g.toFun (MulOpposite.op r • x))
    rw [g.map_smul_left', g.map_smul_right']
    exact φ.2 r (g.toFun x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem CyclicForms.pullback_apply {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X] [IsScalarTower k Γ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y] [IsScalarTower k Γ Y]
    (g : BimodHom Γ X Y) (φ : CyclicForms k Γ Y) (x : X) :
    (CyclicForms.pullback g φ).1 x = φ.1 (g.toFun x) := rfl

/-- Rotation isomorphism `H(X ⊗_Γ Y) ≃ₗ[k] H(Y ⊗_Γ X)` sending `φ ↦ (y ⊗ x ↦ φ (x ⊗ y))`. -/
noncomputable def CyclicForms.rotate {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] :
    CyclicForms k Γ (BalancedTensor k Γ X Y) ≃ₗ[k]
      CyclicForms k Γ (BalancedTensor k Γ Y X) :=
  let rotMap (X Y : Type u)
      [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
      [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
      [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
      [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y] :
      CyclicForms k Γ (BalancedTensor k Γ X Y) →ₗ[k]
        CyclicForms k Γ (BalancedTensor k Γ Y X) :=
    { toFun := fun φ =>
        ⟨balancedLift
          { toFun := fun y =>
              { toFun := fun x => φ.1 (BalancedTensor.tmul x y)
                map_add' := fun x₁ x₂ => by rw [tmul_add_left, map_add]
                map_smul' := fun c x => by rw [tmul_smul_left, map_smul]; rfl }
            map_add' := fun y₁ y₂ => LinearMap.ext fun x => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
              rw [tmul_add_right, map_add]
            map_smul' := fun c y => LinearMap.ext fun x => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
              rw [tmul_smul_right, map_smul] }
          (fun y r x => by
            change φ.1 (BalancedTensor.tmul x (MulOpposite.op r • y)) =
              φ.1 (BalancedTensor.tmul (r • x) y)
            exact (φ.2 r (BalancedTensor.tmul x y)).symm),
         fun r z => by
          induction z using balancedTensor_inductionOn with
          | tmul y x =>
            change φ.1 (BalancedTensor.tmul x (r • y)) =
              φ.1 (BalancedTensor.tmul (MulOpposite.op r • x) y)
            rw [tmul_balanced]
          | add z₁ z₂ h₁ h₂ => rw [smul_add, smul_add, map_add, map_add, h₁, h₂]⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (balancedTensor_linearMap_ext fun y x => rfl)
      map_smul' := fun c φ => Subtype.ext (balancedTensor_linearMap_ext fun y x => rfl) }
  LinearEquiv.ofLinearMap (rotMap X Y) (rotMap Y X)
    (LinearMap.ext fun φ => Subtype.ext (balancedTensor_linearMap_ext fun y x => rfl))
    (LinearMap.ext fun φ => Subtype.ext (balancedTensor_linearMap_ext fun x y => rfl))

@[simp]
theorem CyclicForms.rotate_tmul {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (φ : CyclicForms k Γ (BalancedTensor k Γ X Y)) (y : Y) (x : X) :
    (CyclicForms.rotate φ).1 (BalancedTensor.tmul y x) = φ.1 (BalancedTensor.tmul x y) := rfl

/-- Opposite identification `H_{Γᵐᵒᵖ}(Xᵒᵖ) ≃ₗ[k] H_Γ(X)`. -/
def CyclicForms.opEquiv {X : Type u} [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X] :
    CyclicForms k Γᵐᵒᵖ (BimodOp X) ≃ₗ[k] CyclicForms k Γ X where
  toFun φ :=
    ⟨{ toFun := fun x => φ.1 ⟨x⟩
       map_add' := fun x₁ x₂ => φ.1.map_add ⟨x₁⟩ ⟨x₂⟩
       map_smul' := fun c x => φ.1.map_smul c ⟨x⟩ },
     fun r x => (φ.2 (MulOpposite.op r) ⟨x⟩).symm⟩
  invFun ψ :=
    ⟨{ toFun := fun x => ψ.1 x.val
       map_add' := fun x₁ x₂ => ψ.1.map_add x₁.val x₂.val
       map_smul' := fun c x => ψ.1.map_smul c x.val },
     fun r x => (ψ.2 r.unop x.val).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Free-bimodule cyclic forms identification `(V →ₗ[k] k) ≃ₗ[k] H(V ⊗_Γ (Γ ⊗_k Γ))`
sending `ℓ ↦ (w ⊗ (a ⊗_k c) ↦ ℓ (c • (op a • w)))` (Lemma 5.10(1)). -/
noncomputable def CyclicForms.freeEquiv {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V] :
    (V →ₗ[k] k) ≃ₗ[k] CyclicForms k Γ (BalancedTensor k Γ V (FreeBimod k Γ)) :=
  let toF (ℓ : V →ₗ[k] k) : BalancedTensor k Γ V (FreeBimod k Γ) →ₗ[k] k :=
    balancedLift
      { toFun := fun w =>
          (TensorProduct.lift
            { toFun := fun a =>
                { toFun := fun c => ℓ (c • (MulOpposite.op a • w))
                  map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
                  map_smul' := fun t c => by rw [smul_assoc, map_smul]; rfl }
              map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                rw [MulOpposite.op_add, add_smul, smul_add, map_add]
              map_smul' := fun t a => LinearMap.ext fun c => by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                rw [MulOpposite.op_smul, smul_assoc, smul_comm c t, map_smul] }
          ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
        map_add' := fun w₁ w₂ => LinearMap.ext fun ⟨z⟩ => by
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ (c • (MulOpposite.op a • (w₁ + w₂))) =
              ℓ (c • (MulOpposite.op a • w₁)) + ℓ (c • (MulOpposite.op a • w₂))
            rw [smul_add, smul_add, map_add]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            dsimp only [LinearMap.add_apply] at h₁ h₂ ⊢
            rw [hadd, map_add, map_add, map_add, h₁, h₂]; abel
        map_smul' := fun t w => LinearMap.ext fun ⟨z⟩ => by
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ (c • (MulOpposite.op a • (t • w))) = t • ℓ (c • (MulOpposite.op a • w))
            rw [smul_comm (MulOpposite.op a) t, smul_comm c t, map_smul]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            dsimp only [LinearMap.smul_apply, RingHom.id_apply] at h₁ h₂ ⊢
            rw [hadd, map_add, map_add, smul_add, h₁, h₂] }
      (fun w r ⟨z⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul a c =>
          change ℓ (c • (MulOpposite.op a • (MulOpposite.op r • w))) =
            ℓ (c • (MulOpposite.op (r * a) • w))
          rw [smul_smul, ← MulOpposite.op_mul]
        | add z₁ z₂ h₁ h₂ =>
          change TensorProduct.lift _ (z₁ + z₂) =
            TensorProduct.lift _ (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (z₁ + z₂))
          rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
  { toFun := fun ℓ =>
      ⟨toF ℓ, fun r x => by
        induction x using balancedTensor_inductionOn with
        | tmul w u =>
          cases u with | mk z =>
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ (c • (MulOpposite.op a • (r • w))) =
              ℓ ((c * r) • (MulOpposite.op a • w))
            rw [← smul_comm r (MulOpposite.op a) w, mul_smul]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            rw [hadd, tmul_add_right, smul_add, smul_add, map_add, map_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => rw [smul_add, smul_add, map_add, map_add, h₁, h₂]⟩
    invFun := fun φ =>
      { toFun := fun w => φ.1 (BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))))
        map_add' := fun w₁ w₂ => by rw [tmul_add_left, map_add]
        map_smul' := fun c w => by rw [tmul_smul_left, map_smul]; rfl }
    left_inv := fun ℓ => LinearMap.ext fun w => by
      change ℓ ((1 : Γ) • (MulOpposite.op (1 : Γ) • w)) = ℓ w
      rw [MulOpposite.op_one, one_smul, one_smul]
    right_inv := fun φ => Subtype.ext (balancedTensor_linearMap_ext fun w ⟨z⟩ => by
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        change φ.1 (BalancedTensor.tmul (c • (MulOpposite.op a • w)) (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) =
          φ.1 (BalancedTensor.tmul w (FreeBimod.mk (a ⊗ₜ[k] c)))
        have h1 : BalancedTensor.tmul (k := k) (Γ := Γ) (c • (MulOpposite.op a • w))
              (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) =
            c • BalancedTensor.tmul (MulOpposite.op a • w) (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) := rfl
        rw [h1, φ.2 c]
        have h2 : MulOpposite.op c • BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op a • w)
              (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) =
            BalancedTensor.tmul (MulOpposite.op a • w) (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] c)) := by
          change BalancedTensor.tmul (MulOpposite.op a • w)
              (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) = _
          congr 1; apply congrArg FreeBimod.mk
          change (1 : Γ) ⊗ₜ[k] (1 * c) = (1 : Γ) ⊗ₜ[k] c; rw [one_mul]
        rw [h2, tmul_balanced]
        congr 2; apply congrArg FreeBimod.mk
        change (a * 1) ⊗ₜ[k] c = a ⊗ₜ[k] c; rw [mul_one]
      | add z₁ z₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂])
    map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (balancedTensor_linearMap_ext fun w ⟨z⟩ => by
      induction z using TensorProduct.inductionOn with
      | tmul a c => rfl
      | add z₁ z₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂])
    map_smul' := fun t ℓ => Subtype.ext (balancedTensor_linearMap_ext fun w ⟨z⟩ => by
      induction z using TensorProduct.inductionOn with
      | tmul a c => rfl
      | add z₁ z₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
        rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂]) }

@[simp]
theorem CyclicForms.freeEquiv_tmul {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V]
    (ℓ : V →ₗ[k] k) (w : V) (a c : Γ) :
    (CyclicForms.freeEquiv (k := k) (Γ := Γ) ℓ).1
      (BalancedTensor.tmul w (FreeBimod.mk (a ⊗ₜ[k] c))) =
      ℓ (c • (MulOpposite.op a • w)) := rfl

/-- The character functional `χ_{M, u}(x) = tr_M(v ↦ u (v ⊗ x))` associated to a finite-dimensional
right `Γ`-module `M` and a right `Γ`-linear map `u : M ⊗_Γ X →ₗ[Γᵐᵒᵖ] M`. -/
noncomputable def charFunctional {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M]
    (u : BalancedTensor k Γ M X →ₗ[Γᵐᵒᵖ] M) : X →ₗ[k] k :=
  let act : X →ₗ[k] (M →ₗ[k] M) :=
    { toFun := fun x =>
        { toFun := fun v => u (BalancedTensor.tmul v x)
          map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
          map_smul' := fun c v => by
            change u (BalancedTensor.tmul (c • v) x) = c • u (BalancedTensor.tmul v x)
            rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [tmul_add_right, map_add]
      map_smul' := fun c x => LinearMap.ext fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
  (LinearMap.trace k M).comp act

/-- Every character functional `χ_{M, u}` is cyclic (`∈ CyclicForms k Γ X`). -/
theorem charFunctional_mem_cyclicForms {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M]
    (u : BalancedTensor k Γ M X →ₗ[Γᵐᵒᵖ] M) :
    charFunctional (k := k) (Γ := Γ) M u ∈ CyclicForms k Γ X := by
  intro r x
  let μx : M →ₗ[k] M :=
    { toFun := fun v => u (BalancedTensor.tmul v x)
      map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
      map_smul' := fun c v => by
        change u (BalancedTensor.tmul (c • v) x) = c • u (BalancedTensor.tmul v x)
        rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
  let mr : M →ₗ[k] M :=
    { toFun := fun v => MulOpposite.op r • v
      map_add' := fun v₁ v₂ => smul_add (MulOpposite.op r) v₁ v₂
      map_smul' := fun c v => (smul_comm c (MulOpposite.op r) v).symm }
  let μrx : M →ₗ[k] M :=
    { toFun := fun v => u (BalancedTensor.tmul v (r • x))
      map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
      map_smul' := fun c v => by
        change u (BalancedTensor.tmul (c • v) (r • x)) = c • u (BalancedTensor.tmul v (r • x))
        rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
  let μxr : M →ₗ[k] M :=
    { toFun := fun v => u (BalancedTensor.tmul v (MulOpposite.op r • x))
      map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
      map_smul' := fun c v => by
        change u (BalancedTensor.tmul (c • v) (MulOpposite.op r • x)) =
          c • u (BalancedTensor.tmul v (MulOpposite.op r • x))
        rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
  have h1 : μrx = μx.comp mr := by
    ext v; exact congrArg u (tmul_balanced v r x).symm
  have h2 : μxr = mr.comp μx := by
    ext v
    change u (MulOpposite.op r • BalancedTensor.tmul v x) = MulOpposite.op r • u (BalancedTensor.tmul v x)
    exact map_smul u (MulOpposite.op r) _
  change LinearMap.trace k M μrx = LinearMap.trace k M μxr
  rw [h1, h2]
  exact LinearMap.trace_comp_comm' mr μx

/-- The character space `Ch k Γ X ≤ (X →ₗ[k] k)` (Definition 5.4). -/
def Ch (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (X : Type u) [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    Submodule k (X →ₗ[k] k) :=
  Submodule.span k
    { φ : X →ₗ[k] k | ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M)
      (_ : Module Γᵐᵒᵖ M) (_ : IsScalarTower k Γᵐᵒᵖ M) (_ : Module.Finite k M)
      (u : BalancedTensor k Γ M X →ₗ[Γᵐᵒᵖ] M),
      φ = charFunctional (k := k) (Γ := Γ) M u }

theorem charFunctional_mem_Ch {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M]
    (u : BalancedTensor k Γ M X →ₗ[Γᵐᵒᵖ] M) :
    charFunctional (k := k) (Γ := Γ) M u ∈ Ch k Γ X :=
  Submodule.subset_span ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, u, rfl⟩

theorem ch_le_cyclicForms (X : Type u) [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    Ch k Γ X ≤ CyclicForms k Γ X := by
  rw [Ch, Submodule.span_le]
  rintro φ ⟨M, _, _, _, _, _, u, rfl⟩
  exact charFunctional_mem_cyclicForms M u

/-- The character space viewed as a `k`-submodule of `CyclicForms k Γ X`. -/
def chSubCyclic (k : Type u) [Field k] (Γ : Type u) [Ring Γ] [Algebra k Γ]
    (X : Type u) [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X] :
    Submodule k (CyclicForms k Γ X) :=
  (Ch k Γ X).comap (CyclicForms k Γ X).subtype

@[simp]
theorem mem_chSubCyclic {X : Type u} [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    (φ : CyclicForms k Γ X) :
    φ ∈ chSubCyclic k Γ X ↔ φ.1 ∈ Ch k Γ X := Iff.rfl

/-- Lemma 5.5(1): pullback preserves `Ch`. -/
theorem pullback_mem_chSubCyclic {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (g : BimodHom Γ X Y) {φ : CyclicForms k Γ Y} (hφ : φ ∈ chSubCyclic k Γ Y) :
    CyclicForms.pullback g φ ∈ chSubCyclic k Γ X := by
  rw [mem_chSubCyclic] at hφ ⊢
  change φ.1.comp (g.toLinearMap (k := k)) ∈ Ch k Γ X
  have hgen : ∀ f ∈ Ch k Γ Y, f.comp (g.toLinearMap (k := k)) ∈ Ch k Γ X := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem ψ hψ =>
      rcases hψ with ⟨M, _, _, _, _, _, u, rfl⟩
      let gM : BalancedTensor k Γ M X →ₗ[Γᵐᵒᵖ] BalancedTensor k Γ M Y :=
        let gMk := balancedMap (k := k) (Γ := Γ) (LinearMap.id : M →ₗ[k] M) (g.toLinearMap (k := k))
          (fun _ _ => rfl) g.map_smul_left'
        { toFun := gMk
          map_add' := gMk.map_add
          map_smul' := fun r z => by
            induction z using balancedTensor_inductionOn with
            | tmul v x =>
              change BalancedTensor.tmul v (g.toFun (r • x)) = BalancedTensor.tmul v (r • g.toFun x)
              rw [g.map_smul_right']
            | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
      have heq : (charFunctional (k := k) (Γ := Γ) M u).comp (g.toLinearMap (k := k)) =
          charFunctional (k := k) (Γ := Γ) M (u.comp gM) := rfl
      rw [heq]
      exact charFunctional_mem_Ch M (u.comp gM)
    | zero => exact Submodule.zero_mem _
    | add ψ₁ ψ₂ _ _ h₁ h₂ =>
      have : (ψ₁ + ψ₂).comp (g.toLinearMap (k := k)) =
          ψ₁.comp (g.toLinearMap (k := k)) + ψ₂.comp (g.toLinearMap (k := k)) := by ext x; rfl
      rw [this]; exact Submodule.add_mem _ h₁ h₂
    | smul c ψ _ h =>
      have : (c • ψ).comp (g.toLinearMap (k := k)) = c • ψ.comp (g.toLinearMap (k := k)) := by ext x; rfl
      rw [this]; exact Submodule.smul_mem _ c h
  exact hgen φ.1 hφ

/-- Lemma 5.5(3): rotation preserves `Ch`. -/
theorem rotate_mem_chSubCyclic {X Y : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {φ : CyclicForms k Γ (BalancedTensor k Γ X Y)}
    (hφ : φ ∈ chSubCyclic k Γ (BalancedTensor k Γ X Y)) :
    CyclicForms.rotate φ ∈ chSubCyclic k Γ (BalancedTensor k Γ Y X) := by
  have hmem : ∀ ψ (hψ : ψ ∈ Ch k Γ (BalancedTensor k Γ X Y)),
      (CyclicForms.rotate ⟨ψ, ch_le_cyclicForms (BalancedTensor k Γ X Y) hψ⟩).1 ∈
        Ch k Γ (BalancedTensor k Γ Y X) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨M, _, _, _, _, _, u, rfl⟩
      -- Construct `u' : (M ⊗ X) ⊗ (Y ⊗ X) →ₗ[Γᵐᵒᵖ] (M ⊗ X)` sending `w ⊗ (y ⊗ x) ↦ u (w ⊗ y) ⊗ x`.
      let eAssoc := balancedAssoc (k := k) (Γ := Γ) (X := M) (Y := X) (Z := Y)
      let u'k : BalancedTensor k Γ (BalancedTensor k Γ M X) (BalancedTensor k Γ Y X) →ₗ[k]
          BalancedTensor k Γ M X :=
        balancedLift
          { toFun := fun w =>
              balancedLift
                { toFun := fun y =>
                    { toFun := fun x => BalancedTensor.tmul (u (eAssoc (BalancedTensor.tmul w y))) x
                      map_add' := fun x₁ x₂ => tmul_add_right _ x₁ x₂
                      map_smul' := fun c x => tmul_smul_right c _ x }
                  map_add' := fun y₁ y₂ => LinearMap.ext fun x => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                    rw [tmul_add_right, map_add, map_add, tmul_add_left]
                  map_smul' := fun c y => LinearMap.ext fun x => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                    rw [tmul_smul_right, map_smul, ← algebraMap_smul Γᵐᵒᵖ c, map_smul,
                      algebraMap_smul, tmul_smul_left] }
                (fun y r x => by
                  change BalancedTensor.tmul (k := k) (Γ := Γ)
                      (u (eAssoc (BalancedTensor.tmul w (MulOpposite.op r • y)))) x =
                    BalancedTensor.tmul (k := k) (Γ := Γ)
                      (u (eAssoc (BalancedTensor.tmul w y))) (r • x)
                  have hact : eAssoc (BalancedTensor.tmul w (MulOpposite.op r • y)) =
                      MulOpposite.op r • eAssoc (BalancedTensor.tmul w y) := by
                    induction w using balancedTensor_inductionOn with
                    | tmul v x₀ => rfl
                    | add w₁ w₂ h₁ h₂ =>
                      rw [tmul_add_left, map_add, tmul_add_left, map_add, smul_add, h₁, h₂]
                  rw [hact, map_smul, tmul_balanced])
            map_add' := fun w₁ w₂ => balancedTensor_linearMap_ext fun y x => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
              change BalancedTensor.tmul (k := k) (Γ := Γ) (u (eAssoc (BalancedTensor.tmul (w₁ + w₂) y))) x =
                BalancedTensor.tmul (k := k) (Γ := Γ) (u (eAssoc (BalancedTensor.tmul w₁ y))) x +
                BalancedTensor.tmul (k := k) (Γ := Γ) (u (eAssoc (BalancedTensor.tmul w₂ y))) x
              rw [tmul_add_left, map_add, map_add, tmul_add_left]
            map_smul' := fun c w => balancedTensor_linearMap_ext fun y x => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
              change BalancedTensor.tmul (k := k) (Γ := Γ) (u (eAssoc (BalancedTensor.tmul (c • w) y))) x =
                c • BalancedTensor.tmul (k := k) (Γ := Γ) (u (eAssoc (BalancedTensor.tmul w y))) x
              rw [tmul_smul_left, map_smul, ← algebraMap_smul Γᵐᵒᵖ c, map_smul,
                algebraMap_smul, tmul_smul_left] }
          (fun w r yx => by
            induction yx using balancedTensor_inductionOn with
            | tmul y x =>
              change BalancedTensor.tmul (k := k) (Γ := Γ)
                  (u (eAssoc (BalancedTensor.tmul (MulOpposite.op r • w) y))) x =
                BalancedTensor.tmul (k := k) (Γ := Γ)
                  (u (eAssoc (BalancedTensor.tmul w (r • y)))) x
              rw [tmul_balanced]
            | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb])
      let u' : BalancedTensor k Γ (BalancedTensor k Γ M X) (BalancedTensor k Γ Y X) →ₗ[Γᵐᵒᵖ]
          BalancedTensor k Γ M X :=
        { toFun := u'k
          map_add' := u'k.map_add
          map_smul' := fun r z => by
            induction z using balancedTensor_inductionOn with
            | tmul w yx =>
              induction yx using balancedTensor_inductionOn with
              | tmul y x => rfl
              | add a b ha hb =>
                rw [tmul_add_right, smul_add, map_add, map_add, smul_add, ha, hb]
            | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
      have heq : (CyclicForms.rotate ⟨charFunctional (k := k) (Γ := Γ) M u,
            charFunctional_mem_cyclicForms M u⟩).1 =
          charFunctional (k := k) (Γ := Γ) (BalancedTensor k Γ M X) u' := by
        apply balancedTensor_linearMap_ext; intro y x
        let ax : M →ₗ[k] BalancedTensor k Γ M X :=
          { toFun := fun v => BalancedTensor.tmul v x
            map_add' := fun v₁ v₂ => tmul_add_left v₁ v₂ x
            map_smul' := fun c v => tmul_smul_left c v x }
        let cy : BalancedTensor k Γ M X →ₗ[k] M :=
          { toFun := fun w => u (eAssoc (BalancedTensor.tmul w y))
            map_add' := fun w₁ w₂ => by rw [tmul_add_left, map_add, map_add]
            map_smul' := fun c w => by
              change u (eAssoc (BalancedTensor.tmul (c • w) y)) = c • u (eAssoc (BalancedTensor.tmul w y))
              rw [tmul_smul_left, map_smul, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
        have hL : (CyclicForms.rotate ⟨charFunctional (k := k) (Γ := Γ) M u,
              charFunctional_mem_cyclicForms M u⟩).1 (BalancedTensor.tmul y x) =
            LinearMap.trace k M (cy.comp ax) := rfl
        have hR : charFunctional (k := k) (Γ := Γ) (BalancedTensor k Γ M X) u'
              (BalancedTensor.tmul y x) =
            LinearMap.trace k (BalancedTensor k Γ M X) (ax.comp cy) := rfl
        rw [hL, hR]
        exact LinearMap.trace_comp_comm' ax cy
      rw [heq]
      exact charFunctional_mem_Ch (BalancedTensor k Γ M X) u'
    | zero =>
      change (CyclicForms.rotate (0 : CyclicForms k Γ (BalancedTensor k Γ X Y))).1 ∈ _
      rw [map_zero]; exact Submodule.zero_mem _
    | add f₁ f₂ hf₁ hf₂ h₁ h₂ =>
      let φ₁ : CyclicForms k Γ (BalancedTensor k Γ X Y) := ⟨f₁, ch_le_cyclicForms _ hf₁⟩
      let φ₂ : CyclicForms k Γ (BalancedTensor k Γ X Y) := ⟨f₂, ch_le_cyclicForms _ hf₂⟩
      have hsum : (⟨f₁ + f₂, ch_le_cyclicForms _ (Submodule.add_mem _ hf₁ hf₂)⟩ :
            CyclicForms k Γ (BalancedTensor k Γ X Y)) = φ₁ + φ₂ := rfl
      rw [hsum, map_add]
      exact Submodule.add_mem _ h₁ h₂
    | smul c f hf h =>
      let φ₁ : CyclicForms k Γ (BalancedTensor k Γ X Y) := ⟨f, ch_le_cyclicForms _ hf⟩
      have hsm : (⟨c • f, ch_le_cyclicForms _ (Submodule.smul_mem _ c hf)⟩ :
            CyclicForms k Γ (BalancedTensor k Γ X Y)) = c • φ₁ := rfl
      rw [hsm, map_smul]
      exact Submodule.smul_mem _ c h
  exact hmem φ.1 hφ

/-- Lemma 5.5(4): opposite identification preserves `Ch`. -/
theorem opEquiv_mem_chSubCyclic {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    {φ : CyclicForms k Γᵐᵒᵖ (BimodOp X)}
    (hφ : φ ∈ chSubCyclic k Γᵐᵒᵖ (BimodOp X)) :
    CyclicForms.opEquiv φ ∈ chSubCyclic k Γ X := by
  have hmem : ∀ ψ (hψ : ψ ∈ Ch k Γᵐᵒᵖ (BimodOp X)),
      (CyclicForms.opEquiv ⟨ψ, ch_le_cyclicForms (BimodOp X) hψ⟩).1 ∈ Ch k Γ X := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨M', _, _, _, _, _, u', rfl⟩
      -- Dualize `M'` (`Module Γᵐᵒᵖᵐᵒᵖ M'`) to `DM' := Module.Dual k M'` as a right `Γ`-module.
      let : Module Γᵐᵒᵖ (Module.Dual k M') :=
        { smul := fun r ℓ =>
            { toFun := fun v => ℓ (MulOpposite.op r • v)
              map_add' := fun v₁ v₂ => by rw [smul_add, map_add]
              map_smul' := fun c v => by rw [smul_comm, map_smul]; rfl }
          one_smul := fun ℓ => LinearMap.ext fun v => by
            change ℓ (MulOpposite.op (1 : Γᵐᵒᵖ) • v) = ℓ v; rw [MulOpposite.op_one, one_smul]
          mul_smul := fun r s ℓ => LinearMap.ext fun v => by
            change ℓ (MulOpposite.op (r * s) • v) = ℓ (MulOpposite.op s • (MulOpposite.op r • v))
            rw [MulOpposite.op_mul, mul_smul]
          smul_zero := fun r => LinearMap.ext fun v => rfl
          smul_add := fun r ℓ₁ ℓ₂ => LinearMap.ext fun v => rfl
          add_smul := fun r s ℓ => LinearMap.ext fun v => by
            change ℓ (MulOpposite.op (r + s) • v) = ℓ (MulOpposite.op r • v) + ℓ (MulOpposite.op s • v)
            rw [MulOpposite.op_add, add_smul, map_add]
          zero_smul := fun ℓ => LinearMap.ext fun v => by
            change ℓ (MulOpposite.op (0 : Γᵐᵒᵖ) • v) = 0
            rw [MulOpposite.op_zero, zero_smul, map_zero] }
      have : IsScalarTower k Γᵐᵒᵖ (Module.Dual k M') :=
        ⟨fun c r ℓ => LinearMap.ext fun v => by
          change ℓ (MulOpposite.op (c • r) • v) = c • ℓ (MulOpposite.op r • v)
          rw [MulOpposite.op_smul, smul_assoc, map_smul]⟩
      let uk : BalancedTensor k Γ (Module.Dual k M') X →ₗ[k] Module.Dual k M' :=
        balancedLift
          { toFun := fun ℓ =>
              { toFun := fun x =>
                  { toFun := fun v => ℓ (u' (BalancedTensor.tmul v ⟨x⟩))
                    map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add, map_add]
                    map_smul' := fun c v => by
                      change ℓ (u' (BalancedTensor.tmul (c • v) ⟨x⟩)) = c • ℓ (u' (BalancedTensor.tmul v ⟨x⟩))
                      rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖᵐᵒᵖ c, map_smul, algebraMap_smul, map_smul] }
                map_add' := fun x₁ x₂ => LinearMap.ext fun v => by
                  change ℓ (u' (BalancedTensor.tmul v (BimodOp.mk x₁ + BimodOp.mk x₂))) = _
                  rw [tmul_add_right, map_add, map_add]; rfl
                map_smul' := fun c x => LinearMap.ext fun v => by
                  change ℓ (u' (BalancedTensor.tmul v (c • BimodOp.mk x))) =
                    c • ℓ (u' (BalancedTensor.tmul v ⟨x⟩))
                  rw [tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖᵐᵒᵖ c, map_smul, algebraMap_smul, map_smul] }
            map_add' := fun ℓ₁ ℓ₂ => LinearMap.ext fun x => LinearMap.ext fun v => rfl
            map_smul' := fun c ℓ => LinearMap.ext fun x => LinearMap.ext fun v => rfl }
          (fun ℓ r x => LinearMap.ext fun v => by
            change ℓ (MulOpposite.op (MulOpposite.op r) • u' (BalancedTensor.tmul v ⟨x⟩)) =
              ℓ (u' (BalancedTensor.tmul v ⟨r • x⟩))
            rw [← map_smul u' (MulOpposite.op (MulOpposite.op r))]
            rfl)
      let u : BalancedTensor k Γ (Module.Dual k M') X →ₗ[Γᵐᵒᵖ] Module.Dual k M' :=
        { toFun := uk
          map_add' := uk.map_add
          map_smul' := fun r z => by
            induction z using balancedTensor_inductionOn with
            | tmul ℓ x =>
              apply LinearMap.ext; intro v
              change ℓ (u' (BalancedTensor.tmul v (r • BimodOp.mk x))) =
                ℓ (u' (BalancedTensor.tmul (MulOpposite.op r • v) ⟨x⟩))
              rw [tmul_balanced]
            | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
      have heq : (CyclicForms.opEquiv ⟨charFunctional (k := k) (Γ := Γᵐᵒᵖ) M' u',
            charFunctional_mem_cyclicForms M' u'⟩).1 =
          charFunctional (k := k) (Γ := Γ) (Module.Dual k M') u := by
        apply LinearMap.ext; intro x
        let fx : M' →ₗ[k] M' :=
          { toFun := fun v => u' (BalancedTensor.tmul v ⟨x⟩)
            map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
            map_smul' := fun c v => by
              change u' (BalancedTensor.tmul (c • v) ⟨x⟩) = c • u' (BalancedTensor.tmul v ⟨x⟩)
              rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖᵐᵒᵖ c, map_smul, algebraMap_smul] }
        have h1 : (CyclicForms.opEquiv ⟨charFunctional (k := k) (Γ := Γᵐᵒᵖ) M' u',
              charFunctional_mem_cyclicForms M' u'⟩).1 x = LinearMap.trace k M' fx := rfl
        have h2 : charFunctional (k := k) (Γ := Γ) (Module.Dual k M') u x =
            LinearMap.trace k (Module.Dual k M') fx.dualMap := rfl
        rw [h1, h2, trace_dualMap]
      rw [heq]
      exact charFunctional_mem_Ch (Module.Dual k M') u
    | zero => exact Submodule.zero_mem _
    | add f₁ f₂ hf₁ hf₂ h₁ h₂ =>
      have : (CyclicForms.opEquiv ⟨f₁ + f₂, ch_le_cyclicForms _ (Submodule.add_mem _ hf₁ hf₂)⟩).1 =
          (CyclicForms.opEquiv ⟨f₁, ch_le_cyclicForms _ hf₁⟩).1 +
          (CyclicForms.opEquiv ⟨f₂, ch_le_cyclicForms _ hf₂⟩).1 := rfl
      rw [this]; exact Submodule.add_mem _ h₁ h₂
    | smul c f hf h =>
      have : (CyclicForms.opEquiv ⟨c • f, ch_le_cyclicForms _ (Submodule.smul_mem _ c hf)⟩).1 =
          c • (CyclicForms.opEquiv ⟨f, ch_le_cyclicForms _ hf⟩).1 := rfl
      rw [this]; exact Submodule.smul_mem _ c h
  exact hmem φ.1 hφ

/-- Reverse direction of Lemma 5.5(4): `opEquiv.symm` preserves `Ch`. -/
theorem opEquiv_symm_mem_chSubCyclic {X : Type u}
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    {φ : CyclicForms k Γ X} (hφ : φ ∈ chSubCyclic k Γ X) :
    CyclicForms.opEquiv.symm φ ∈ chSubCyclic k Γᵐᵒᵖ (BimodOp X) := by
  have hmem : ∀ ψ (hψ : ψ ∈ Ch k Γ X),
      (CyclicForms.opEquiv.symm ⟨ψ, ch_le_cyclicForms X hψ⟩).1 ∈ Ch k Γᵐᵒᵖ (BimodOp X) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨M, _, _, _, _, _, u, rfl⟩
      let : Module Γᵐᵒᵖᵐᵒᵖ (Module.Dual k M) :=
        { smul := fun r ℓ =>
            { toFun := fun v => ℓ (r.unop • v)
              map_add' := fun v₁ v₂ => by rw [smul_add, map_add]
              map_smul' := fun c v => by rw [smul_comm, map_smul]; rfl }
          one_smul := fun ℓ => LinearMap.ext fun v => by
            change ℓ ((1 : Γᵐᵒᵖ) • v) = ℓ v; rw [one_smul]
          mul_smul := fun r s ℓ => LinearMap.ext fun v => by
            change ℓ ((s.unop * r.unop) • v) = ℓ (s.unop • (r.unop • v)); rw [mul_smul]
          smul_zero := fun r => LinearMap.ext fun v => rfl
          smul_add := fun r ℓ₁ ℓ₂ => LinearMap.ext fun v => rfl
          add_smul := fun r s ℓ => LinearMap.ext fun v => by
            change ℓ ((r.unop + s.unop) • v) = ℓ (r.unop • v) + ℓ (s.unop • v)
            rw [add_smul, map_add]
          zero_smul := fun ℓ => LinearMap.ext fun v => by
            change ℓ ((0 : Γᵐᵒᵖ) • v) = 0; rw [zero_smul, map_zero] }
      have : IsScalarTower k Γᵐᵒᵖᵐᵒᵖ (Module.Dual k M) :=
        ⟨fun c r ℓ => LinearMap.ext fun v => by
          change ℓ ((c • r.unop) • v) = c • ℓ (r.unop • v); rw [smul_assoc, map_smul]⟩
      let uk : BalancedTensor k Γᵐᵒᵖ (Module.Dual k M) (BimodOp X) →ₗ[k] Module.Dual k M :=
        balancedLift
          { toFun := fun ℓ =>
              { toFun := fun x =>
                  { toFun := fun v => ℓ (u (BalancedTensor.tmul v x.val))
                    map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add, map_add]
                    map_smul' := fun c v => by
                      change ℓ (u (BalancedTensor.tmul (c • v) x.val)) = c • ℓ (u (BalancedTensor.tmul v x.val))
                      rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul, map_smul] }
                map_add' := fun x₁ x₂ => LinearMap.ext fun v => by
                  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                  change ℓ (u (BalancedTensor.tmul v (x₁.val + x₂.val))) = _
                  rw [tmul_add_right, map_add, map_add]
                map_smul' := fun c x => LinearMap.ext fun v => by
                  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                  change ℓ (u (BalancedTensor.tmul v (c • x.val))) = _
                  rw [tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul, map_smul] }
            map_add' := fun ℓ₁ ℓ₂ => LinearMap.ext fun x => LinearMap.ext fun v => rfl
            map_smul' := fun c ℓ => LinearMap.ext fun x => LinearMap.ext fun v => rfl }
          (fun ℓ r x => LinearMap.ext fun v => by
            change ℓ (r • u (BalancedTensor.tmul v x.val)) = ℓ (u (BalancedTensor.tmul v (r • x.val)))
            rw [← map_smul u r]; rfl)
      let u' : BalancedTensor k Γᵐᵒᵖ (Module.Dual k M) (BimodOp X) →ₗ[Γᵐᵒᵖᵐᵒᵖ] Module.Dual k M :=
        { toFun := uk
          map_add' := uk.map_add
          map_smul' := fun r z => by
            induction z using balancedTensor_inductionOn with
            | tmul ℓ x =>
              apply LinearMap.ext; intro v
              change ℓ (u (BalancedTensor.tmul v (r.unop.unop • x.val))) =
                ℓ (u (BalancedTensor.tmul (r.unop • v) x.val))
              have hr : r.unop = MulOpposite.op r.unop.unop := (MulOpposite.op_unop r.unop).symm
              rw [hr, tmul_balanced, MulOpposite.unop_op]
            | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
      have heq : (CyclicForms.opEquiv.symm ⟨charFunctional (k := k) (Γ := Γ) M u,
            charFunctional_mem_cyclicForms M u⟩).1 =
          charFunctional (k := k) (Γ := Γᵐᵒᵖ) (Module.Dual k M) u' := by
        apply LinearMap.ext; intro x
        let fx : M →ₗ[k] M :=
          { toFun := fun v => u (BalancedTensor.tmul v x.val)
            map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
            map_smul' := fun c v => by
              change u (BalancedTensor.tmul (c • v) x.val) = c • u (BalancedTensor.tmul v x.val)
              rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
        have h1 : (CyclicForms.opEquiv.symm ⟨charFunctional (k := k) (Γ := Γ) M u,
              charFunctional_mem_cyclicForms M u⟩).1 x = LinearMap.trace k M fx := rfl
        have h2 : charFunctional (k := k) (Γ := Γᵐᵒᵖ) (Module.Dual k M) u' x =
            LinearMap.trace k (Module.Dual k M) fx.dualMap := rfl
        rw [h1, h2, trace_dualMap]
      rw [heq]
      exact charFunctional_mem_Ch (Module.Dual k M) u'
    | zero => exact Submodule.zero_mem _
    | add f₁ f₂ hf₁ hf₂ h₁ h₂ =>
      have : (CyclicForms.opEquiv.symm ⟨f₁ + f₂, ch_le_cyclicForms _ (Submodule.add_mem _ hf₁ hf₂)⟩).1 =
          (CyclicForms.opEquiv.symm ⟨f₁, ch_le_cyclicForms _ hf₁⟩).1 +
          (CyclicForms.opEquiv.symm ⟨f₂, ch_le_cyclicForms _ hf₂⟩).1 := rfl
      rw [this]; exact Submodule.add_mem _ h₁ h₂
    | smul c f hf h =>
      have : (CyclicForms.opEquiv.symm ⟨c • f, ch_le_cyclicForms _ (Submodule.smul_mem _ c hf)⟩).1 =
          c • (CyclicForms.opEquiv.symm ⟨f, ch_le_cyclicForms _ hf⟩).1 := rfl
      rw [this]; exact Submodule.smul_mem _ c h
  exact hmem φ.1 hφ

private noncomputable def freeEquivCharInner {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V]
    (ℓ : V →ₗ[k] k) (t : Γ) :
    BalancedTensor k Γ V (FreeBimod k Γ) →ₗ[k] Γ :=
  balancedLift
    { toFun := fun w =>
        (TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun c => ℓ (t • (MulOpposite.op a • w)) • c
                map_add' := fun c₁ c₂ => smul_add _ c₁ c₂
                map_smul' := fun s c => smul_comm _ s c }
            map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
              rw [MulOpposite.op_add, add_smul, smul_add, map_add, add_smul]
            map_smul' := fun s a => LinearMap.ext fun c => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
              rw [MulOpposite.op_smul, smul_assoc, smul_comm t s, map_smul, smul_assoc] }
        ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
      map_add' := fun w₁ w₂ => LinearMap.ext fun ⟨z⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul a c =>
          change ℓ (t • (MulOpposite.op a • (w₁ + w₂))) • c =
            ℓ (t • (MulOpposite.op a • w₁)) • c + ℓ (t • (MulOpposite.op a • w₂)) • c
          rw [smul_add, smul_add, map_add, add_smul]
        | add z₁ z₂ h₁ h₂ =>
          have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
          dsimp only [LinearMap.add_apply] at h₁ h₂ ⊢
          rw [hadd, map_add, map_add, map_add, h₁, h₂]; abel
      map_smul' := fun s w => LinearMap.ext fun ⟨z⟩ => by
        induction z using TensorProduct.inductionOn with
        | tmul a c =>
          change ℓ (t • (MulOpposite.op a • (s • w))) • c =
            s • (ℓ (t • (MulOpposite.op a • w)) • c)
          rw [smul_comm (MulOpposite.op a) s, smul_comm t s, map_smul, smul_assoc]
        | add z₁ z₂ h₁ h₂ =>
          have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
          dsimp only [LinearMap.smul_apply, RingHom.id_apply] at h₁ h₂ ⊢
          rw [hadd, map_add, map_add, smul_add, h₁, h₂] }
    (fun w r ⟨z⟩ => by
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        change ℓ (t • (MulOpposite.op a • (MulOpposite.op r • w))) • c =
          ℓ (t • (MulOpposite.op (r * a) • w)) • c
        rw [smul_smul, ← MulOpposite.op_mul]
      | add z₁ z₂ h₁ h₂ =>
        change TensorProduct.lift _ (z₁ + z₂) =
          TensorProduct.lift _ (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (z₁ + z₂))
        rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)

private theorem freeEquivCharInner_tmul {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V]
    (ℓ : V →ₗ[k] k) (t : Γ) (w : V) (a c : Γ) :
    freeEquivCharInner (k := k) (Γ := Γ) ℓ t (BalancedTensor.tmul w (FreeBimod.mk (a ⊗ₜ[k] c))) =
      ℓ (t • (MulOpposite.op a • w)) • c := rfl

private noncomputable def freeEquivCharAct {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V]
    (ℓ : V →ₗ[k] k) :
    BalancedTensor k Γ Γ (BalancedTensor k Γ V (FreeBimod k Γ)) →ₗ[Γᵐᵒᵖ] Γ := by
  let uk : BalancedTensor k Γ Γ (BalancedTensor k Γ V (FreeBimod k Γ)) →ₗ[k] Γ :=
    balancedLift
      { toFun := fun t => freeEquivCharInner (k := k) (Γ := Γ) ℓ t
        map_add' := fun t₁ t₂ => balancedTensor_linearMap_ext fun w ⟨z⟩ => by
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ ((t₁ + t₂) • (MulOpposite.op a • w)) • c =
              ℓ (t₁ • (MulOpposite.op a • w)) • c + ℓ (t₂ • (MulOpposite.op a • w)) • c
            rw [add_smul, map_add, add_smul]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂]
        map_smul' := fun s t => balancedTensor_linearMap_ext fun w ⟨z⟩ => by
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ ((s • t) • (MulOpposite.op a • w)) • c =
              s • (ℓ (t • (MulOpposite.op a • w)) • c)
            rw [smul_assoc, map_smul, smul_assoc]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂] }
      (fun t r x => by
        induction x using balancedTensor_inductionOn with
        | tmul w u =>
          cases u with | mk z =>
          induction z using TensorProduct.inductionOn with
          | tmul a c =>
            change ℓ ((t * r) • (MulOpposite.op a • w)) • c =
              ℓ (t • (MulOpposite.op a • (r • w))) • c
            rw [mul_smul, ← smul_comm r (MulOpposite.op a) w]
          | add z₁ z₂ h₁ h₂ =>
            have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
            rw [hadd, tmul_add_right, smul_add, map_add, map_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂])
  exact
    { toFun := uk
      map_add' := uk.map_add
      map_smul' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul t x =>
          induction x using balancedTensor_inductionOn with
          | tmul w u₀ =>
            cases u₀ with | mk v =>
            induction v using TensorProduct.inductionOn with
            | tmul a c =>
              change ℓ (t • (MulOpposite.op a • w)) • (c * r.unop) =
                (ℓ (t • (MulOpposite.op a • w)) • c) * r.unop
              exact (smul_mul_assoc _ c r.unop).symm
            | add v₁ v₂ h₁ h₂ =>
              have hadd : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
              dsimp only [RingHom.id_apply] at h₁ h₂ ⊢
              rw [hadd, tmul_add_right, tmul_add_right, smul_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add x₁ x₂ h₁ h₂ =>
            dsimp only [RingHom.id_apply] at h₁ h₂ ⊢
            rw [tmul_add_right, smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add z₁ z₂ h₁ h₂ =>
          dsimp only [RingHom.id_apply] at h₁ h₂ ⊢
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }

private theorem freeEquivCharAct_tmul {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V]
    (ℓ : V →ₗ[k] k) (t : Γ) (w : V) (a c : Γ) :
    freeEquivCharAct (k := k) (Γ := Γ) ℓ
        (BalancedTensor.tmul t (BalancedTensor.tmul w (FreeBimod.mk (a ⊗ₜ[k] c)))) =
      ℓ (t • (MulOpposite.op a • w)) • c := rfl

/-- Lemma 5.10(1): every cyclic form on `V ⊗_Γ F` is a character (`chSubCyclic (V ⊗ F) = ⊤`). -/
theorem chSubCyclic_free_eq_top [Module.Finite k Γ] {V : Type u}
    [AddCommGroup V] [Module k V] [Module Γ V] [Module Γᵐᵒᵖ V]
    [SMulCommClass Γ Γᵐᵒᵖ V] [IsScalarTower k Γ V] [IsScalarTower k Γᵐᵒᵖ V] :
    chSubCyclic k Γ (BalancedTensor k Γ V (FreeBimod k Γ)) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  rw [mem_chSubCyclic]
  let ℓ : V →ₗ[k] k := (CyclicForms.freeEquiv (k := k) (Γ := Γ)).symm φ
  have hφ : φ = CyclicForms.freeEquiv (k := k) (Γ := Γ) ℓ :=
    ((CyclicForms.freeEquiv (k := k) (Γ := Γ)).apply_symm_apply φ).symm
  rw [hφ]
  let u := freeEquivCharAct (k := k) (Γ := Γ) ℓ
  have heq : (CyclicForms.freeEquiv (k := k) (Γ := Γ) ℓ).1 =
      charFunctional (k := k) (Γ := Γ) Γ u := by
    apply balancedTensor_linearMap_ext; intro w ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      rw [CyclicForms.freeEquiv_tmul]
      let α : Γ →ₗ[k] k :=
        { toFun := fun t => ℓ (t • (MulOpposite.op a • w))
          map_add' := fun t₁ t₂ => by rw [add_smul, map_add]
          map_smul' := fun s t => by rw [smul_assoc, map_smul]; rfl }
      have hch : charFunctional (k := k) (Γ := Γ) Γ u
            (BalancedTensor.tmul w (FreeBimod.mk (a ⊗ₜ[k] c))) =
          LinearMap.trace k Γ (α.smulRight c) := by
        unfold charFunctional
        dsimp only [LinearMap.comp_apply]
        congr 1
      rw [hch, trace_smulRight]
      rfl
    | add z₁ z₂ h₁ h₂ =>
      have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
      rw [hadd, tmul_add_right, map_add, map_add, h₁, h₂]
  rw [heq]
  exact charFunctional_mem_Ch Γ u

/-! ### 4. Basis of `Ch(Γ)` for a split algebra (Lemma 5.5(2)) -/

/-- The ordinary module character `χ_M ∈ CyclicForms k Γ Γ` of a finite-dimensional right
`Γ`-module `M`, given by `χ_M(r) = tr_M(v ↦ op r • v)`. -/
noncomputable def moduleChar (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
    [IsScalarTower k Γᵐᵒᵖ M] [Module.Finite k M] : CyclicForms k Γ Γ :=
  let u : BalancedTensor k Γ M Γ →ₗ[Γᵐᵒᵖ] M :=
    { toFun := balancedRid (k := k) (Γ := Γ) (M := M)
      map_add' := (balancedRid (k := k) (Γ := Γ) (M := M)).map_add
      map_smul' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul v a =>
          change MulOpposite.op (a * r.unop) • v = r • (MulOpposite.op a • v)
          rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
  ⟨charFunctional (k := k) (Γ := Γ) M u, charFunctional_mem_cyclicForms M u⟩

theorem moduleChar_mem_chSubCyclic (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
    [IsScalarTower k Γᵐᵒᵖ M] [Module.Finite k M] :
    moduleChar (k := k) (Γ := Γ) M ∈ chSubCyclic k Γ Γ :=
  charFunctional_mem_Ch M _

theorem moduleChar_apply (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M]
    [IsScalarTower k Γᵐᵒᵖ M] [Module.Finite k M] (r : Γ) :
    (moduleChar (k := k) (Γ := Γ) M).1 r =
      LinearMap.trace k M
        { toFun := fun v => MulOpposite.op r • v
          map_add' := smul_add _
          map_smul' := fun c v => (smul_comm c (MulOpposite.op r) v).symm } := rfl

/-- The `i`-th simple character `χ_{L_i} ∈ chSubCyclic k Γ Γ` for `D : SplitData k Γ`. -/
noncomputable def simpleChar (D : SplitData k Γ) (i : Fin D.m) : chSubCyclic k Γ Γ :=
  ⟨moduleChar (k := k) (Γ := Γ) (SplitSimpleRight D i),
    moduleChar_mem_chSubCyclic (SplitSimpleRight D i)⟩

theorem simpleChar_apply (D : SplitData k Γ) (i : Fin D.m) (r : Γ) :
    (simpleChar D i).1.1 r = Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) :=
  SplitSimpleRight.trace_rightMul_simpleRight D i r

theorem simpleChar_apply_p (D : SplitData k Γ) (i j : Fin D.m) :
    (simpleChar D i).1.1 (D.p j) = if i = j then 1 else 0 := by
  rw [simpleChar_apply]
  by_cases hij : i = j
  · subst hij; simp [D.p_trace i]
  · simp [hij, D.p_block_ne j i (Ne.symm hij)]

/-- For every finite-dimensional right `Γ`-module `M`,
`χ_M = ∑ i, (finrank k (M · D.p i) : k) • χ_{L_i}`. -/
theorem moduleChar_eq_sum_simpleChar [Module.Finite k Γ] (D : SplitData k Γ)
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M] :
    (⟨moduleChar (k := k) (Γ := Γ) M, moduleChar_mem_chSubCyclic M⟩ : chSubCyclic k Γ Γ) =
      ∑ i : Fin D.m, (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) : k) •
        simpleChar D i := by
  apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro r
  rw [moduleChar_apply, trace_rightMul_eq_sum_finrank_rightPeirce D M r]
  have hsum : (∑ i : Fin D.m, (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) : k) •
      simpleChar D i).1.1 r =
    ∑ i : Fin D.m, (Module.finrank k (SplitSimpleRight.rightPeirce (k := k) (M := M) (D.p i)) : k) *
      (simpleChar D i).1.1 r := by
    simp
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simpleChar_apply]

/-- Lemma 5.5(2): `(χ_{L_1}, ..., χ_{L_m})` is a `k`-basis of `chSubCyclic k Γ Γ`. -/
noncomputable def chGammaBasis [Module.Finite k Γ] (D : SplitData k Γ) :
    Module.Basis (Fin D.m) k (chSubCyclic k Γ Γ) := by
  haveI : IsArtinianRing Γ := IsArtinianRing.of_finite k Γ
  haveI : IsSemiprimaryRing Γ := inferInstance
  -- Every `χ_{M, u} ∈ Ch k Γ Γ` vanishes on `J(Γ)`.
  have hvanish : ∀ φ : chSubCyclic k Γ Γ, ∀ r ∈ Ring.jacobson Γ, φ.1.1 r = 0 := by
    intro φ r hr
    have hvan : ∀ f ∈ Ch k Γ Γ, f r = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        rcases hf with ⟨M, _, _, _, _, _, u, rfl⟩
        -- `f r = tr_M(u_0 ∘ m_r)` where `u_0(v) = u(v ⊗ 1)` commutes with `m_r`, and `m_r` is nilpotent.
        obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := Γ)
        have hrN : r ^ N = 0 := by
          have hmemN : r ^ N ∈ Ring.jacobson Γ ^ N := Ideal.pow_mem_pow hr N
          rw [hN] at hmemN
          exact hmemN
        let u0 : M →ₗ[k] M :=
          { toFun := fun v => u (BalancedTensor.tmul v (1 : Γ))
            map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
            map_smul' := fun c v => by
              change u (BalancedTensor.tmul (c • v) (1 : Γ)) = c • u (BalancedTensor.tmul v (1 : Γ))
              rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
        let mr : M →ₗ[k] M :=
          { toFun := fun v => MulOpposite.op r • v
            map_add' := smul_add _
            map_smul' := fun c v => (smul_comm c (MulOpposite.op r) v).symm }
        let ur : M →ₗ[k] M :=
          { toFun := fun v => u (BalancedTensor.tmul v r)
            map_add' := fun v₁ v₂ => by rw [tmul_add_left, map_add]
            map_smul' := fun c v => by
              change u (BalancedTensor.tmul (c • v) r) = c • u (BalancedTensor.tmul v r)
              rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
        have hcomm : u0.comp mr = mr.comp u0 := by
          ext v
          change u (BalancedTensor.tmul (MulOpposite.op r • v) (1 : Γ)) =
            MulOpposite.op r • u (BalancedTensor.tmul v (1 : Γ))
          rw [tmul_balanced, ← map_smul u (MulOpposite.op r)]
          congr 1; change BalancedTensor.tmul v (r * 1) = BalancedTensor.tmul v (1 * r)
          rw [mul_one, one_mul]
        have hact : ur = u0.comp mr := by
          ext v
          change u (BalancedTensor.tmul v r) = u (BalancedTensor.tmul (MulOpposite.op r • v) (1 : Γ))
          rw [tmul_balanced, smul_eq_mul, mul_one]
        have hpow : (u0.comp mr) ^ N = 0 := by
          have hmul : ∀ t : ℕ, (u0.comp mr) ^ t = (u0 ^ t).comp (mr ^ t) := fun t => by
            induction t with
            | zero => ext v; rfl
            | succ t iht =>
              rw [pow_succ', iht, pow_succ', pow_succ', Module.End.mul_eq_comp,
                Module.End.mul_eq_comp, Module.End.mul_eq_comp]
              have hswap : ∀ s : ℕ, mr.comp (u0 ^ s) = (u0 ^ s).comp mr := fun s => by
                induction s with
                | zero => ext v; rfl
                | succ s ihs =>
                  ext v
                  rw [pow_succ', Module.End.mul_eq_comp]
                  simp only [LinearMap.comp_apply]
                  have h1 := LinearMap.congr_fun hcomm ((u0 ^ s) v)
                  simp only [LinearMap.comp_apply] at h1
                  rw [← h1]
                  exact congrArg u0 (LinearMap.congr_fun ihs v)
              ext v
              simp only [LinearMap.comp_apply]
              exact congrArg u0 (LinearMap.congr_fun (hswap t) ((mr ^ t) v))
          rw [hmul N]
          have hmrN : mr ^ N = 0 := by
            have hmr_pow : ∀ t : ℕ, ∀ v : M, (mr ^ t) v = MulOpposite.op (r ^ t) • v := fun t v => by
              induction t with
              | zero => simp
              | succ t iht =>
                rw [pow_succ', mul_apply_eq_comp, iht, pow_succ]
                change MulOpposite.op r • (MulOpposite.op (r ^ t) • v) = MulOpposite.op (r ^ t * r) • v
                rw [smul_smul, ← MulOpposite.op_mul]
            ext v; rw [hmr_pow N v, hrN, MulOpposite.op_zero, zero_smul]; rfl
          rw [hmrN, LinearMap.comp_zero]
        change LinearMap.trace k M ur = 0
        rw [hact]
        exact trace_eq_zero_of_pow_eq_zero (u0.comp mr) hpow
      | zero => rfl
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul c _ _ h => simp [h]
    exact hvan φ.1.1 φ.2
  -- Every `φ ∈ chSubCyclic k Γ Γ` is a linear combination of `simpleChar D`.
  have hspan : ∀ φ : chSubCyclic k Γ Γ,
      φ = ∑ i : Fin D.m, (φ.1.1 (D.p i)) • simpleChar D i := by
    intro φ
    -- Descend `φ.1.1` to `Γ ⧸ J(Γ)` and transport along `D.wed` to `∏ i, M_{d i}(k)`.
    let φQ : (Γ ⧸ Ring.jacobson Γ) →ₗ[k] k :=
      Submodule.liftQ ((Ring.jacobson Γ).restrictScalars k) φ.1.1 (fun r hr => hvanish φ r hr)
    let ψ : (∀ i : Fin D.m, Matrix (Fin (D.d i)) (Fin (D.d i)) k) →ₗ[k] k :=
      φQ.comp D.wed.symm.toLinearMap
    have hψ_sym : ∀ A B, ψ (A * B) = ψ (B * A) := fun A B => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (D.wed.symm A)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (D.wed.symm B)
      have hab : D.wed.symm (A * B) = Ideal.Quotient.mk (Ring.jacobson Γ) (a * b) := by
        rw [map_mul, ← ha, ← hb, map_mul]
      have hba : D.wed.symm (B * A) = Ideal.Quotient.mk (Ring.jacobson Γ) (b * a) := by
        rw [map_mul, ← ha, ← hb, map_mul]
      change φQ (D.wed.symm (A * B)) = φQ (D.wed.symm (B * A))
      rw [hab, hba]
      change φ.1.1 (a * b) = φ.1.1 (b * a)
      exact φ.1.2 a b
    have hblock : ∀ i : Fin D.m, ∃ c : k, ∀ M : Matrix (Fin (D.d i)) (Fin (D.d i)) k,
        ψ (Pi.single i M) = c * Matrix.trace M := fun i => by
      let ψi : Matrix (Fin (D.d i)) (Fin (D.d i)) k →ₗ[k] k :=
        ψ.comp (LinearMap.single k (fun j : Fin D.m => Matrix (Fin (D.d j)) (Fin (D.d j)) k) i)
      exact eq_smul_trace_of_mul_comm ψi fun A B => by
        change ψ (Pi.single i (A * B)) = ψ (Pi.single i (B * A))
        have h1 : (Pi.single i (A * B) : ∀ j, Matrix (Fin (D.d j)) (Fin (D.d j)) k) =
            Pi.single i A * Pi.single i B := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        have h2 : (Pi.single i (B * A) : ∀ j, Matrix (Fin (D.d j)) (Fin (D.d j)) k) =
            Pi.single i B * Pi.single i A := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        rw [h1, h2, hψ_sym]
    choose c hc using hblock
    have hc_eq : ∀ i : Fin D.m, c i = φ.1.1 (D.p i) := fun i => by
      have hp : D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) =
          Pi.single i (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)) i) := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, D.p_block_ne i j (Ne.symm hj)]
      have h1 : ψ (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i))) = φ.1.1 (D.p i) := by
        change φQ (D.wed.symm (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) (D.p i)))) = _
        rw [D.wed.symm_apply_apply]; rfl
      rw [← h1, hp, hc i, D.p_trace i, mul_one]
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro r
    have hsum : (∑ i : Fin D.m, (φ.1.1 (D.p i)) • simpleChar D i).1.1 r =
        ∑ i : Fin D.m, φ.1.1 (D.p i) * Matrix.trace (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) := by
      simp [simpleChar_apply]
    rw [hsum]
    have hdecomp : D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) =
        ∑ i : Fin D.m, Pi.single i (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r) i) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hval : φ.1.1 r = ψ (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r)) := by
      change φ.1.1 r = φQ (D.wed.symm (D.wed (Ideal.Quotient.mk (Ring.jacobson Γ) r)))
      rw [D.wed.symm_apply_apply]; rfl
    conv_lhs => rw [hval, hdecomp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, hc_eq i]
  let e : chSubCyclic k Γ Γ ≃ₗ[k] (Fin D.m → k) :=
    { toFun := fun φ i => φ.1.1 (D.p i)
      invFun := fun c => ∑ i : Fin D.m, c i • simpleChar D i
      left_inv := fun φ => (hspan φ).symm
      right_inv := fun c => funext fun i => by
        dsimp only
        have hsum : (∑ j : Fin D.m, c j • simpleChar D j).1.1 (D.p i) =
            ∑ j : Fin D.m, c j * (simpleChar D j).1.1 (D.p i) := by simp
        rw [hsum, Finset.sum_eq_single i]
        · simp [simpleChar_apply_p]
        · intro j _ hji; simp [simpleChar_apply_p, hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_add' := fun φ₁ φ₂ => funext fun i => rfl
      map_smul' := fun c φ => funext fun i => rfl }
  exact Module.Basis.ofEquivFun e

@[simp]
theorem chGammaBasis_apply [Module.Finite k Γ] (D : SplitData k Γ) (i : Fin D.m) :
    chGammaBasis D i = simpleChar D i := by
  unfold chGammaBasis
  simp [Pi.single_apply]

theorem chGammaBasis_repr [Module.Finite k Γ] (D : SplitData k Γ) (φ : chSubCyclic k Γ Γ)
    (i : Fin D.m) :
    (chGammaBasis D).repr φ i = φ.1.1 (D.p i) := rfl

end CyclicAndCharacters

/-! ### 5. Coordinate transfer `T_f` and rotation `ρ_f` -/

section TransferOperators

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ]

/-- Pairing a left `Γ`-linear functional `h : B →ₗ[Γ] Γ` with a cyclic form `φ ∈ H(Y)` on
`Y ⊗_Γ B`: `y ⊗ v ↦ φ (h v • y)`. -/
noncomputable def evalDual {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (h : B →ₗ[Γ] Γ) (φ : CyclicForms k Γ Y) : BalancedTensor k Γ Y B →ₗ[k] k :=
  balancedLift
    { toFun := fun y =>
        { toFun := fun v => φ.1 (h v • y)
          map_add' := fun v₁ v₂ => by rw [map_add, add_smul, map_add]
          map_smul' := fun c v => by
            have hh : h (c • v) = c • h v := by
              rw [← algebraMap_smul Γ c v, map_smul, algebraMap_smul]
            change φ.1 (h (c • v) • y) = c • φ.1 (h v • y)
            rw [hh, smul_assoc, map_smul] }
      map_add' := fun y₁ y₂ => LinearMap.ext fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [smul_add, map_add]
      map_smul' := fun c y => LinearMap.ext fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_comm, map_smul] }
    (fun y r v => by
      change φ.1 (h v • (MulOpposite.op r • y)) = φ.1 (h (r • v) • y)
      rw [h.map_smul, smul_eq_mul, mul_smul, φ.2 r (h v • y), smul_comm])

@[simp]
theorem evalDual_tmul {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (h : B →ₗ[Γ] Γ) (φ : CyclicForms k Γ Y) (y : Y) (v : B) :
    evalDual h φ (BalancedTensor.tmul y v) = φ.1 (h v • y) := rfl

/-- Raw coordinate transfer using an explicit left dual basis `(b, h)` of `B`. -/
noncomputable def transferWithBasis {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {d : ℕ} (b : Fin d → B) (h : Fin d → (B →ₗ[Γ] Γ)) (hbh : ∀ w : B, ∑ i, h i w • b i = w)
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    CyclicForms k Γ Y →ₗ[k] CyclicForms k Γ X where
  toFun φ :=
    ⟨{ toFun := fun x => ∑ i : Fin d, evalDual (h i) φ (f.toFun (BalancedTensor.tmul (b i) x))
       map_add' := fun x₁ x₂ => by
         simp_rw [tmul_add_right, f.map_add', map_add, Finset.sum_add_distrib]
       map_smul' := fun c x => by
         have hf : ∀ i, f.toFun (BalancedTensor.tmul (b i) (c • x)) =
             c • f.toFun (BalancedTensor.tmul (b i) x) := fun i => by
           rw [tmul_smul_right, ← algebraMap_smul Γ c, f.map_smul_left', algebraMap_smul]
         simp_rw [hf, map_smul, Finset.smul_sum]; rfl },
     fun r x => by
       have hstep : ∀ i : Fin d,
           f.toFun (BalancedTensor.tmul (b i) (r • x)) =
             ∑ j : Fin d, h j (MulOpposite.op r • b i) • f.toFun (BalancedTensor.tmul (b j) x) := by
         intro i
         conv_lhs => rw [← tmul_balanced, ← hbh (MulOpposite.op r • b i)]
         have hsum : BalancedTensor.tmul (k := k) (Γ := Γ)
               (∑ j : Fin d, h j (MulOpposite.op r • b i) • b j) x =
             ∑ j : Fin d, h j (MulOpposite.op r • b i) • BalancedTensor.tmul (b j) x := by
           classical
           induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
           | empty => simp
           | insert j₀ S hj₀ ih =>
             rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, tmul_add_left, ih]; rfl
         rw [hsum]
         have hfsum : ∀ (S : Finset (Fin d)) (g : Fin d → BalancedTensor k Γ B X),
             f.toFun (∑ j ∈ S, g j) = ∑ j ∈ S, f.toFun (g j) := fun S g => by
           classical
           induction S using Finset.induction_on with
           | empty =>
             have hf0 : f.toFun 0 = 0 := by
               have := f.map_add' 0 0; rw [add_zero] at this
               exact add_left_cancel (this.symm.trans (add_zero _).symm)
             simpa using hf0
           | insert j₀ S hj₀ ih =>
             rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, f.map_add', ih]
         rw [hfsum]
         refine Finset.sum_congr rfl fun j _ => f.map_smul_left' _ _
       have hcomb : ∀ (j : Fin d) (z : BalancedTensor k Γ Y B),
           ∑ i : Fin d, evalDual (h i) φ (h j (MulOpposite.op r • b i) • z) =
             evalDual (h j) φ (MulOpposite.op r • z) := fun j z => by
         induction z using balancedTensor_inductionOn with
         | tmul y v =>
           have hterm : ∀ i : Fin d,
               evalDual (h i) φ (h j (MulOpposite.op r • b i) • BalancedTensor.tmul y v) =
                 φ.1 ((h i v * h j (MulOpposite.op r • b i)) • y) := fun i => by
             change φ.1 (h i v • (h j (MulOpposite.op r • b i) • y)) = _
             rw [smul_smul]
           simp_rw [hterm, ← map_sum, ← Finset.sum_smul]
           have hcoef : ∑ i : Fin d, h i v * h j (MulOpposite.op r • b i) =
               h j (MulOpposite.op r • v) := by
             have h1 : ∀ i : Fin d, h i v * h j (MulOpposite.op r • b i) =
                 h j (MulOpposite.op r • (h i v • b i)) := fun i => by
               rw [← smul_comm (h i v) (MulOpposite.op r) (b i), (h j).map_smul]; rfl
             simp_rw [h1, ← map_sum, ← Finset.smul_sum, hbh v]
           rw [hcoef]; rfl
         | add z₁ z₂ h₁ h₂ =>
           simp_rw [smul_add, map_add, Finset.sum_add_distrib, h₁, h₂]
       change ∑ i : Fin d, evalDual (h i) φ (f.toFun (BalancedTensor.tmul (b i) (r • x))) =
         ∑ j : Fin d, evalDual (h j) φ (f.toFun (BalancedTensor.tmul (b j) (MulOpposite.op r • x)))
       simp_rw [hstep, map_sum]
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [hcomb j, ← f.map_smul_right']; rfl⟩
  map_add' φ₁ φ₂ := Subtype.ext (LinearMap.ext fun x => by
    have hev : ∀ (i : Fin d) (z : BalancedTensor k Γ Y B),
        evalDual (h i) (φ₁ + φ₂) z = evalDual (h i) φ₁ z + evalDual (h i) φ₂ z := fun i z => by
      induction z using balancedTensor_inductionOn with
      | tmul y v => rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; ring
    change ∑ i, evalDual (h i) (φ₁ + φ₂) _ = (∑ i, evalDual (h i) φ₁ _) + (∑ i, evalDual (h i) φ₂ _)
    simp_rw [hev, Finset.sum_add_distrib])
  map_smul' c φ := Subtype.ext (LinearMap.ext fun x => by
    have hev : ∀ (i : Fin d) (z : BalancedTensor k Γ Y B),
        evalDual (h i) (c • φ) z = c • evalDual (h i) φ z := fun i z => by
      induction z using balancedTensor_inductionOn with
      | tmul y v => rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
    change ∑ i, evalDual (h i) (c • φ) _ = c • ∑ i, evalDual (h i) φ _
    simp_rw [hev, Finset.smul_sum])

/-- `transferWithBasis` is independent of the choice of left dual basis of `B`. -/
theorem transferWithBasis_eq {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {d₁ d₂ : ℕ}
    (b₁ : Fin d₁ → B) (h₁ : Fin d₁ → (B →ₗ[Γ] Γ)) (hbh₁ : ∀ w : B, ∑ i, h₁ i w • b₁ i = w)
    (b₂ : Fin d₂ → B) (h₂ : Fin d₂ → (B →ₗ[Γ] Γ)) (hbh₂ : ∀ w : B, ∑ j, h₂ j w • b₂ j = w)
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    transferWithBasis b₁ h₁ hbh₁ f = transferWithBasis b₂ h₂ hbh₂ f := by
  ext φ x
  change ∑ i : Fin d₁, evalDual (h₁ i) φ (f.toFun (BalancedTensor.tmul (b₁ i) x)) =
    ∑ j : Fin d₂, evalDual (h₂ j) φ (f.toFun (BalancedTensor.tmul (b₂ j) x))
  have hexp : ∀ i : Fin d₁,
      f.toFun (BalancedTensor.tmul (b₁ i) x) =
        ∑ j : Fin d₂, h₂ j (b₁ i) • f.toFun (BalancedTensor.tmul (b₂ j) x) := by
    intro i
    conv_lhs => rw [← hbh₂ (b₁ i)]
    have hsum : BalancedTensor.tmul (k := k) (Γ := Γ) (∑ j : Fin d₂, h₂ j (b₁ i) • b₂ j) x =
        ∑ j : Fin d₂, h₂ j (b₁ i) • BalancedTensor.tmul (b₂ j) x := by
      classical
      induction (Finset.univ : Finset (Fin d₂)) using Finset.induction_on with
      | empty => simp
      | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, tmul_add_left, ih]; rfl
    rw [hsum]
    have hfsum : ∀ (S : Finset (Fin d₂)) (g : Fin d₂ → BalancedTensor k Γ B X),
        f.toFun (∑ j ∈ S, g j) = ∑ j ∈ S, f.toFun (g j) := fun S g => by
      classical
      induction S using Finset.induction_on with
      | empty =>
        have hf0 : f.toFun 0 = 0 := by
          have := f.map_add' 0 0; rw [add_zero] at this
          exact add_left_cancel (this.symm.trans (add_zero _).symm)
        simpa using hf0
      | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, f.map_add', ih]
    rw [hfsum]
    refine Finset.sum_congr rfl fun j _ => f.map_smul_left' _ _
  have hcomb : ∀ (j : Fin d₂) (z : BalancedTensor k Γ Y B),
      ∑ i : Fin d₁, evalDual (h₁ i) φ (h₂ j (b₁ i) • z) = evalDual (h₂ j) φ z := fun j z => by
    induction z using balancedTensor_inductionOn with
    | tmul y v =>
      have hterm : ∀ i : Fin d₁,
          evalDual (h₁ i) φ (h₂ j (b₁ i) • BalancedTensor.tmul y v) =
            φ.1 ((h₁ i v * h₂ j (b₁ i)) • y) := fun i => by
        change φ.1 (h₁ i v • (h₂ j (b₁ i) • y)) = _
        rw [smul_smul]
      simp_rw [hterm, ← map_sum, ← Finset.sum_smul]
      have hcoef : ∑ i : Fin d₁, h₁ i v * h₂ j (b₁ i) = h₂ j v := by
        have h1 : ∀ i : Fin d₁, h₁ i v * h₂ j (b₁ i) = h₂ j (h₁ i v • b₁ i) := fun i => by
          rw [(h₂ j).map_smul]; rfl
        simp_rw [h1, ← map_sum, hbh₁ v]
      rw [hcoef]; rfl
    | add z₁ z₂ h₁' h₂' => simp_rw [smul_add, map_add, Finset.sum_add_distrib, h₁', h₂']
  simp_rw [hexp, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => hcomb j _

/-- The coordinate transfer operator `T_f : H(Y) →ₗ[k] H(X)` associated to a bimodule map
`f : B ⊗_Γ X → Y ⊗_Γ B` for a left-projective finite-dimensional bimodule `B`. -/
noncomputable def transferOp {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    CyclicForms k Γ Y →ₗ[k] CyclicForms k Γ X :=
  haveI : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  let ex := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  transferWithBasis ex.choose_spec.choose ex.choose_spec.choose_spec.choose
    ex.choose_spec.choose_spec.choose_spec f

theorem transferOp_eq_transferWithBasis {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {d : ℕ} (b : Fin d → B) (h : Fin d → (B →ₗ[Γ] Γ)) (hbh : ∀ w : B, ∑ i, h i w • b i = w)
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    transferOp f = transferWithBasis b h hbh f := by
  dsimp only [transferOp]
  exact transferWithBasis_eq _ _ _ b h hbh f

theorem transferOp_add {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    transferOp (f.add g) = transferOp f + transferOp g := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  rw [transferOp_eq_transferWithBasis b h hbh, transferOp_eq_transferWithBasis b h hbh,
    transferOp_eq_transferWithBasis b h hbh]
  ext φ x
  change ∑ i, evalDual (h i) φ (f.toFun _ + g.toFun _) =
    (∑ i, evalDual (h i) φ (f.toFun _)) + (∑ i, evalDual (h i) φ (g.toFun _))
  simp_rw [map_add, Finset.sum_add_distrib]

theorem transferOp_smul {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (c : k) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    transferOp (f.smul c) = c • transferOp f := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  rw [transferOp_eq_transferWithBasis b h hbh, transferOp_eq_transferWithBasis b h hbh]
  ext φ x
  change ∑ i, evalDual (h i) φ (c • f.toFun _) = c • ∑ i, evalDual (h i) φ (f.toFun _)
  simp_rw [map_smul, Finset.smul_sum]

/-- Lemma 5.8(1) for `T`: naturality `T_{(a ⊗ 1_B) ∘ f ∘ (1_B ⊗ g)} = g^* ∘ T_f ∘ a^*`. -/
theorem transferOp_natural {B X X' Y Y' : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup X'] [Module k X'] [Module Γ X'] [Module Γᵐᵒᵖ X']
    [SMulCommClass Γ Γᵐᵒᵖ X'] [IsScalarTower k Γ X'] [IsScalarTower k Γᵐᵒᵖ X']
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [AddCommGroup Y'] [Module k Y'] [Module Γ Y'] [Module Γᵐᵒᵖ Y']
    [SMulCommClass Γ Γᵐᵒᵖ Y'] [IsScalarTower k Γ Y'] [IsScalarTower k Γᵐᵒᵖ Y']
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (g : BimodHom Γ X' X) (a : BimodHom Γ Y Y') :
    transferOp ((bimodTensorMap (k := k) a (BimodHom.id B)).comp
        (f.comp (bimodTensorMap (k := k) (BimodHom.id B) g))) =
      (CyclicForms.pullback g).comp ((transferOp f).comp (CyclicForms.pullback a)) := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  rw [transferOp_eq_transferWithBasis b h hbh, transferOp_eq_transferWithBasis b h hbh]
  ext φ x'
  change ∑ i : Fin d, evalDual (h i) φ
      ((bimodTensorMap (k := k) a (BimodHom.id B)).toFun (f.toFun (BalancedTensor.tmul (b i) (g.toFun x')))) =
    ∑ i : Fin d, evalDual (h i) (CyclicForms.pullback a φ)
      (f.toFun (BalancedTensor.tmul (b i) (g.toFun x')))
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : ∀ z : BalancedTensor k Γ Y B,
      evalDual (h i) φ ((bimodTensorMap (k := k) a (BimodHom.id B)).toFun z) =
        evalDual (h i) (CyclicForms.pullback a φ) z := fun z => by
    induction z using balancedTensor_inductionOn with
    | tmul y v =>
      rw [bimodTensorMap_tmul, evalDual_tmul, evalDual_tmul, CyclicForms.pullback_apply]
      change φ.1 (h i v • a.toFun y) = φ.1 (a.toFun (h i v • y))
      rw [a.map_smul_left']
    | add z₁ z₂ h₁ h₂ =>
      rw [(bimodTensorMap _ _).map_add', map_add, map_add, h₁, h₂]
  exact hev _

private noncomputable def transferCharAct {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M) :
    BalancedTensor k Γ (BalancedTensor k Γ M B) X →ₗ[Γᵐᵒᵖ] BalancedTensor k Γ M B := by
  let e1 := balancedAssoc (k := k) (Γ := Γ) (X := M) (Y := B) (Z := X)
  let e2 := (balancedAssoc (k := k) (Γ := Γ) (X := M) (Y := Y) (Z := B)).symm
  let mid : BalancedTensor k Γ M (BalancedTensor k Γ B X) →ₗ[k]
      BalancedTensor k Γ M (BalancedTensor k Γ Y B) :=
    balancedMap (k := k) (Γ := Γ) (LinearMap.id : M →ₗ[k] M) (f.toLinearMap (k := k))
      (fun _ _ => rfl) f.map_smul_left'
  let top : BalancedTensor k Γ (BalancedTensor k Γ M Y) B →ₗ[k] BalancedTensor k Γ M B :=
    balancedMap (k := k) (Γ := Γ) (u.restrictScalars k) (LinearMap.id : B →ₗ[k] B)
      u.map_smul (fun _ _ => rfl)
  let u'k : BalancedTensor k Γ (BalancedTensor k Γ M B) X →ₗ[k] BalancedTensor k Γ M B :=
    top.comp (e2.toLinearMap.comp (mid.comp e1.toLinearMap))
  exact
    { toFun := u'k
      map_add' := u'k.map_add
      map_smul' := fun r z => by
        induction z using balancedTensor_inductionOn with
        | tmul vb x =>
          induction vb using balancedTensor_inductionOn with
          | tmul v w =>
            change top (e2 (BalancedTensor.tmul v (f.toFun (r • BalancedTensor.tmul w x)))) =
              r • top (e2 (BalancedTensor.tmul v (f.toFun (BalancedTensor.tmul w x))))
            rw [f.map_smul_right']
            have hact : ∀ t : BalancedTensor k Γ Y B,
                top (e2 (BalancedTensor.tmul v (r • t))) = r • top (e2 (BalancedTensor.tmul v t)) := fun t => by
              induction t using balancedTensor_inductionOn with
              | tmul y b₀ => rfl
              | add t₁ t₂ h₁ h₂ =>
                rw [smul_add, tmul_add_right, tmul_add_right, map_add, map_add, map_add, map_add,
                  smul_add, h₁, h₂]
            exact hact _
          | add a₁ a₂ h₁ h₂ =>
            rw [tmul_add_left, smul_add, map_add, map_add, smul_add, h₁, h₂]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

private theorem transferCharAct_tmul {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M)
    (v : M) (w : B) (x : X) :
    transferCharAct f M u (BalancedTensor.tmul (BalancedTensor.tmul v w) x) =
      (balancedMap (k := k) (Γ := Γ) (u.restrictScalars k) (LinearMap.id : B →ₗ[k] B)
          u.map_smul (fun _ _ => rfl))
        ((balancedAssoc (k := k) (Γ := Γ) (X := M) (Y := Y) (Z := B)).symm
          (BalancedTensor.tmul v (f.toFun (BalancedTensor.tmul w x)))) := rfl

private noncomputable def transferEndOf {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M)
    (hi : B →ₗ[Γ] Γ) :
    BalancedTensor k Γ Y B →ₗ[k] (BalancedTensor k Γ M B →ₗ[k] BalancedTensor k Γ M B) :=
  balancedLift
    { toFun := fun y =>
        { toFun := fun b₀ =>
            balancedLift
              { toFun := fun v =>
                  { toFun := fun w =>
                      BalancedTensor.tmul (u (BalancedTensor.tmul v (hi w • y))) b₀
                    map_add' := fun w₁ w₂ => by rw [map_add, add_smul, tmul_add_right, map_add, tmul_add_left]
                    map_smul' := fun c w => by
                      have hh : hi (c • w) = c • hi w := by
                        rw [← algebraMap_smul Γ c w, map_smul, algebraMap_smul]
                      change BalancedTensor.tmul (u (BalancedTensor.tmul v (hi (c • w) • y))) b₀ =
                        c • BalancedTensor.tmul (u (BalancedTensor.tmul v (hi w • y))) b₀
                      rw [hh, smul_assoc, tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖ c, map_smul,
                        algebraMap_smul, tmul_smul_left] }
                map_add' := fun v₁ v₂ => LinearMap.ext fun w => by
                  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                  rw [tmul_add_left, map_add, tmul_add_left]
                map_smul' := fun c v => LinearMap.ext fun w => by
                  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                  rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul, tmul_smul_left] }
              (fun v r w => by
                change BalancedTensor.tmul (u (BalancedTensor.tmul (MulOpposite.op r • v) (hi w • y))) b₀ =
                  BalancedTensor.tmul (u (BalancedTensor.tmul v (hi (r • w) • y))) b₀
                rw [hi.map_smul, smul_eq_mul, mul_smul, tmul_balanced])
          map_add' := fun b₁ b₂ => balancedTensor_linearMap_ext fun v w => tmul_add_right _ b₁ b₂
          map_smul' := fun c b₀ => balancedTensor_linearMap_ext fun v w => tmul_smul_right c _ b₀ }
      map_add' := fun y₁ y₂ => LinearMap.ext fun b₀ => balancedTensor_linearMap_ext fun v w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        change BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • (y₁ + y₂)))) b₀ =
          BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • y₁))) b₀ +
          BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • y₂))) b₀
        rw [smul_add, tmul_add_right, map_add, tmul_add_left]
      map_smul' := fun c y => LinearMap.ext fun b₀ => balancedTensor_linearMap_ext fun v w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        change BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • (c • y)))) b₀ =
          c • BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • y))) b₀
        rw [smul_comm, tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖ c, map_smul,
          algebraMap_smul, tmul_smul_left] }
    (fun y r b₀ => balancedTensor_linearMap_ext fun v w => by
      change BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • (MulOpposite.op r • y)))) b₀ =
        BalancedTensor.tmul (k := k) (Γ := Γ) (u (BalancedTensor.tmul v (hi w • y))) (r • b₀)
      rw [smul_comm (hi w) (MulOpposite.op r) y, ← tmul_balanced]
      congr 1
      have hact : BalancedTensor.tmul (k := k) (Γ := Γ) v (MulOpposite.op r • (hi w • y)) =
          MulOpposite.op r • BalancedTensor.tmul v (hi w • y) := rfl
      rw [hact, map_smul])

private theorem transferEndOf_tmul {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M) (hi : B →ₗ[Γ] Γ)
    (y : Y) (b₀ : B) (v : M) (w : B) :
    transferEndOf M u hi (BalancedTensor.tmul y b₀) (BalancedTensor.tmul v w) =
      BalancedTensor.tmul (u (BalancedTensor.tmul v (hi w • y))) b₀ := rfl

private noncomputable def transferTopMap {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M) :
    BalancedTensor k Γ M (BalancedTensor k Γ Y B) →ₗ[k] BalancedTensor k Γ M B :=
  (balancedMap (k := k) (Γ := Γ) (u.restrictScalars k) (LinearMap.id : B →ₗ[k] B)
      u.map_smul (fun _ _ => rfl)).comp
    (balancedAssoc (k := k) (Γ := Γ) (X := M) (Y := Y) (Z := B)).symm.toLinearMap

private theorem transferTopMap_tmul {B Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M)
    (v : M) (y : Y) (b₀ : B) :
    transferTopMap M u (BalancedTensor.tmul v (BalancedTensor.tmul y b₀)) =
      BalancedTensor.tmul (u (BalancedTensor.tmul v y)) b₀ := rfl

/-- Action of `T_f` on a generator character `χ_{M, u}`: `T_f χ_{M, u} = χ_{M ⊗ B, (u ⊗ 1)(1 ⊗ f)}`. -/
theorem transferOp_charFunctional {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M]
    (u : BalancedTensor k Γ M Y →ₗ[Γᵐᵒᵖ] M) :
    ∃ (u' : BalancedTensor k Γ (BalancedTensor k Γ M B) X →ₗ[Γᵐᵒᵖ] BalancedTensor k Γ M B),
      (transferOp f ⟨charFunctional (k := k) (Γ := Γ) M u, charFunctional_mem_cyclicForms M u⟩).1 =
        charFunctional (k := k) (Γ := Γ) (BalancedTensor k Γ M B) u' := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  let u' := transferCharAct f M u
  refine ⟨u', ?_⟩
  rw [transferOp_eq_transferWithBasis b h hbh]
  apply LinearMap.ext; intro x
  let endOf (i : Fin d) := transferEndOf (k := k) (Γ := Γ) M u (h i)
  have htr_endOf : ∀ (i : Fin d) (z : BalancedTensor k Γ Y B),
      LinearMap.trace k (BalancedTensor k Γ M B) (endOf i z) =
        evalDual (h i) ⟨charFunctional (k := k) (Γ := Γ) M u, charFunctional_mem_cyclicForms M u⟩ z := by
    intro i z
    induction z using balancedTensor_inductionOn with
    | tmul y b₀ =>
      let tMap : BalancedTensor k Γ M B →ₗ[k] M :=
        balancedLift
          { toFun := fun v =>
              { toFun := fun w => u (BalancedTensor.tmul v (h i w • y))
                map_add' := fun w₁ w₂ => by rw [map_add, add_smul, tmul_add_right, map_add]
                map_smul' := fun c w => by
                  have hh : h i (c • w) = c • h i w := by
                    rw [← algebraMap_smul Γ c w, map_smul, algebraMap_smul]
                  change u (BalancedTensor.tmul v (h i (c • w) • y)) = c • u (BalancedTensor.tmul v (h i w • y))
                  rw [hh, smul_assoc, tmul_smul_right, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
            map_add' := fun v₁ v₂ => LinearMap.ext fun w => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
              rw [tmul_add_left, map_add]
            map_smul' := fun c v => LinearMap.ext fun w => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
              rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
          (fun v r w => by
            change u (BalancedTensor.tmul (MulOpposite.op r • v) (h i w • y)) =
              u (BalancedTensor.tmul v (h i (r • w) • y))
            rw [(h i).map_smul, smul_eq_mul, mul_smul, tmul_balanced])
      let sMap : M →ₗ[k] BalancedTensor k Γ M B :=
        { toFun := fun v => BalancedTensor.tmul v b₀
          map_add' := fun v₁ v₂ => tmul_add_left v₁ v₂ b₀
          map_smul' := fun c v => tmul_smul_left c v b₀ }
      have hfac : endOf i (BalancedTensor.tmul y b₀) = sMap.comp tMap :=
        balancedTensor_linearMap_ext fun v w => transferEndOf_tmul M u (h i) y b₀ v w
      rw [hfac, LinearMap.trace_comp_comm', evalDual_tmul]
      unfold charFunctional
      dsimp only [LinearMap.comp_apply]
      congr 1
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  let actX : BalancedTensor k Γ M B →ₗ[k] BalancedTensor k Γ M B :=
    { toFun := fun vb => u' (BalancedTensor.tmul vb x)
      map_add' := fun a₁ a₂ => by rw [tmul_add_left, map_add]
      map_smul' := fun c a => by
        change u' (BalancedTensor.tmul (c • a) x) = c • u' (BalancedTensor.tmul a x)
        rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
  have hsum_end : actX = ∑ i : Fin d, endOf i (f.toFun (BalancedTensor.tmul (b i) x)) := by
    apply balancedTensor_linearMap_ext; intro v w
    rw [LinearMap.sum_apply]
    have hexp : f.toFun (BalancedTensor.tmul w x) =
        ∑ i : Fin d, h i w • f.toFun (BalancedTensor.tmul (b i) x) := by
      conv_lhs => rw [← hbh w]
      have hsum : BalancedTensor.tmul (k := k) (Γ := Γ) (∑ i : Fin d, h i w • b i) x =
          ∑ i : Fin d, h i w • BalancedTensor.tmul (b i) x := by
        classical
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert i₀ S hi₀ ih => rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, tmul_add_left, ih]; rfl
      rw [hsum]
      have hfsum : ∀ (S : Finset (Fin d)) (g : Fin d → BalancedTensor k Γ B X),
          f.toFun (∑ i ∈ S, g i) = ∑ i ∈ S, f.toFun (g i) := fun S g => by
        classical
        induction S using Finset.induction_on with
        | empty =>
          have hf0 : f.toFun 0 = 0 := by
            have := f.map_add' 0 0; rw [add_zero] at this
            exact add_left_cancel (this.symm.trans (add_zero _).symm)
          simpa using hf0
        | insert i₀ S hi₀ ih => rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, f.map_add', ih]
      rw [hfsum]
      refine Finset.sum_congr rfl fun i _ => f.map_smul_left' _ _
    have hstep : ∀ (i : Fin d) (z : BalancedTensor k Γ Y B),
        transferTopMap M u (BalancedTensor.tmul v (h i w • z)) = endOf i z (BalancedTensor.tmul v w) := fun i z => by
      induction z using balancedTensor_inductionOn with
      | tmul y b₀ =>
        change transferTopMap M u (BalancedTensor.tmul v (BalancedTensor.tmul (h i w • y) b₀)) = _
        rw [transferTopMap_tmul, transferEndOf_tmul]
      | add z₁ z₂ h₁ h₂ =>
        rw [smul_add, tmul_add_right, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    have hact_val : actX (BalancedTensor.tmul v w) =
        transferTopMap M u (BalancedTensor.tmul v (f.toFun (BalancedTensor.tmul w x))) :=
      transferCharAct_tmul f M u v w x
    rw [hact_val, hexp]
    have hsum_tmul : BalancedTensor.tmul (k := k) (Γ := Γ) v
          (∑ i : Fin d, h i w • f.toFun (BalancedTensor.tmul (b i) x)) =
        ∑ i : Fin d, BalancedTensor.tmul v (h i w • f.toFun (BalancedTensor.tmul (b i) x)) := by
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert i₀ S hi₀ ih => rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, tmul_add_right, ih]
    rw [hsum_tmul, map_sum]
    exact Finset.sum_congr rfl fun i _ => hstep i _
  have hRHS_val : charFunctional (k := k) (Γ := Γ) (BalancedTensor k Γ M B) u' x =
      LinearMap.trace k (BalancedTensor k Γ M B) actX := by
    unfold charFunctional; dsimp only [LinearMap.comp_apply]; congr 1
  rw [hRHS_val, hsum_end, map_sum]
  change ∑ i : Fin d, evalDual (h i) _ (f.toFun (BalancedTensor.tmul (b i) x)) = _
  exact Finset.sum_congr rfl fun i _ => (htr_endOf i _).symm

/-- `transferOp f` preserves the character subspace `chSubCyclic`. -/
theorem transferOp_mem_chSubCyclic {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    {φ : CyclicForms k Γ Y} (hφ : φ ∈ chSubCyclic k Γ Y) :
    transferOp f φ ∈ chSubCyclic k Γ X := by
  have hmem : ∀ ψ (hψ : ψ ∈ Ch k Γ Y),
      (transferOp f ⟨ψ, ch_le_cyclicForms Y hψ⟩).1 ∈ Ch k Γ X := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨M, _, _, _, _, _, u, rfl⟩
      obtain ⟨u', hu'⟩ := transferOp_charFunctional f M u
      rw [hu']
      exact charFunctional_mem_Ch (BalancedTensor k Γ M B) u'
    | zero =>
      change (transferOp f (0 : CyclicForms k Γ Y)).1 ∈ Ch k Γ X
      rw [map_zero]; exact Submodule.zero_mem _
    | add g₁ g₂ hg₁ hg₂ h₁ h₂ =>
      let φ₁ : CyclicForms k Γ Y := ⟨g₁, ch_le_cyclicForms Y hg₁⟩
      let φ₂ : CyclicForms k Γ Y := ⟨g₂, ch_le_cyclicForms Y hg₂⟩
      have hsum : (⟨g₁ + g₂, ch_le_cyclicForms Y (Submodule.add_mem _ hg₁ hg₂)⟩ :
            CyclicForms k Γ Y) = φ₁ + φ₂ := rfl
      rw [hsum, map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c g hg h =>
      let φ₁ : CyclicForms k Γ Y := ⟨g, ch_le_cyclicForms Y hg⟩
      have hsm : (⟨c • g, ch_le_cyclicForms Y (Submodule.smul_mem _ c hg)⟩ :
            CyclicForms k Γ Y) = c • φ₁ := rfl
      rw [hsm, map_smul]; exact Submodule.smul_mem _ c h
  exact hmem φ.1 hφ

/-- Key positive-characteristic restriction lemma: if `f : B ⊗ X → Y ⊗ B` factors through a
projective bimodule, then `transferOp f` maps ALL of `H(Y)` into `Ch(X)` (hence induces `0` on
`H(Y) / Ch(Y)`). -/
theorem transferOp_factorsThroughProj_mem_chSubCyclic [Module.Finite k Γ] {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f) (φ : CyclicForms k Γ Y) :
    transferOp f φ ∈ chSubCyclic k Γ X := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  obtain ⟨n, α, β, hαβ⟩ := hf
  -- Decompose `f = ∑ j : Fin n, β_j ∘ α_j` through single copies of `FreeBimod k Γ`.
  have hsingle : ∀ (α₀ : BimodHom Γ (BalancedTensor k Γ B X) (FreeBimod k Γ))
      (β₀ : BimodHom Γ (FreeBimod k Γ) (BalancedTensor k Γ Y B)),
      transferOp (β₀.comp α₀) φ ∈ chSubCyclic k Γ X := by
    intro α₀ β₀
    -- `β₀` is determined by `z₀ := β₀ (1 ⊗_k 1) ∈ Y ⊗_Γ B`. Induct on `z₀`.
    have hz : ∀ (z₀ : BalancedTensor k Γ Y B),
        transferOp ((freeBimodHomOfElem (k := k) (Γ := Γ) z₀).comp α₀) φ ∈ chSubCyclic k Γ X := by
      intro z₀
      induction z₀ using balancedTensor_inductionOn with
      | tmul y₀ b₀ =>
        -- Define `ψ : FreeBimod k Γ →ₗ[Γᵐᵒᵖ] B` by `a ⊗_k c ↦ φ (a • y₀) • (op c • b₀)`.
        let ψk : FreeBimod k Γ →ₗ[k] B :=
          (TensorProduct.lift
            { toFun := fun a =>
                { toFun := fun c => φ.1 (a • y₀) • (MulOpposite.op c • b₀)
                  map_add' := fun c₁ c₂ => by rw [MulOpposite.op_add, add_smul, smul_add]
                  map_smul' := fun t c => by
                    rw [MulOpposite.op_smul, smul_assoc, smul_comm _ t]; rfl }
              map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                rw [add_smul, map_add, add_smul]
              map_smul' := fun t a => LinearMap.ext fun c => by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                rw [smul_assoc, map_smul, smul_assoc] }
          ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
        let ψ : FreeBimod k Γ →ₗ[Γᵐᵒᵖ] B :=
          { toFun := ψk
            map_add' := ψk.map_add
            map_smul' := fun r ⟨v⟩ => by
              induction v using TensorProduct.inductionOn with
              | tmul a c =>
                change φ.1 (a • y₀) • (MulOpposite.op (c * r.unop) • b₀) =
                  r • (φ.1 (a • y₀) • (MulOpposite.op c • b₀))
                rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop, smul_comm]
              | add v₁ v₂ h₁ h₂ =>
                have hadd : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
                rw [hadd, smul_add, map_add, map_add, smul_add, h₁, h₂] }
        let u : BalancedTensor k Γ B X →ₗ[Γᵐᵒᵖ] B :=
          { toFun := fun z => ψ (α₀.toFun z)
            map_add' := fun z₁ z₂ => by rw [α₀.map_add', map_add]
            map_smul' := fun r z => by rw [α₀.map_smul_right', map_smul]; rfl }
        rw [mem_chSubCyclic]
        have heq : (transferOp ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul y₀ b₀)).comp α₀) φ).1 =
            charFunctional (k := k) (Γ := Γ) B u := by
          rw [transferOp_eq_transferWithBasis b h hbh]
          apply LinearMap.ext; intro x
          -- Expand `α₀ (w ⊗ x)` in a `k`-basis `eΓ` of `Γ` on the second tensor factor!
          let eΓ := Module.finBasis k Γ
          let eΓ' := eΓ.dualBasis
          -- For each `t`, `q t : B →ₗ[Γ] Γ` extracts the `eΓ t`-coefficient of `α₀ (w ⊗ x)`.
          let proj (t : Fin (Module.finrank k Γ)) : FreeBimod k Γ →ₗ[Γ] Γ :=
            let pk : FreeBimod k Γ →ₗ[k] Γ :=
              (TensorProduct.lift
                { toFun := fun a =>
                    { toFun := fun c => (eΓ' t c) • a
                      map_add' := fun c₁ c₂ => by rw [map_add, add_smul]
                      map_smul' := fun s c => by rw [map_smul, smul_assoc]; rfl }
                  map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                    exact smul_add _ a₁ a₂
                  map_smul' := fun s a => LinearMap.ext fun c => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                    exact smul_comm _ s a }
              ).comp (freeBimodEquivTensor (k := k) (Γ := Γ)).toLinearMap
            { toFun := pk
              map_add' := pk.map_add
              map_smul' := fun r ⟨v⟩ => by
                induction v using TensorProduct.inductionOn with
                | tmul a c =>
                  change (eΓ' t c) • (r * a) = r * ((eΓ' t c) • a)
                  exact (mul_smul_comm _ r a).symm
                | add v₁ v₂ h₁ h₂ =>
                  have hadd : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
                  rw [hadd, smul_add, map_add, map_add, smul_add, h₁, h₂] }
          have hdecomp : ∀ v : FreeBimod k Γ,
              v = ∑ t : Fin (Module.finrank k Γ), FreeBimod.mk (proj t v ⊗ₜ[k] eΓ t) := fun ⟨z⟩ => by
            induction z using TensorProduct.inductionOn with
            | tmul a c =>
              have hc : c = ∑ t : Fin (Module.finrank k Γ), (eΓ' t c) • eΓ t := by
                simp [eΓ']
              conv_lhs => rw [hc]
              rw [TensorProduct.tmul_sum]
              have hsum : FreeBimod.mk (∑ t : Fin (Module.finrank k Γ), a ⊗ₜ[k] ((eΓ' t c) • eΓ t)) =
                  ∑ t : Fin (Module.finrank k Γ), FreeBimod.mk (a ⊗ₜ[k] ((eΓ' t c) • eΓ t)) := by
                classical
                induction (Finset.univ : Finset (Fin (Module.finrank k Γ))) using Finset.induction_on with
                | empty => rfl
                | insert t₀ S ht₀ ih => rw [Finset.sum_insert ht₀, Finset.sum_insert ht₀, ← ih]; rfl
              rw [hsum]
              refine Finset.sum_congr rfl fun t _ => congrArg FreeBimod.mk ?_
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl
            | add z₁ z₂ h₁ h₂ =>
              have hadd : FreeBimod.mk (z₁ + z₂) = FreeBimod.mk z₁ + FreeBimod.mk z₂ := rfl
              rw [hadd]
              conv_lhs => rw [h₁, h₂]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_add]; exact (congrArg FreeBimod.mk (TensorProduct.add_tmul _ _ _)).symm
          have hβ_eval : ∀ (i : Fin d) (v : FreeBimod k Γ),
              evalDual (h i) φ ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul y₀ b₀)).toFun v) =
                ∑ t : Fin (Module.finrank k Γ),
                  φ.1 ((h i (MulOpposite.op (eΓ t) • b₀) * proj t v) • y₀) := fun i v => by
            conv_lhs => rw [hdecomp v]
            have hfsum : ∀ (S : Finset (Fin (Module.finrank k Γ)))
                (g : Fin (Module.finrank k Γ) → FreeBimod k Γ),
                (freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul (k := k) (Γ := Γ) y₀ b₀)).toFun
                    (∑ t ∈ S, g t) =
                  ∑ t ∈ S, (freeBimodHomOfElem (k := k) (Γ := Γ)
                    (BalancedTensor.tmul (k := k) (Γ := Γ) y₀ b₀)).toFun (g t) := by
              intro S g; classical
              induction S using Finset.induction_on with
              | empty =>
                have h0 := (freeBimodHomOfElem (k := k) (Γ := Γ)
                  (BalancedTensor.tmul (k := k) (Γ := Γ) y₀ b₀)).map_add' 0 0
                rw [add_zero] at h0
                simpa using add_left_cancel (h0.symm.trans (add_zero _).symm)
              | insert t₀ S ht₀ ih =>
                rw [Finset.sum_insert ht₀, Finset.sum_insert ht₀,
                  (freeBimodHomOfElem (k := k) (Γ := Γ) _).map_add', ih]
            rw [hfsum, map_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            change evalDual (h i) φ (proj t v • (MulOpposite.op (eΓ t) • BalancedTensor.tmul y₀ b₀)) = _
            change evalDual (h i) φ (BalancedTensor.tmul (proj t v • y₀) (MulOpposite.op (eΓ t) • b₀)) = _
            rw [evalDual_tmul, smul_smul]
          -- Compute LHS using `hβ_eval` and left dual basis of `B`.
          have hLHS : (transferWithBasis b h hbh
                ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul y₀ b₀)).comp α₀) φ).1 x =
              ∑ t : Fin (Module.finrank k Γ),
                φ.1 (proj t (α₀.toFun (BalancedTensor.tmul (MulOpposite.op (eΓ t) • b₀) x)) • y₀) := by
            change ∑ i : Fin d, evalDual (h i) φ
              ((freeBimodHomOfElem (k := k) (Γ := Γ) (BalancedTensor.tmul y₀ b₀)).toFun
                (α₀.toFun (BalancedTensor.tmul (b i) x))) = _
            simp_rw [hβ_eval]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← map_sum, ← Finset.sum_smul]
            congr 2
            have hterm : ∀ i : Fin d,
                h i (MulOpposite.op (eΓ t) • b₀) * proj t (α₀.toFun (BalancedTensor.tmul (b i) x)) =
                  proj t (α₀.toFun (BalancedTensor.tmul (h i (MulOpposite.op (eΓ t) • b₀) • b i) x)) := fun i => by
              rw [← smul_eq_mul, ← map_smul (proj t), ← α₀.map_smul_left']; rfl
            simp_rw [hterm]
            have hsum_proj : ∑ i : Fin d,
                  proj t (α₀.toFun (BalancedTensor.tmul (h i (MulOpposite.op (eΓ t) • b₀) • b i) x)) =
                proj t (α₀.toFun (BalancedTensor.tmul (∑ i : Fin d, h i (MulOpposite.op (eΓ t) • b₀) • b i) x)) := by
              classical
              induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
              | empty =>
                rw [Finset.sum_empty, Finset.sum_empty, tmul_zero_left]
                have h0 := α₀.map_add' 0 0; rw [add_zero] at h0
                have ha0 : α₀.toFun 0 = 0 := add_left_cancel (h0.symm.trans (add_zero _).symm)
                rw [ha0, map_zero]
              | insert i₀ S hi₀ ih =>
                rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ih, tmul_add_left,
                  α₀.map_add', map_add]
            rw [hsum_proj, hbh]
          -- Compute RHS `charFunctional B u x` as sum of traces of rank-1 maps!
          have hRHS : charFunctional (k := k) (Γ := Γ) B u x =
              ∑ t : Fin (Module.finrank k Γ),
                φ.1 (proj t (α₀.toFun (BalancedTensor.tmul (MulOpposite.op (eΓ t) • b₀) x)) • y₀) := by
            let r1 (t : Fin (Module.finrank k Γ)) : B →ₗ[k] k :=
              { toFun := fun w => φ.1 (proj t (α₀.toFun (BalancedTensor.tmul w x)) • y₀)
                map_add' := fun w₁ w₂ => by
                  rw [tmul_add_left, α₀.map_add', map_add, add_smul, map_add]
                map_smul' := fun c w => by
                  have hαc : α₀.toFun (BalancedTensor.tmul (c • w) x) =
                      c • α₀.toFun (BalancedTensor.tmul w x) := by
                    rw [tmul_smul_left, ← algebraMap_smul Γ c, α₀.map_smul_left', algebraMap_smul]
                  have hpc : proj t (c • α₀.toFun (BalancedTensor.tmul w x)) =
                      c • proj t (α₀.toFun (BalancedTensor.tmul w x)) := by
                    rw [← algebraMap_smul Γ c, map_smul, algebraMap_smul]
                  change φ.1 (proj t (α₀.toFun (BalancedTensor.tmul (c • w) x)) • y₀) =
                    c • φ.1 (proj t (α₀.toFun (BalancedTensor.tmul w x)) • y₀)
                  rw [hαc, hpc, smul_assoc, map_smul] }
            let actB : B →ₗ[k] B :=
              { toFun := fun w => u (BalancedTensor.tmul w x)
                map_add' := fun w₁ w₂ => by rw [tmul_add_left, map_add]
                map_smul' := fun c w => by
                  change u (BalancedTensor.tmul (c • w) x) = c • u (BalancedTensor.tmul w x)
                  rw [tmul_smul_left, ← algebraMap_smul Γᵐᵒᵖ c, map_smul, algebraMap_smul] }
            have hact_eq : actB =
                ∑ t : Fin (Module.finrank k Γ), (r1 t).smulRight (MulOpposite.op (eΓ t) • b₀) := by
              apply LinearMap.ext; intro w
              rw [LinearMap.sum_apply]
              change ψ (α₀.toFun (BalancedTensor.tmul w x)) = _
              conv_lhs => rw [hdecomp (α₀.toFun (BalancedTensor.tmul w x))]
              rw [map_sum]
              rfl
            change LinearMap.trace k B actB = _
            rw [hact_eq, map_sum]
            refine Finset.sum_congr rfl fun t _ => trace_smulRight (r1 t) _
          rw [hLHS, hRHS]
        rw [heq]
        exact charFunctional_mem_Ch B u
      | add z₁ z₂ h₁ h₂ =>
        have hadd : (freeBimodHomOfElem (k := k) (Γ := Γ) (z₁ + z₂)).comp α₀ =
            ((freeBimodHomOfElem (k := k) (Γ := Γ) z₁).comp α₀).add
              ((freeBimodHomOfElem (k := k) (Γ := Γ) z₂).comp α₀) := by
          ext w
          have hfe : ∀ v : FreeBimod k Γ,
              (freeBimodHomOfElem (k := k) (Γ := Γ) (z₁ + z₂)).toFun v =
                (freeBimodHomOfElem (k := k) (Γ := Γ) z₁).toFun v +
                (freeBimodHomOfElem (k := k) (Γ := Γ) z₂).toFun v := fun ⟨u⟩ => by
            induction u using TensorProduct.inductionOn with
            | tmul a c =>
              change a • (MulOpposite.op c • (z₁ + z₂)) =
                a • (MulOpposite.op c • z₁) + a • (MulOpposite.op c • z₂)
              rw [smul_add, smul_add]
            | add u₁ u₂ hu₁ hu₂ =>
              have hu : FreeBimod.mk (u₁ + u₂) = FreeBimod.mk u₁ + FreeBimod.mk u₂ := rfl
              rw [hu, (freeBimodHomOfElem _).map_add', (freeBimodHomOfElem _).map_add',
                (freeBimodHomOfElem _).map_add', hu₁, hu₂]; abel
          exact hfe (α₀.toFun w)
        rw [hadd, transferOp_add, LinearMap.add_apply]
        exact Submodule.add_mem _ h₁ h₂
    have hβ_eq : β₀ = freeBimodHomOfElem (k := k) (Γ := Γ)
        (β₀.toFun (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) := by
      ext ⟨v⟩
      induction v using TensorProduct.inductionOn with
      | tmul a c =>
        have h1 : FreeBimod.mk (a ⊗ₜ[k] c) =
            a • (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) := by
          apply congrArg FreeBimod.mk
          change a ⊗ₜ[k] c = (a * 1) ⊗ₜ[k] (1 * c)
          rw [mul_one, one_mul]
        rw [h1, β₀.map_smul_left', β₀.map_smul_right']
        change a • (MulOpposite.op c • β₀.toFun (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) =
          (freeBimodHomOfElem (k := k) (Γ := Γ) _).toFun (a • (MulOpposite.op c • _))
        rw [(freeBimodHomOfElem _).map_smul_left', (freeBimodHomOfElem _).map_smul_right']
        congr 2
        change β₀.toFun (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) =
          (1 : Γ) • (MulOpposite.op (1 : Γ) • β₀.toFun (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))))
        rw [MulOpposite.op_one, one_smul, one_smul]
      | add v₁ v₂ h₁ h₂ =>
        have hv : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
        rw [hv, β₀.map_add', (freeBimodHomOfElem _).map_add', h₁, h₂]
    rw [hβ_eq]
    exact hz _
  -- Assemble `f` from its `n` coordinate components `j : Fin n`.
  let αj (j : Fin n) : BimodHom Γ (BalancedTensor k Γ B X) (FreeBimod k Γ) :=
    { toFun := fun z => α.toFun z j
      map_add' := fun z₁ z₂ => congrFun (α.map_add' z₁ z₂) j
      map_smul_left' := fun r z => congrFun (α.map_smul_left' r z) j
      map_smul_right' := fun r z => congrFun (α.map_smul_right' r z) j }
  let βj (j : Fin n) : BimodHom Γ (FreeBimod k Γ) (BalancedTensor k Γ Y B) :=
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
  have hf_sum : transferOp f = ∑ j : Fin n, transferOp ((βj j).comp (αj j)) := by
    rw [transferOp_eq_transferWithBasis b h hbh]
    have hRHS : ∀ j : Fin n, transferOp ((βj j).comp (αj j)) =
        transferWithBasis b h hbh ((βj j).comp (αj j)) := fun j =>
      transferOp_eq_transferWithBasis b h hbh _
    simp_rw [hRHS]
    ext ψ x
    rw [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.sum_apply]
    change ∑ i : Fin d, evalDual (h i) ψ (f.toFun (BalancedTensor.tmul (b i) x)) =
      ∑ j : Fin n, ∑ i : Fin d, evalDual (h i) ψ ((βj j).toFun ((αj j).toFun (BalancedTensor.tmul (b i) x)))
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, hαβ]
    congr 1
    have hvec : α.toFun (BalancedTensor.tmul (b i) x) =
        ∑ j : Fin n, Pi.single j (α.toFun (BalancedTensor.tmul (b i) x) j) := by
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
  rw [hf_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => hsingle (αj j) (βj j)

/-- The unit swap `B ⊗_Γ Γ ≃ Γ ⊗_Γ B` for `T_{1_B}`. -/
noncomputable def bimodUnitSwap (B : Type u)
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    BimodHom Γ (BalancedTensor k Γ B Γ) (BalancedTensor k Γ Γ B) :=
  (bimodLid (k := k) (Γ := Γ) (X := B)).symm.toBimodHom.comp
    (bimodRid (k := k) (Γ := Γ) (X := B)).toBimodHom

/-- Lemma 5.8(2): `T_{1_B}` sends `χ_M` to `χ_{M ⊗_Γ B}`! -/
theorem transferOp_unitSwap_moduleChar {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    (M : Type u) [AddCommGroup M] [Module k M] [Module Γᵐᵒᵖ M] [IsScalarTower k Γᵐᵒᵖ M]
    [Module.Finite k M] :
    transferOp (bimodUnitSwap (k := k) (Γ := Γ) B) (moduleChar (k := k) (Γ := Γ) M) =
      moduleChar (k := k) (Γ := Γ) (BalancedTensor k Γ M B) := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  apply Subtype.ext; apply LinearMap.ext; intro r
  rw [transferOp_eq_transferWithBasis b h hbh]
  -- Evaluate LHS directly via dual basis of `B` and compare to `moduleChar (M ⊗ B) r`.
  let mrB : BalancedTensor k Γ M B →ₗ[k] BalancedTensor k Γ M B :=
    { toFun := fun z => MulOpposite.op r • z
      map_add' := smul_add _
      map_smul' := fun c z => (smul_comm c (MulOpposite.op r) z).symm }
  let tMap (i : Fin d) : BalancedTensor k Γ M B →ₗ[k] M :=
    balancedLift
      { toFun := fun v =>
          { toFun := fun w => MulOpposite.op (h i w) • v
            map_add' := fun w₁ w₂ => by rw [map_add, MulOpposite.op_add, add_smul]
            map_smul' := fun c w => by
              have hh : h i (c • w) = c • h i w := by
                rw [← algebraMap_smul Γ c w, map_smul, algebraMap_smul]
              change MulOpposite.op (h i (c • w)) • v = c • (MulOpposite.op (h i w) • v)
              rw [hh, MulOpposite.op_smul, smul_assoc] }
        map_add' := fun v₁ v₂ => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          exact smul_add _ v₁ v₂
        map_smul' := fun c v => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          exact (smul_comm c _ v).symm }
      (fun v s w => by
        change MulOpposite.op (h i w) • (MulOpposite.op s • v) = MulOpposite.op (h i (s • w)) • v
        rw [(h i).map_smul, smul_eq_mul, MulOpposite.op_mul, mul_smul])
  let sMap (i : Fin d) : M →ₗ[k] BalancedTensor k Γ M B :=
    { toFun := fun v => BalancedTensor.tmul v (MulOpposite.op r • b i)
      map_add' := fun v₁ v₂ => tmul_add_left v₁ v₂ _
      map_smul' := fun c v => tmul_smul_left c v _ }
  have hdecomp : mrB = ∑ i : Fin d, (sMap i).comp (tMap i) := by
    apply balancedTensor_linearMap_ext; intro v w
    rw [LinearMap.sum_apply]
    change BalancedTensor.tmul v (MulOpposite.op r • w) =
      ∑ i : Fin d, BalancedTensor.tmul (MulOpposite.op (h i w) • v) (MulOpposite.op r • b i)
    have hterm : ∀ i : Fin d,
        BalancedTensor.tmul (k := k) (Γ := Γ) (MulOpposite.op (h i w) • v) (MulOpposite.op r • b i) =
          BalancedTensor.tmul v (MulOpposite.op r • (h i w • b i)) := fun i => by
      rw [tmul_balanced, smul_comm]
    simp_rw [hterm]
    have hsum : ∑ i : Fin d, BalancedTensor.tmul (k := k) (Γ := Γ) v (MulOpposite.op r • (h i w • b i)) =
        BalancedTensor.tmul v (MulOpposite.op r • ∑ i : Fin d, h i w • b i) := by
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert i₀ S hi₀ ih =>
        rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, smul_add, tmul_add_right, ih]
    rw [hsum, hbh w]
  change ∑ i : Fin d, evalDual (h i) (moduleChar (k := k) (Γ := Γ) M)
      (BalancedTensor.tmul (1 : Γ) (MulOpposite.op r • b i)) =
    LinearMap.trace k (BalancedTensor k Γ M B) mrB
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalDual_tmul, smul_eq_mul, mul_one, LinearMap.trace_comp_comm']
  change LinearMap.trace k M _ = LinearMap.trace k M (tMap i ∘ₗ sMap i)
  congr 1

/-- Matrix of `transferOp (bimodUnitSwap B)` restricted to `chSubCyclic k Γ Γ` in the basis
`chGammaBasis D` is `(D.leftMatrix B)ᵀ.map Int.cast`. -/
theorem toMatrix_transferOp_unitSwap [Module.Finite k Γ] (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] :
    LinearMap.toMatrix (chGammaBasis D) (chGammaBasis D)
      ((transferOp (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h)) =
      (Matrix.transpose (D.leftMatrix B)).map (Int.cast : ℤ → k) := by
  ext j i
  rw [LinearMap.toMatrix_apply, chGammaBasis_repr]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  have hact : ((transferOp (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h)) (chGammaBasis D i) =
      ⟨moduleChar (k := k) (Γ := Γ) (BalancedTensor k Γ (SplitSimpleRight D i) B),
        moduleChar_mem_chSubCyclic _⟩ := by
    apply Subtype.ext
    simpa [chGammaBasis_apply, simpleChar] using
      transferOp_unitSwap_moduleChar (k := k) (Γ := Γ) (B := B) (SplitSimpleRight D i)
  rw [hact, moduleChar_eq_sum_simpleChar D]
  have hsum : (∑ l : Fin D.m,
        (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
          (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p l)) : k) •
        simpleChar D l).1.1 (D.p j) =
      ∑ l : Fin D.m,
        (Module.finrank k (SplitSimpleRight.rightPeirce (k := k)
          (M := BalancedTensor k Γ (SplitSimpleRight D i) B) (D.p l)) : k) *
        (simpleChar D l).1.1 (D.p j) := by
    simp
  rw [hsum, Finset.sum_eq_single j]
  · simp [simpleChar_apply_p, SplitData.leftMatrix]
  · intro l _ hlj; simp [simpleChar_apply_p, hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Lemma 5.8(3) for `T`: `T_{1_{B ⊗ B}} = id` on ALL of `CyclicForms k Γ B`. -/
theorem transferOp_id_BB {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] :
    transferOp (BimodHom.id (BalancedTensor k Γ B B)) =
      (LinearMap.id : CyclicForms k Γ B →ₗ[k] CyclicForms k Γ B) := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  rw [transferOp_eq_transferWithBasis b h hbh]
  ext φ x
  change ∑ i : Fin d, evalDual (h i) φ (BalancedTensor.tmul (b i) x) = φ.1 x
  simp_rw [evalDual_tmul]
  rw [← map_sum, hbh x]

/-- The rotation operator `ρ_f : H(B ⊗ Y) →ₗ[k] H(B ⊗ X)` defined as `f^* ∘ rotate`. -/
noncomputable def rotOp {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    CyclicForms k Γ (BalancedTensor k Γ B Y) →ₗ[k]
      CyclicForms k Γ (BalancedTensor k Γ B X) :=
  (CyclicForms.pullback f).comp (CyclicForms.rotate (k := k) (Γ := Γ)).toLinearMap

theorem rotOp_add {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    rotOp (f.add g) = rotOp f + rotOp g := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z
  change (CyclicForms.rotate φ).1 (f.toFun z + g.toFun z) =
    (CyclicForms.rotate φ).1 (f.toFun z) + (CyclicForms.rotate φ).1 (g.toFun z)
  exact map_add _ _ _

theorem rotOp_smul {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (c : k) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    rotOp (f.smul c) = c • rotOp f := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z
  change (CyclicForms.rotate φ).1 (c • f.toFun z) = c • (CyclicForms.rotate φ).1 (f.toFun z)
  exact map_smul _ _ _

/-- Lemma 5.8(1) for `ρ`: naturality `ρ_{(a ⊗ 1_B) ∘ f ∘ (1_B ⊗ g)} = (1_B ⊗ g)^* ∘ ρ_f ∘ (1_B ⊗ a)^*`. -/
theorem rotOp_natural {B X X' Y Y' : Type u}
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
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    (g : BimodHom Γ X' X) (a : BimodHom Γ Y Y') :
    rotOp ((bimodTensorMap (k := k) a (BimodHom.id B)).comp
        (f.comp (bimodTensorMap (k := k) (BimodHom.id B) g))) =
      (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id B) g)).comp
        ((rotOp f).comp (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id B) a))) := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z
  have hrot : ∀ w : BalancedTensor k Γ Y B,
      (CyclicForms.rotate φ).1 ((bimodTensorMap (k := k) a (BimodHom.id B)).toFun w) =
        (CyclicForms.rotate (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id B) a) φ)).1 w := by
    intro w
    induction w using balancedTensor_inductionOn with
    | tmul y b => rfl
    | add w₁ w₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', map_add, map_add, h₁, h₂]
  exact hrot _

theorem rotOp_mem_chSubCyclic {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B))
    {φ : CyclicForms k Γ (BalancedTensor k Γ B Y)}
    (hφ : φ ∈ chSubCyclic k Γ (BalancedTensor k Γ B Y)) :
    rotOp f φ ∈ chSubCyclic k Γ (BalancedTensor k Γ B X) :=
  pullback_mem_chSubCyclic f (rotate_mem_chSubCyclic hφ)

/-- If `f : B ⊗ X → Y ⊗ B` factors through a projective bimodule, then `rotOp f` maps ALL of
`H(B ⊗ Y)` into `Ch(B ⊗ X)`. -/
theorem rotOp_factorsThroughProj_mem_chSubCyclic [Module.Finite k Γ] {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f)
    (φ : CyclicForms k Γ (BalancedTensor k Γ B Y)) :
    rotOp f φ ∈ chSubCyclic k Γ (BalancedTensor k Γ B X) := by
  obtain ⟨n, α, β, hαβ⟩ := hf
  -- Every cyclic form on `FreeBimod k Γ ≃ Γ ⊗_Γ FreeBimod k Γ` is in `Ch(FreeBimod k Γ)`!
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
  -- Write `rotOp f φ = ∑ j, α_j^* (β_j^* (rotate φ))`.
  let αj (j : Fin n) : BimodHom Γ (BalancedTensor k Γ B X) (FreeBimod k Γ) :=
    { toFun := fun z => α.toFun z j
      map_add' := fun z₁ z₂ => congrFun (α.map_add' z₁ z₂) j
      map_smul_left' := fun r z => congrFun (α.map_smul_left' r z) j
      map_smul_right' := fun r z => congrFun (α.map_smul_right' r z) j }
  let βj (j : Fin n) : BimodHom Γ (FreeBimod k Γ) (BalancedTensor k Γ Y B) :=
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
  have heq : rotOp f φ =
      ∑ j : Fin n, CyclicForms.pullback (αj j) (CyclicForms.pullback (βj j) (CyclicForms.rotate φ)) := by
    apply Subtype.ext; apply LinearMap.ext; intro z
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    change (CyclicForms.rotate φ).1 (f.toFun z) =
      ∑ j : Fin n, (CyclicForms.rotate φ).1 ((βj j).toFun ((αj j).toFun z))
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

/-- Lemma 5.8(3) for `ρ`: `ρ_{1_B} = id` on `H(B ⊗_Γ Γ)` and `ρ_{1_{B ⊗ B}} = rotate`. -/
theorem rotOp_unitSwap {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    rotOp (bimodUnitSwap (k := k) (Γ := Γ) B) =
      (LinearMap.id : CyclicForms k Γ (BalancedTensor k Γ B Γ) →ₗ[k]
        CyclicForms k Γ (BalancedTensor k Γ B Γ)) := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z
  induction z using balancedTensor_inductionOn with
  | tmul b r =>
    change φ.1 (BalancedTensor.tmul (MulOpposite.op r • b) (1 : Γ)) =
      φ.1 (BalancedTensor.tmul b r)
    rw [tmul_balanced]
    congr 2; simp
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem rotOp_id_BB {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B] :
    rotOp (BimodHom.id (BalancedTensor k Γ B B)) =
      (CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap := by
  apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z; rfl

end TransferOperators

/-! ### 6. Ordinary trace closing lemma, character formula, and CharZero trace equality -/

section OrdinaryTraceFormula

variable {k : Type u} [Field k] {Γ : Type u} [Ring Γ] [Algebra k Γ] [Module.Finite k Γ]

/-- The trace difference `δ_X(f) = tr(T_f | Ch(X)) - tr(ρ_f | Ch(B ⊗ X))` in `k`. -/
noncomputable def deltaCh {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) : k :=
  LinearMap.trace k (chSubCyclic k Γ X)
    ((transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h)) -
  LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B X))
    ((rotOp f).restrict (fun _ h => rotOp_mem_chSubCyclic f h))

omit [Module.Finite k Γ] in
theorem deltaCh_add {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) :
    deltaCh (f.add g) = deltaCh f + deltaCh g := by
  unfold deltaCh
  have h1 : (transferOp (f.add g)).restrict (fun _ h => transferOp_mem_chSubCyclic _ h) =
      (transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h) +
      (transferOp g).restrict (fun _ h => transferOp_mem_chSubCyclic g h) := by
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun (transferOp_add f g) φ
  have h2 : (rotOp (f.add g)).restrict (fun _ h => rotOp_mem_chSubCyclic _ h) =
      (rotOp f).restrict (fun _ h => rotOp_mem_chSubCyclic f h) +
      (rotOp g).restrict (fun _ h => rotOp_mem_chSubCyclic g h) := by
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun (rotOp_add f g) φ
  rw [h1, h2, map_add, map_add]; ring

omit [Module.Finite k Γ] in
theorem deltaCh_smul {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    (c : k) (f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)) :
    deltaCh (f.smul c) = c * deltaCh f := by
  unfold deltaCh
  have h1 : (transferOp (f.smul c)).restrict (fun _ h => transferOp_mem_chSubCyclic _ h) =
      c • (transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h) := by
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun (transferOp_smul c f) φ
  have h2 : (rotOp (f.smul c)).restrict (fun _ h => rotOp_mem_chSubCyclic _ h) =
      c • (rotOp f).restrict (fun _ h => rotOp_mem_chSubCyclic f h) := by
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun (rotOp_smul c f) φ
  rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

omit [Module.Finite k Γ] in
/-- Lemma 5.9 (cyclicity of `δ`): `δ_X((g ⊗ 1_B) ∘ v) = δ_Y(v ∘ (1_B ⊗ g))`. -/
theorem deltaCh_cyclicity {B X Y : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module Γ Y] [Module Γᵐᵒᵖ Y]
    [SMulCommClass Γ Γᵐᵒᵖ Y] [IsScalarTower k Γ Y] [IsScalarTower k Γᵐᵒᵖ Y]
    [Module.Finite k Y]
    (g : BimodHom Γ Y X) (v : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ Y B)) :
    deltaCh ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v) =
      deltaCh (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) := by
  unfold deltaCh
  let gStar : chSubCyclic k Γ X →ₗ[k] chSubCyclic k Γ Y :=
    (CyclicForms.pullback g).restrict (fun _ h => pullback_mem_chSubCyclic g h)
  let Tv : chSubCyclic k Γ Y →ₗ[k] chSubCyclic k Γ X :=
    (transferOp v).restrict (fun _ h => transferOp_mem_chSubCyclic v h)
  let gBStar : chSubCyclic k Γ (BalancedTensor k Γ B X) →ₗ[k]
      chSubCyclic k Γ (BalancedTensor k Γ B Y) :=
    (CyclicForms.pullback (bimodTensorMap (k := k) (BimodHom.id B) g)).restrict
      (fun _ h => pullback_mem_chSubCyclic _ h)
  let ρv : chSubCyclic k Γ (BalancedTensor k Γ B Y) →ₗ[k]
      chSubCyclic k Γ (BalancedTensor k Γ B X) :=
    (rotOp v).restrict (fun _ h => rotOp_mem_chSubCyclic v h)
  have hT1 : (transferOp ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v)).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h) = Tv.comp gStar := by
    have hnat := transferOp_natural v (BimodHom.id X) g
    have h1 : bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id X) =
        BimodHom.id (BalancedTensor k Γ B X) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul b x => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    have h2 : CyclicForms.pullback (BimodHom.id X) =
        (LinearMap.id : CyclicForms k Γ X →ₗ[k] CyclicForms k Γ X) := by ext φ x; rfl
    have hcomp_id : v.comp (BimodHom.id (BalancedTensor k Γ B X)) = v := rfl
    rw [h1, hcomp_id, h2, LinearMap.id_comp] at hnat
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun hnat φ
  have hT2 : (transferOp (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g))).restrict
        (fun _ h => transferOp_mem_chSubCyclic _ h) = gStar.comp Tv := by
    have hnat := transferOp_natural v g (BimodHom.id Y)
    have h1 : bimodTensorMap (k := k) (BimodHom.id Y) (BimodHom.id B) =
        BimodHom.id (BalancedTensor k Γ Y B) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul y b => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    have h2 : CyclicForms.pullback (BimodHom.id Y) =
        (LinearMap.id : CyclicForms k Γ Y →ₗ[k] CyclicForms k Γ Y) := by ext φ y; rfl
    have hcomp_id : (BimodHom.id (BalancedTensor k Γ Y B)).comp
        (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
        v.comp (bimodTensorMap (k := k) (BimodHom.id B) g) := rfl
    rw [h1, hcomp_id, h2, LinearMap.comp_id] at hnat
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun hnat φ
  have hR1 : (rotOp ((bimodTensorMap (k := k) g (BimodHom.id B)).comp v)).restrict
        (fun _ h => rotOp_mem_chSubCyclic _ h) = ρv.comp gBStar := by
    have hnat := rotOp_natural v (BimodHom.id X) g
    have h1 : bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id X) =
        BimodHom.id (BalancedTensor k Γ B X) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul b x => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    have h2 : CyclicForms.pullback (BimodHom.id (BalancedTensor k Γ B X)) =
        (LinearMap.id : CyclicForms k Γ (BalancedTensor k Γ B X) →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z; rfl
    have hcomp_id : v.comp (BimodHom.id (BalancedTensor k Γ B X)) = v := rfl
    rw [h1, hcomp_id, h2, LinearMap.id_comp] at hnat
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun hnat φ
  have hR2 : (rotOp (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g))).restrict
        (fun _ h => rotOp_mem_chSubCyclic _ h) = gBStar.comp ρv := by
    have hnat := rotOp_natural v g (BimodHom.id Y)
    have h1 : bimodTensorMap (k := k) (BimodHom.id Y) (BimodHom.id B) =
        BimodHom.id (BalancedTensor k Γ Y B) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul y b => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    have h2 : bimodTensorMap (k := k) (BimodHom.id B) (BimodHom.id Y) =
        BimodHom.id (BalancedTensor k Γ B Y) := by
      ext z; induction z using balancedTensor_inductionOn with
      | tmul b y => rfl
      | add z₁ z₂ h₁ h₂ => rw [(bimodTensorMap _ _).map_add', h₁, h₂]; rfl
    have h3 : CyclicForms.pullback (BimodHom.id (BalancedTensor k Γ B Y)) =
        (LinearMap.id : CyclicForms k Γ (BalancedTensor k Γ B Y) →ₗ[k] _) := by
      apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro z; rfl
    have hcomp_id : (BimodHom.id (BalancedTensor k Γ Y B)).comp
        (v.comp (bimodTensorMap (k := k) (BimodHom.id B) g)) =
        v.comp (bimodTensorMap (k := k) (BimodHom.id B) g) := rfl
    rw [h1, hcomp_id, h2, h3, LinearMap.comp_id] at hnat
    apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
    exact LinearMap.congr_fun hnat φ
  rw [hT1, hT2, hR1, hR2]
  exact congrArg₂ (· - ·) (trace_comp_comm_field gStar Tv)
    (trace_comp_comm_field gBStar ρv)

/-- Lemma 5.10(2): for `F = FreeBimod k Γ` and any `f : B ⊗ F → F ⊗ B`, `δ_F(f) = 0`. -/
theorem deltaCh_free {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    (f : BimodHom Γ (BalancedTensor k Γ B (FreeBimod k Γ))
      (BalancedTensor k Γ (FreeBimod k Γ) B)) :
    deltaCh f = 0 := by
  have : Module.Finite Γ B := Module.Finite.of_restrictScalars_finite k Γ B
  obtain ⟨d, b, h, hbh⟩ := exists_finite_left_dualBasis (Γ := Γ) (M := B)
  -- Identify `chSubCyclic F ≃ₗ[k] DΓ` and `chSubCyclic (B ⊗ F) ≃ₗ[k] DB` via `CyclicForms.freeEquiv`!
  let eF_top : chSubCyclic k Γ (FreeBimod k Γ) ≃ₗ[k] CyclicForms k Γ (FreeBimod k Γ) :=
    LinearEquiv.ofTop (chSubCyclic k Γ (FreeBimod k Γ)) (by
      rw [eq_top_iff]; intro φ _
      let eLid := bimodLid (k := k) (Γ := Γ) (X := FreeBimod k Γ)
      have h1 : CyclicForms.pullback eLid.toBimodHom φ ∈
          chSubCyclic k Γ (BalancedTensor k Γ Γ (FreeBimod k Γ)) := by
        rw [chSubCyclic_free_eq_top]; trivial
      have h2 := pullback_mem_chSubCyclic eLid.symm.toBimodHom h1
      have heq : CyclicForms.pullback eLid.symm.toBimodHom (CyclicForms.pullback eLid.toBimodHom φ) = φ := by
        ext u; exact congrArg φ.1 (eLid.right_inv u)
      rwa [heq] at h2)
  let eBF_top : chSubCyclic k Γ (BalancedTensor k Γ B (FreeBimod k Γ)) ≃ₗ[k]
      CyclicForms k Γ (BalancedTensor k Γ B (FreeBimod k Γ)) :=
    LinearEquiv.ofTop _ chSubCyclic_free_eq_top
  let eLidF := bimodLid (k := k) (Γ := Γ) (X := FreeBimod k Γ)
  let eLidH : CyclicForms k Γ (BalancedTensor k Γ Γ (FreeBimod k Γ)) ≃ₗ[k]
      CyclicForms k Γ (FreeBimod k Γ) :=
    LinearEquiv.ofLinearMap
      (CyclicForms.pullback eLidF.symm.toBimodHom)
      (CyclicForms.pullback eLidF.toBimodHom)
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun u => congrArg φ.1 (eLidF.right_inv u)))
      (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun u => congrArg φ.1 (eLidF.left_inv u)))
  let eDΓ : (Γ →ₗ[k] k) ≃ₗ[k] chSubCyclic k Γ (FreeBimod k Γ) :=
    (CyclicForms.freeEquiv (k := k) (Γ := Γ) (V := Γ)).trans (eLidH.trans eF_top.symm)
  let eDB : (B →ₗ[k] k) ≃ₗ[k] chSubCyclic k Γ (BalancedTensor k Γ B (FreeBimod k Γ)) :=
    (CyclicForms.freeEquiv (k := k) (Γ := Γ) (V := B)).trans eBF_top.symm
  -- Express `f` on `B ⊗_Γ F ≃ B ⊗_k Γ` via `q : B →ₗ[Γ] Γ` and `b₀ : B`:
  -- Wait: use a `k`-basis `eB` of `B`! Every `f (w ⊗ (1 ⊗_k 1)) ∈ F ⊗_Γ B` is a unique sum
  -- `∑ t, (q_t w ⊗_k 1) ⊗_Γ eB t` since `F ⊗_Γ B ≃ Γ ⊗_k B`!
  let eB := Module.finBasis k B
  let eB' := eB.dualBasis
  -- Isomorphism `F ⊗_Γ B →ₗ[k] Γ ⊗_k B` sending `(a ⊗_k c) ⊗_Γ w ↦ a ⊗_k (c • w)`.
  let toΓB : BalancedTensor k Γ (FreeBimod k Γ) B →ₗ[k] (Γ ⊗[k] B) :=
    balancedLift
      { toFun := fun u =>
          { toFun := fun w =>
              (TensorProduct.lift
                ({ toFun := fun a =>
                    { toFun := fun c => a ⊗ₜ[k] (c • w)
                      map_add' := fun c₁ c₂ => by rw [add_smul, TensorProduct.tmul_add]
                      map_smul' := fun s c => by
                        rw [smul_assoc, TensorProduct.tmul_smul]; rfl
                    }
                   map_add' := fun a₁ a₂ => LinearMap.ext fun c => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
                    exact TensorProduct.add_tmul a₁ a₂ _
                   map_smul' := fun s a => LinearMap.ext fun c => by
                    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
                    exact TensorProduct.smul_tmul' s a _
                } : Γ →ₗ[k] Γ →ₗ[k] (Γ ⊗[k] B))
              ) u.val
            map_add' := fun w₁ w₂ => by
              cases u with | mk z =>
              induction z using TensorProduct.inductionOn with
              | tmul a c =>
                change a ⊗ₜ[k] (c • (w₁ + w₂)) = a ⊗ₜ[k] (c • w₁) + a ⊗ₜ[k] (c • w₂)
                rw [smul_add, TensorProduct.tmul_add]
              | add z₁ z₂ h₁ h₂ =>
                change TensorProduct.lift _ (z₁ + z₂) = TensorProduct.lift _ (z₁ + z₂) + TensorProduct.lift _ (z₁ + z₂)
                rw [map_add, map_add, map_add, h₁, h₂]; abel_nf
            map_smul' := fun s w => by
              cases u with | mk z =>
              induction z using TensorProduct.inductionOn with
              | tmul a c =>
                change a ⊗ₜ[k] (c • (s • w)) = s • (a ⊗ₜ[k] (c • w))
                rw [smul_comm c s, TensorProduct.tmul_smul]
              | add z₁ z₂ h₁ h₂ =>
                dsimp only [RingHom.id_apply] at h₁ h₂ ⊢
                rw [map_add, map_add, smul_add, h₁, h₂] }
        map_add' := fun ⟨z₁⟩ ⟨z₂⟩ => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          exact map_add _ z₁ z₂
        map_smul' := fun s ⟨z⟩ => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          exact map_smul _ s z }
      (fun ⟨z⟩ r w => by
        induction z using TensorProduct.inductionOn with
        | tmul a c =>
          change a ⊗ₜ[k] ((c * r) • w) = a ⊗ₜ[k] (c • (r • w))
          rw [mul_smul]
        | add z₁ z₂ h₁ h₂ =>
          change TensorProduct.lift _ (TensorProduct.map LinearMap.id (LinearMap.mulRight k r) (z₁ + z₂)) =
            TensorProduct.lift _ (z₁ + z₂)
          rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂)
  let fromΓB : (Γ ⊗[k] B) →ₗ[k] BalancedTensor k Γ (FreeBimod k Γ) B :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun w => BalancedTensor.tmul (FreeBimod.mk (a ⊗ₜ[k] (1 : Γ))) w
            map_add' := fun w₁ w₂ => tmul_add_right _ w₁ w₂
            map_smul' := fun s w => tmul_smul_right s _ w }
        map_add' := fun a₁ a₂ => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          have h1 : FreeBimod.mk ((a₁ + a₂) ⊗ₜ[k] (1 : Γ)) =
              FreeBimod.mk (a₁ ⊗ₜ[k] (1 : Γ)) + FreeBimod.mk (a₂ ⊗ₜ[k] (1 : Γ)) :=
            congrArg FreeBimod.mk (TensorProduct.add_tmul a₁ a₂ 1)
          rw [h1, tmul_add_left]
        map_smul' := fun s a => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          have h1 : FreeBimod.mk ((s • a) ⊗ₜ[k] (1 : Γ)) = s • FreeBimod.mk (a ⊗ₜ[k] (1 : Γ)) :=
            congrArg FreeBimod.mk (TensorProduct.smul_tmul' s a 1)
          rw [h1, tmul_smul_left] }
  have hfromTo : ∀ z : BalancedTensor k Γ (FreeBimod k Γ) B, fromΓB (toΓB z) = z := fun z => by
    induction z using balancedTensor_inductionOn with
    | tmul u w =>
      cases u with | mk v =>
      induction v using TensorProduct.inductionOn with
      | tmul a c =>
        change BalancedTensor.tmul (FreeBimod.mk (a ⊗ₜ[k] (1 : Γ))) (c • w) =
          BalancedTensor.tmul (FreeBimod.mk (a ⊗ₜ[k] c)) w
        rw [← tmul_balanced]
        congr 1; apply congrArg FreeBimod.mk
        change a ⊗ₜ[k] (1 * c) = a ⊗ₜ[k] c; rw [one_mul]
      | add v₁ v₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
        rw [hadd, tmul_add_left, map_add, map_add, h₁, h₂]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  -- Extract left `Γ`-linear maps `q_t : B →ₗ[Γ] Γ` such that
  -- `f (w ⊗ (1 ⊗_k 1)) = ∑ t, (q_t w ⊗_k 1) ⊗_Γ eB t`.
  let projΓ (t : Fin (Module.finrank k B)) : (Γ ⊗[k] B) →ₗ[k] Γ :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun w => (eB' t w) • a
            map_add' := fun w₁ w₂ => by rw [map_add, add_smul]
            map_smul' := fun s w => by rw [map_smul, smul_assoc]; rfl }
        map_add' := fun a₁ a₂ => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          exact smul_add _ a₁ a₂
        map_smul' := fun s a => LinearMap.ext fun w => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          exact smul_comm _ s a }
  have htoΓB_left : ∀ (r : Γ) (z : BalancedTensor k Γ (FreeBimod k Γ) B),
      toΓB (r • z) = TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id (toΓB z) := fun r z => by
    induction z using balancedTensor_inductionOn with
    | tmul u w =>
      cases u with | mk v =>
      induction v using TensorProduct.inductionOn with
      | tmul a c => rfl
      | add v₁ v₂ h₁ h₂ =>
        have hadd : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
        rw [hadd, tmul_add_left, smul_add, map_add, map_add, map_add, h₁, h₂]
    | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, map_add, h₁, h₂]
  have hproj_mulLeft : ∀ (t : Fin (Module.finrank k B)) (r : Γ) (v : Γ ⊗[k] B),
      projΓ t (TensorProduct.map (LinearMap.mulLeft k r) LinearMap.id v) = r * projΓ t v := fun t r v => by
    induction v using TensorProduct.inductionOn with
    | tmul a w =>
      change (eB' t w) • (r * a) = r * ((eB' t w) • a); exact (mul_smul_comm _ r a).symm
    | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, mul_add, h₁, h₂]
  have hdecomp_ΓB : ∀ v : Γ ⊗[k] B,
      v = ∑ t : Fin (Module.finrank k B), projΓ t v ⊗ₜ[k] eB t := fun v => by
    induction v using TensorProduct.inductionOn with
    | tmul a w =>
      have hw : w = ∑ t : Fin (Module.finrank k B), (eB' t w) • eB t := by
        simp [eB']
      conv_lhs => rw [hw]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
    | add v₁ v₂ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_add, TensorProduct.add_tmul]
  let q (t : Fin (Module.finrank k B)) : B →ₗ[Γ] Γ :=
    { toFun := fun w => projΓ t (toΓB (f.toFun (BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))))))
      map_add' := fun w₁ w₂ => by rw [tmul_add_left, f.map_add', map_add, map_add]
      map_smul' := fun r w => by
        change projΓ t (toΓB (f.toFun (r • BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))))) = _
        rw [f.map_smul_left', htoΓB_left, hproj_mulLeft]; rfl }
  let uMap (t : Fin (Module.finrank k B)) : Γ →ₗ[k] B :=
    { toFun := fun a => MulOpposite.op a • eB t
      map_add' := fun a₁ a₂ => by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun s a => by
        dsimp only [RingHom.id_apply]
        rw [MulOpposite.op_smul, smul_assoc] }
  -- Now compare `T_f` on `DΓ` with `∑ t, (q_t ∘ u_t)^*` and `ρ_f` on `DB` with `∑ t, (u_t ∘ q_t)^*`!
  have hf_exp : ∀ (w : B) (a : Γ),
      f.toFun (BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] a))) =
        ∑ t : Fin (Module.finrank k B),
          BalancedTensor.tmul (FreeBimod.mk (q t w ⊗ₜ[k] (1 : Γ))) (MulOpposite.op a • eB t) := by
    intro w a
    have h1 : BalancedTensor.tmul (k := k) (Γ := Γ) w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] a)) =
        MulOpposite.op a • BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) := by
      congr 1; apply congrArg FreeBimod.mk
      change (1 : Γ) ⊗ₜ[k] a = (1 : Γ) ⊗ₜ[k] (1 * a); rw [one_mul]
    rw [h1, f.map_smul_right']
    conv_lhs => rw [← hfromTo (f.toFun (BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))))]
    rw [hdecomp_ΓB (toΓB _), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => rfl
  have hT_conj : (eDΓ.symm.toLinearMap.comp
        (((transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h)).comp eDΓ.toLinearMap)) =
      ∑ t : Fin (Module.finrank k B), ((q t).restrictScalars k |>.comp (uMap t)).dualMap := by
    ext ℓ a
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    have htr := congrArg (fun φ : CyclicForms k Γ (FreeBimod k Γ) => φ.1 (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] a)))
      (LinearMap.congr_fun (transferOp_eq_transferWithBasis b h hbh f) (eDΓ ℓ).1)
    have hLHS : (eDΓ.symm.toLinearMap.comp
          (((transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h)).comp eDΓ.toLinearMap)) ℓ a =
        (transferOp f (eDΓ ℓ).1).1 (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] a)) := by
      change (transferOp f (eDΓ ℓ).1).1 (a • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) = _
      rw [(transferOp f (eDΓ ℓ).1).2 a (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))]
      congr 1; apply congrArg FreeBimod.mk
      change (1 : Γ) ⊗ₜ[k] (1 * a) = (1 : Γ) ⊗ₜ[k] a; rw [one_mul]
    rw [hLHS, htr]
    change ∑ i : Fin d, evalDual (h i) (eDΓ ℓ).1
        (f.toFun (BalancedTensor.tmul (b i) (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] a)))) =
      ∑ t : Fin (Module.finrank k B), ℓ (q t (MulOpposite.op a • eB t))
    simp_rw [hf_exp, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hterm : ∀ i : Fin d,
        evalDual (h i) (eDΓ ℓ).1
            (BalancedTensor.tmul (FreeBimod.mk (q t (b i) ⊗ₜ[k] (1 : Γ))) (MulOpposite.op a • eB t)) =
          ℓ (h i (MulOpposite.op a • eB t) * q t (b i)) := fun i => by
      change (eDΓ ℓ).1.1 (h i (MulOpposite.op a • eB t) • FreeBimod.mk (q t (b i) ⊗ₜ[k] (1 : Γ))) = _
      change ℓ ((1 : Γ) • (MulOpposite.op (h i (MulOpposite.op a • eB t) * q t (b i)) • (1 : Γ))) = _
      simp
    simp_rw [hterm, ← map_sum]
    congr 1
    have hq : ∀ i : Fin d, h i (MulOpposite.op a • eB t) * q t (b i) =
        q t (h i (MulOpposite.op a • eB t) • b i) := fun i => by rw [(q t).map_smul]; rfl
    simp_rw [hq, ← map_sum, hbh]
  have hR_conj : (eDB.symm.toLinearMap.comp
        (((rotOp f).restrict (fun _ h => rotOp_mem_chSubCyclic f h)).comp eDB.toLinearMap)) =
      ∑ t : Fin (Module.finrank k B), ((uMap t).comp ((q t).restrictScalars k)).dualMap := by
    ext ℓ w
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    change (CyclicForms.rotate (eDB ℓ).1).1
        (f.toFun (BalancedTensor.tmul w (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))))) =
      ∑ t : Fin (Module.finrank k B), ℓ (MulOpposite.op (q t w) • eB t)
    rw [hf_exp w 1, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change ℓ ((1 : Γ) • (MulOpposite.op (q t w) • (MulOpposite.op (1 : Γ) • eB t))) = _
    rw [MulOpposite.op_one, one_smul, one_smul]
  unfold deltaCh
  have htrT : LinearMap.trace k (chSubCyclic k Γ (FreeBimod k Γ))
        ((transferOp f).restrict (fun _ h => transferOp_mem_chSubCyclic f h)) =
      LinearMap.trace k (Γ →ₗ[k] k)
        (∑ t : Fin (Module.finrank k B), ((q t).restrictScalars k |>.comp (uMap t)).dualMap) := by
    rw [← hT_conj]
    exact trace_conj_sub_equiv eDΓ.symm _
  have htrR : LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B (FreeBimod k Γ)))
        ((rotOp f).restrict (fun _ h => rotOp_mem_chSubCyclic f h)) =
      LinearMap.trace k (B →ₗ[k] k)
        (∑ t : Fin (Module.finrank k B), ((uMap t).comp ((q t).restrictScalars k)).dualMap) := by
    rw [← hR_conj]
    exact trace_conj_sub_equiv eDB.symm _
  rw [htrT, htrR, map_sum, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [trace_dualMap, trace_dualMap, LinearMap.trace_comp_comm']

/-- Lemma 5.11 (Ordinary Closing Lemma): if `f : B ⊗ X → X ⊗ B` factors through a projective
bimodule, then `δ_X(f) = 0`. -/
theorem deltaCh_factorsThroughProj {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    {f : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)}
    (hf : FactorsThroughProjectiveBimodule k Γ f) :
    deltaCh f = 0 := by
  -- Pick a finite `k`-basis `eX` of `X` giving a bimodule surjection `g : F^d → X`,
  -- and lift the map `Fin n → F → X ⊗ B` along `g ⊗ 1_B : F^d ⊗ B → X ⊗ B`!
  let eX := Module.finBasis k X
  let dX := Module.finrank k X
  let gj (j : Fin dX) : BimodHom Γ (FreeBimod k Γ) X := freeBimodHomOfElem (k := k) (Γ := Γ) (eX j)
  -- `g : (Fin dX → FreeBimod k Γ) → X` is surjective, hence `g ⊗ 1_B` is surjective!
  have hsurj : ∀ z : BalancedTensor k Γ X B,
      ∃ w : Fin dX → BalancedTensor k Γ (FreeBimod k Γ) B,
        z = ∑ j : Fin dX, (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).toFun (w j) := by
    intro z
    induction z using balancedTensor_inductionOn with
    | tmul x b =>
      refine ⟨fun j => (eX.repr x j) • BalancedTensor.tmul (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) b, ?_⟩
      have hterm : ∀ j : Fin dX,
          (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).toFun
              ((eX.repr x j) • BalancedTensor.tmul (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) b) =
            BalancedTensor.tmul ((eX.repr x j) • eX j) b := fun j => by
        rw [← tmul_smul_left]
        change BalancedTensor.tmul ((gj j).toFun ((eX.repr x j) • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) b = _
        have h1 : (gj j).toFun ((eX.repr x j) • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) =
            (eX.repr x j) • eX j := by
          have := (gj j).map_smul_left' (algebraMap k Γ (eX.repr x j)) (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))
          rw [algebraMap_smul, algebraMap_smul] at this
          rw [this]
          congr 1
          change (1 : Γ) • (MulOpposite.op (1 : Γ) • eX j) = eX j
          rw [MulOpposite.op_one, one_smul, one_smul]
        rw [h1]
      simp_rw [hterm]
      have hsum : ∑ j : Fin dX, BalancedTensor.tmul (k := k) (Γ := Γ) ((eX.repr x j) • eX j) b =
          BalancedTensor.tmul (∑ j : Fin dX, (eX.repr x j) • eX j) b := by
        classical
        induction (Finset.univ : Finset (Fin dX)) using Finset.induction_on with
        | empty => simp
        | insert j₀ S hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, tmul_add_left, ih]
      rw [hsum, eX.sum_repr x]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁⟩ := h₁
      obtain ⟨w₂, hw₂⟩ := h₂
      refine ⟨w₁ + w₂, ?_⟩
      simp only [Pi.add_apply, (bimodTensorMap _ _).map_add', Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hw₁ hw₂
  obtain ⟨n, α, β, hαβ⟩ := hf
  -- For each `i : Fin n`, lift `β (Pi.single i (1 ⊗_k 1))` along `∑ j, gj j ⊗ 1_B`.
  choose liftElem hliftElem using fun i : Fin n =>
    hsurj (β.toFun (Pi.single i (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))))
  let vj (j : Fin dX) : BimodHom Γ (BalancedTensor k Γ B X)
      (BalancedTensor k Γ (FreeBimod k Γ) B) :=
    { toFun := fun z => ∑ i : Fin n, (freeBimodHomOfElem (k := k) (Γ := Γ) (liftElem i j)).toFun (α.toFun z i)
      map_add' := fun z₁ z₂ => by
        simp_rw [α.map_add', Pi.add_apply, (freeBimodHomOfElem _).map_add', Finset.sum_add_distrib]
      map_smul_left' := fun r z => by
        simp_rw [α.map_smul_left', Pi.smul_apply, (freeBimodHomOfElem _).map_smul_left', Finset.smul_sum]
      map_smul_right' := fun r z => by
        simp_rw [α.map_smul_right', Pi.smul_apply, (freeBimodHomOfElem _).map_smul_right', Finset.smul_sum] }
  -- Check `f = ∑ j : Fin dX, (gj j ⊗ 1_B) ∘ vj j`!
  have hf_eq : ∀ z : BalancedTensor k Γ B X,
      f.toFun z = ∑ j : Fin dX, ((bimodTensorMap (k := k) (gj j) (BimodHom.id B)).comp (vj j)).toFun z := by
    intro z
    rw [hαβ z]
    have hvec : α.toFun z = ∑ i : Fin n, Pi.single i (α.toFun z i) := by
      funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · exact (Pi.single_eq_same (M := fun _ : Fin n => FreeBimod k Γ) i _).symm
      · intro i' _ hi'; exact Pi.single_eq_of_ne (M := fun _ : Fin n => FreeBimod k Γ) (Ne.symm hi') _
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hβ_sum : β.toFun (α.toFun z) =
        ∑ i : Fin n, β.toFun (Pi.single i (α.toFun z i)) := by
      conv_lhs => rw [hvec]
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := β.map_add' 0 0; rw [add_zero] at h0
        exact add_left_cancel (h0.symm.trans (add_zero _).symm)
      | insert i₀ S hi₀ ih => rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, β.map_add', ih]
    rw [hβ_sum]
    have hRHS : ∀ j : Fin dX,
        ((bimodTensorMap (k := k) (gj j) (BimodHom.id B)).comp (vj j)).toFun z =
          ∑ i : Fin n, (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).toFun
            ((freeBimodHomOfElem (k := k) (Γ := Γ) (liftElem i j)).toFun (α.toFun z i)) := fun j => by
      change (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).toFun
          (∑ i : Fin n, (freeBimodHomOfElem (k := k) (Γ := Γ) (liftElem i j)).toFun (α.toFun z i)) = _
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).map_add' 0 0; rw [add_zero] at h0
        exact add_left_cancel (h0.symm.trans (add_zero _).symm)
      | insert i₀ S hi₀ ih =>
        rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, (bimodTensorMap _ _).map_add', ih]
    simp_rw [hRHS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Show `β (Pi.single i u) = ∑ j, (gj j ⊗ 1_B) ((freeBimodHomOfElem (liftElem i j)) u)` for all `u : FreeBimod k Γ`.
    have hfree_eq : ∀ u : FreeBimod k Γ,
        β.toFun (Pi.single i u) =
          ∑ j : Fin dX, (bimodTensorMap (k := k) (gj j) (BimodHom.id B)).toFun
            ((freeBimodHomOfElem (k := k) (Γ := Γ) (liftElem i j)).toFun u) := fun ⟨v⟩ => by
      induction v using TensorProduct.inductionOn with
      | tmul a c =>
        have h1 : FreeBimod.mk (a ⊗ₜ[k] c) =
            a • (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) := by
          apply congrArg FreeBimod.mk
          change a ⊗ₜ[k] c = (a * 1) ⊗ₜ[k] (1 * c); rw [mul_one, one_mul]
        rw [h1]
        have hsing : Pi.single i (a • (MulOpposite.op c • FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ)))) =
            a • (MulOpposite.op c • (Pi.single i (FreeBimod.mk ((1 : Γ) ⊗ₜ[k] (1 : Γ))) : Fin n → FreeBimod k Γ)) := by
          funext i'; by_cases hi : i' = i
          · subst hi; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hi]
        rw [hsing, β.map_smul_left', β.map_smul_right', hliftElem i, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(freeBimodHomOfElem _).map_smul_left', (freeBimodHomOfElem _).map_smul_right',
          (bimodTensorMap _ _).map_smul_left', (bimodTensorMap _ _).map_smul_right']
        congr 3
        change liftElem i j = (1 : Γ) • (MulOpposite.op (1 : Γ) • liftElem i j)
        rw [MulOpposite.op_one, one_smul, one_smul]
      | add v₁ v₂ h₁ h₂ =>
        have hv : FreeBimod.mk (v₁ + v₂) = FreeBimod.mk v₁ + FreeBimod.mk v₂ := rfl
        rw [hv]
        have hsing : Pi.single i (FreeBimod.mk v₁ + FreeBimod.mk v₂) =
            (Pi.single i (FreeBimod.mk v₁) : Fin n → FreeBimod k Γ) + Pi.single i (FreeBimod.mk v₂) := by
          funext i'; by_cases hi : i' = i
          · subst hi; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hi]
        rw [hsing, β.map_add', h₁, h₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(freeBimodHomOfElem _).map_add', (bimodTensorMap _ _).map_add']
    exact hfree_eq _
  -- By additivity of `deltaCh`, cyclicity (Lemma 5.9), and `deltaCh_free` (Lemma 5.10(2)):
  have hdelta_sum : ∀ (S : Finset (Fin dX))
      (F : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)),
      (∀ z, F.toFun z = ∑ j ∈ S, ((bimodTensorMap (k := k) (gj j) (BimodHom.id B)).comp (vj j)).toFun z) →
      deltaCh F = 0 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro F hF
      have hF0 : F = BimodHom.zero := by
        ext z; change F.toFun z = 0; simpa using hF z
      rw [hF0]
      have h0 := deltaCh_smul (0 : k) (BimodHom.zero (Γ := Γ) (X := BalancedTensor k Γ B X) (Y := BalancedTensor k Γ X B))
      have hsm : (BimodHom.zero (Γ := Γ) (X := BalancedTensor k Γ B X) (Y := BalancedTensor k Γ X B)).smul (0 : k) =
          BimodHom.zero := by ext z; exact zero_smul k _
      rw [hsm, zero_mul] at h0
      exact h0
    | insert j₀ S hj₀ ih =>
      intro F hF
      let Frest : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B) :=
        { toFun := fun z => ∑ j ∈ S, ((bimodTensorMap (k := k) (gj j) (BimodHom.id B)).comp (vj j)).toFun z
          map_add' := fun z₁ z₂ => by
            simp_rw [((bimodTensorMap _ _).comp _).map_add', Finset.sum_add_distrib]
          map_smul_left' := fun r z => by
            simp_rw [((bimodTensorMap _ _).comp _).map_smul_left', Finset.smul_sum]
          map_smul_right' := fun r z => by
            simp_rw [((bimodTensorMap _ _).comp _).map_smul_right', Finset.smul_sum] }
      have hF_split : F = ((bimodTensorMap (k := k) (gj j₀) (BimodHom.id B)).comp (vj j₀)).add Frest := by
        ext z; rw [hF z, Finset.sum_insert hj₀]; rfl
      rw [hF_split, deltaCh_add, deltaCh_cyclicity, deltaCh_free, ih Frest (fun _ => rfl), add_zero]
  exact hdelta_sum Finset.univ f hf_eq

theorem deltaCh_eq_of_stablyEq {B X : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B]
    [AddCommGroup X] [Module k X] [Module Γ X] [Module Γᵐᵒᵖ X]
    [SMulCommClass Γ Γᵐᵒᵖ X] [IsScalarTower k Γ X] [IsScalarTower k Γᵐᵒᵖ X]
    [Module.Finite k X]
    {f g : BimodHom Γ (BalancedTensor k Γ B X) (BalancedTensor k Γ X B)}
    (h : StablyEq k Γ f g) :
    deltaCh f = deltaCh g := by
  have heq : f = (BimodHom.sub f g).add g := by ext z; exact (sub_add_cancel _ _).symm
  have hfsub : FactorsThroughProjectiveBimodule k Γ (BimodHom.sub f g) := h
  rw [heq, deltaCh_add, deltaCh_factorsThroughProj hfsub, zero_add]

/-- **Proposition 5.13** (arbitrary characteristic):
`(Matrix.trace (D.leftMatrix B) : k) = 2 * finrank k (chSubCyclic k Γ B) - tr(σ | chSubCyclic k Γ (B ⊗ B))`. -/
theorem trace_leftMatrix_eq_char_formula (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    ((Matrix.trace (D.leftMatrix B) : ℤ) : k) =
      2 * (Module.finrank k (chSubCyclic k Γ B) : k) -
        LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B B))
          ((CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap.restrict
            (fun _ h => rotate_mem_chSubCyclic h)) := by
  obtain ⟨_, Δ, hεLΔ, _, _, hΔεR⟩ :=
    exists_common_stable_inverse (k := k) (Γ := Γ) ε εL εR hεL hεR hIsoL hIsoR
  -- Define `v : B ⊗ Γ → B ⊗ B` by `Δ ∘ rid`.
  let eRid := bimodRid (k := k) (Γ := Γ) (X := B)
  let eLid := bimodLid (k := k) (Γ := Γ) (X := B)
  let v : BimodHom Γ (BalancedTensor k Γ B Γ) (BalancedTensor k Γ B B) :=
    Δ.comp eRid.toBimodHom
  -- Compare `(ε ⊗ 1_B) ∘ v` with `bimodUnitSwap B` and `v ∘ (1_B ⊗ ε)` with `id_{B ⊗ B}`!
  have h1 : StablyEq k Γ ((bimodTensorMap (k := k) ε (BimodHom.id B)).comp v)
      (bimodUnitSwap (k := k) (Γ := Γ) B) := by
    have hcomp1 : (bimodTensorMap (k := k) ε (BimodHom.id B)).comp v =
        (eLid.symm.toBimodHom.comp (εL.comp Δ)).comp eRid.toBimodHom := by
      ext z
      induction z using balancedTensor_inductionOn with
      | tmul b r =>
        have hstep : ∀ w : BalancedTensor k Γ B B,
            (bimodTensorMap (k := k) ε (BimodHom.id B)).toFun w =
              eLid.symm.toFun (εL.toFun w) := fun w => by
          induction w using balancedTensor_inductionOn with
          | tmul x y =>
            change BalancedTensor.tmul (ε.toFun x) y = BalancedTensor.tmul (1 : Γ) (εL.toFun (BalancedTensor.tmul x y))
            rw [hεL, ← tmul_balanced]
            congr 1; simp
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
      | add z₁ z₂ hz₁ hz₂ =>
        rw [(v.comp _).map_add', (Δ.comp εR).map_add', hz₁, hz₂]
    rw [hcomp]
    exact hΔεR
  have hdelta_eq : deltaCh (bimodUnitSwap (k := k) (Γ := Γ) B) =
      deltaCh (BimodHom.id (BalancedTensor k Γ B B)) :=
    (deltaCh_eq_of_stablyEq h1).symm.trans ((deltaCh_cyclicity ε v).trans (deltaCh_eq_of_stablyEq h2))
  -- Evaluate LHS and RHS of `hdelta_eq`!
  have hLHS : deltaCh (bimodUnitSwap (k := k) (Γ := Γ) B) =
      ((Matrix.trace (D.leftMatrix B) : ℤ) : k) - (Module.finrank k (chSubCyclic k Γ B) : k) := by
    unfold deltaCh
    congr 1
    · rw [LinearMap.trace_eq_matrix_trace k (chGammaBasis D), toMatrix_transferOp_unitSwap D]
      unfold Matrix.trace Matrix.diag
      simp
    · have heq_id : (rotOp (bimodUnitSwap (k := k) (Γ := Γ) B)).restrict
            (fun _ h => rotOp_mem_chSubCyclic (bimodUnitSwap (k := k) (Γ := Γ) B) h) =
          LinearMap.id := by
        apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
        exact LinearMap.congr_fun (rotOp_unitSwap (k := k) (Γ := Γ) (B := B)) φ
      rw [heq_id]
      let eCh : chSubCyclic k Γ (BalancedTensor k Γ B Γ) ≃ₗ[k] chSubCyclic k Γ B :=
        LinearEquiv.ofLinearMap
          ((CyclicForms.pullback eRid.symm.toBimodHom).restrict (fun _ h => pullback_mem_chSubCyclic _ h))
          ((CyclicForms.pullback eRid.toBimodHom).restrict (fun _ h => pullback_mem_chSubCyclic _ h))
          (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun b => congrArg φ.1 (eRid.right_inv b))))
          (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun z => congrArg φ.1 (eRid.left_inv z))))
      exact (trace_id_submodule (chSubCyclic k Γ (BalancedTensor k Γ B Γ))).trans
        (congrArg Nat.cast eCh.finrank_eq)
  have hRHS : deltaCh (BimodHom.id (BalancedTensor k Γ B B)) =
      (Module.finrank k (chSubCyclic k Γ B) : k) -
        LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B B))
          ((CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap.restrict
            (fun _ h => rotate_mem_chSubCyclic h)) := by
    unfold deltaCh
    congr 1
    · have heq_id : (transferOp (BimodHom.id (BalancedTensor k Γ B B))).restrict
            (fun _ h => transferOp_mem_chSubCyclic (BimodHom.id (BalancedTensor k Γ B B)) h) =
          LinearMap.id := by
        apply LinearMap.ext; intro ⟨φ, hφ⟩; apply Subtype.ext
        exact LinearMap.congr_fun (transferOp_id_BB (k := k) (Γ := Γ) (B := B)) φ
      rw [heq_id]
      exact trace_id_submodule (chSubCyclic k Γ B)
  rw [hLHS, hRHS] at hdelta_eq
  calc ((Matrix.trace (D.leftMatrix B) : ℤ) : k)
      = (((Matrix.trace (D.leftMatrix B) : ℤ) : k) - (Module.finrank k (chSubCyclic k Γ B) : k)) +
          (Module.finrank k (chSubCyclic k Γ B) : k) := (sub_add_cancel _ _).symm
    _ = ((Module.finrank k (chSubCyclic k Γ B) : k) -
          LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B B))
            ((CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap.restrict
              (fun _ h => rotate_mem_chSubCyclic h))) +
          (Module.finrank k (chSubCyclic k Γ B) : k) := congrArg (· + _) hdelta_eq
    _ = 2 * (Module.finrank k (chSubCyclic k Γ B) : k) -
          LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B B))
            ((CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap.restrict
              (fun _ h => rotate_mem_chSubCyclic h)) := by ring

omit [Module.Finite k Γ] in
/-- Comparison of the swap trace on `chSubCyclic (B ⊗ B)` under passage to `Γᵐᵒᵖ`:
`tr(σ | Ch_{Γᵐᵒᵖ}(Bᵒᵖ ⊗ Bᵒᵖ)) = tr(σ | Ch_Γ(B ⊗ B))` (and `dim Ch_{Γᵐᵒᵖ}(Bᵒᵖ) = dim Ch_Γ(B)`). -/
theorem op_chSubCyclic_equiv {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] :
    Module.finrank k (chSubCyclic k Γᵐᵒᵖ (BimodOp B)) = Module.finrank k (chSubCyclic k Γ B) ∧
    ∃ e : chSubCyclic k Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) ≃ₗ[k]
        chSubCyclic k Γ (BalancedTensor k Γ B B),
      ∀ φ : chSubCyclic k Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)),
        e ((CyclicForms.rotate.toLinearMap.restrict (fun _ h => rotate_mem_chSubCyclic h)) φ) =
          (CyclicForms.rotate.toLinearMap.restrict (fun _ h => rotate_mem_chSubCyclic h)) (e φ) := by
  constructor
  · let e1 : chSubCyclic k Γᵐᵒᵖ (BimodOp B) ≃ₗ[k] chSubCyclic k Γ B :=
      LinearEquiv.ofLinearMap
        (CyclicForms.opEquiv.toLinearMap.restrict (fun _ h => opEquiv_mem_chSubCyclic h))
        (CyclicForms.opEquiv.symm.toLinearMap.restrict (fun _ h => opEquiv_symm_mem_chSubCyclic h))
        (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (CyclicForms.opEquiv.apply_symm_apply φ))
        (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (CyclicForms.opEquiv.symm_apply_apply φ))
    exact e1.finrank_eq
  · -- Construct the bimodule equivalence `BimodOp (B ⊗_Γ B) ≃ Bᵒᵖ ⊗_{Γᵐᵒᵖ} Bᵒᵖ` reversing tensor order.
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
    let eRev : CyclicForms k Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) ≃ₗ[k]
        CyclicForms k Γᵐᵒᵖ (BimodOp (BalancedTensor k Γ B B)) :=
      LinearEquiv.ofLinearMap
        (CyclicForms.pullback revTo)
        (CyclicForms.pullback revInv)
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun ⟨z⟩ => by
          induction z using balancedTensor_inductionOn with
          | tmul x y => rfl
          | add z₁ z₂ h₁ h₂ =>
            dsimp only [LinearMap.comp_apply, LinearMap.id_apply, CyclicForms.pullback_apply] at h₁ h₂ ⊢
            change φ.1 (revInv.toFun (revTo.toFun (BimodOp.mk z₁ + BimodOp.mk z₂))) =
              φ.1 (BimodOp.mk z₁ + BimodOp.mk z₂)
            rw [revTo.map_add', revInv.map_add', map_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂))
        (LinearMap.ext fun φ => Subtype.ext (balancedTensor_linearMap_ext fun ⟨y⟩ ⟨x⟩ => rfl))
    let eH : CyclicForms k Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)) ≃ₗ[k]
        CyclicForms k Γ (BalancedTensor k Γ B B) :=
      eRev.trans CyclicForms.opEquiv
    refine ⟨LinearEquiv.ofLinearMap
      (eH.toLinearMap.restrict fun φ hφ => opEquiv_mem_chSubCyclic (pullback_mem_chSubCyclic revTo hφ))
      (eH.symm.toLinearMap.restrict fun φ hφ => pullback_mem_chSubCyclic revInv (opEquiv_symm_mem_chSubCyclic hφ))
      (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (eH.apply_symm_apply φ))
      (LinearMap.ext fun ⟨φ, _⟩ => Subtype.ext (eH.symm_apply_apply φ)), fun ⟨φ, hφ⟩ => ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply balancedTensor_linearMap_ext; intro x y
    rfl

/-- **Theorem 5.1 in characteristic zero**: over any field `k` of characteristic zero and any split
finite-dimensional `k`-algebra `Γ`, `Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B)`
in `ℤ`. -/
theorem trace_leftMatrix_eq_rightMatrix_of_charZero [CharZero k] (D : SplitData k Γ) {B : Type u}
    [AddCommGroup B] [Module k B] [Module Γ B] [Module Γᵐᵒᵖ B]
    [SMulCommClass Γ Γᵐᵒᵖ B] [IsScalarTower k Γ B] [IsScalarTower k Γᵐᵒᵖ B]
    [Module.Finite k B] [Module.Projective Γ B] [Module.Projective Γᵐᵒᵖ B]
    (ε : BimodHom Γ B Γ)
    (εL εR : BimodHom Γ (BalancedTensor k Γ B B) B)
    (hεL : ∀ x y : B, εL.toFun (BalancedTensor.tmul x y) = ε.toFun x • y)
    (hεR : ∀ x y : B, εR.toFun (BalancedTensor.tmul x y) = MulOpposite.op (ε.toFun y) • x)
    (hIsoL : IsStablyIso k Γ εL) (hIsoR : IsStablyIso k Γ εR) :
    Matrix.trace (D.leftMatrix B) = Matrix.trace (D.rightMatrix B) := by
  have hL := trace_leftMatrix_eq_char_formula D ε εL εR hεL hεR hIsoL hIsoR
  -- Apply `trace_leftMatrix_eq_char_formula` to `(D.op, BimodOp B)`!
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
  -- Transport `εR` and `εL` to `BimodOp B ⊗_{Γᵐᵒᵖ} BimodOp B → BimodOp B` via tensor reversal!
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
        ext w; change revTo.toFun ⟨g.toFun (εR.toFun (revInv.toFun w).val)⟩ - w =
          revTo.toFun ⟨g.toFun (εR.toFun (revInv.toFun w).val) - (revInv.toFun w).val⟩
        have hsub : ∀ a b, revTo.toFun (a - b) = revTo.toFun a - revTo.toFun b := fun a b => by
          have := revTo.map_add' (a - b) b; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
        change revTo.toFun _ - w = revTo.toFun (_ - revInv.toFun w)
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
  have hR := trace_leftMatrix_eq_char_formula D.op (B := BimodOp B) εOp εL_op εR_op
    hεL_op hεR_op hIsoL_op hIsoR_op
  obtain ⟨hdim, eSwap, heSwap⟩ := op_chSubCyclic_equiv (k := k) (Γ := Γ) (B := B)
  have htr_eq : LinearMap.trace k (chSubCyclic k Γᵐᵒᵖ (BalancedTensor k Γᵐᵒᵖ (BimodOp B) (BimodOp B)))
        (CyclicForms.rotate.toLinearMap.restrict (fun _ h => rotate_mem_chSubCyclic h)) =
      LinearMap.trace k (chSubCyclic k Γ (BalancedTensor k Γ B B))
        (CyclicForms.rotate.toLinearMap.restrict (fun _ h => rotate_mem_chSubCyclic h)) := by
    let rot1 := (CyclicForms.rotate (k := k) (Γ := Γᵐᵒᵖ) (X := BimodOp B) (Y := BimodOp B)).toLinearMap.restrict
      (fun _ h => rotate_mem_chSubCyclic h)
    let rot2 := (CyclicForms.rotate (k := k) (Γ := Γ) (X := B) (Y := B)).toLinearMap.restrict
      (fun _ h => rotate_mem_chSubCyclic h)
    have hconj : rot2 = (eSwap.toLinearMap.comp rot1).comp eSwap.symm.toLinearMap := by
      apply LinearMap.ext; intro φ
      exact (congrArg rot2 (eSwap.apply_symm_apply φ)).symm.trans (heSwap (eSwap.symm φ)).symm
    have hcancel : eSwap.symm.toLinearMap.comp (eSwap.toLinearMap.comp rot1) = rot1 := by
      apply LinearMap.ext; intro φ; exact eSwap.symm_apply_apply (rot1 φ)
    calc LinearMap.trace k _ rot1
        = LinearMap.trace k _ (eSwap.symm.toLinearMap.comp (eSwap.toLinearMap.comp rot1)) := by
          rw [hcancel]
      _ = LinearMap.trace k _ ((eSwap.toLinearMap.comp rot1).comp eSwap.symm.toLinearMap) :=
          trace_comp_comm_field (eSwap.toLinearMap.comp rot1) eSwap.symm.toLinearMap
      _ = LinearMap.trace k _ rot2 := by rw [← hconj]
  have htr_op : Matrix.trace (D.rightMatrix B) = Matrix.trace (D.op.leftMatrix (BimodOp B)) := rfl
  have hcast : ((Matrix.trace (D.leftMatrix B) : ℤ) : k) =
      ((Matrix.trace (D.rightMatrix B) : ℤ) : k) := by
    rw [htr_op, hL, hR, hdim, htr_eq]
  exact Int.cast_injective hcast

end OrdinaryTraceFormula

end ExactCategoriesProjectiveInjective.Bimodule
