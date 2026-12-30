module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Truncated

/-!
# Truncated Witt vector lifts, cyclic replacement, and powered traces

For a perfect field `k` of prime characteristic `p` and `n = p^r`, the truncated Witt vector ring
`O = TruncatedWittVector p (r + 1) k` is a commutative ring of characteristic `p^{r+1}` admitting
a surjective reduction `π : O →+* k` with kernel `p O`.

This file proves:
1. The coefficient-ring properties of `O = TruncatedWittVector p (r + 1) k` and its Frobenius-
   twisted reduction `π'(z) = (π z)^(p^r)`.
2. The **Cyclic Replacement Rule**: for a `ZMod (p^r)`-equivariant family of `O`-matrices,
   replacing the matrices by any other equivariant family with the same reduction modulo `p`
   leaves the sum of traces of cyclic `p^r`-fold products unchanged in `O`.
3. The lift-independent powered trace `poweredTrace red A := tr(Â^n) ∈ O` for `A : V →ₗ[k] V`,
   together with rectangular cyclicity, basis independence, invariant-subspace additivity,
   transpose invariance, unipotent evaluation, and Frobenius comparison
   `poweredTrace (wittReduction p r k) D = poweredTrace (wittFrobReduction p r k) (D ^ (p^r))`
   when `D^(p^r + 1) = 1` over an algebraically closed field.
-/

@[expose] public section

namespace ExactCategoriesProjectiveInjective.Bimodule

universe u w

/-! ### 1. Truncated Witt vectors as a coefficient ring modulo `p^{r+1}` -/

section TruncatedWitt

variable (p : ℕ) [Fact p.Prime] (r : ℕ) (k : Type u) [Field k]

/-- The reduction ring homomorphism `TruncatedWittVector p (r + 1) k →+* k` reading `coeff 0`. -/
noncomputable def wittRed : TruncatedWittVector p (r + 1) k →+* k where
  toFun x := x.coeff ⟨0, Nat.succ_pos r⟩
  map_one' := by
    have h := congrArg (fun z : TruncatedWittVector p (r + 1) k => z.coeff ⟨0, Nat.succ_pos r⟩)
      (WittVector.truncateFun_one (p := p) (n := r + 1) (R := k))
    rw [WittVector.coeff_truncateFun, WittVector.one_coeff_zero] at h
    exact h.symm
  map_zero' := TruncatedWittVector.coeff_zero (p := p) (n := r + 1) (R := k) ⟨0, Nat.succ_pos r⟩
  map_add' x y := by
    have hx : x.out.coeff 0 = x.coeff ⟨0, Nat.succ_pos r⟩ :=
      TruncatedWittVector.coeff_out x ⟨0, Nat.succ_pos r⟩
    have hy : y.out.coeff 0 = y.coeff ⟨0, Nat.succ_pos r⟩ :=
      TruncatedWittVector.coeff_out y ⟨0, Nat.succ_pos r⟩
    have h := congrArg (fun z : TruncatedWittVector p (r + 1) k => z.coeff ⟨0, Nat.succ_pos r⟩)
      (WittVector.truncateFun_add (p := p) (n := r + 1) x.out y.out)
    rw [TruncatedWittVector.truncateFun_out, TruncatedWittVector.truncateFun_out,
      WittVector.coeff_truncateFun, WittVector.add_coeff_zero, hx, hy] at h
    exact h.symm
  map_mul' x y := by
    have hx : x.out.coeff 0 = x.coeff ⟨0, Nat.succ_pos r⟩ :=
      TruncatedWittVector.coeff_out x ⟨0, Nat.succ_pos r⟩
    have hy : y.out.coeff 0 = y.coeff ⟨0, Nat.succ_pos r⟩ :=
      TruncatedWittVector.coeff_out y ⟨0, Nat.succ_pos r⟩
    have h := congrArg (fun z : TruncatedWittVector p (r + 1) k => z.coeff ⟨0, Nat.succ_pos r⟩)
      (WittVector.truncateFun_mul (p := p) (n := r + 1) x.out y.out)
    rw [TruncatedWittVector.truncateFun_out, TruncatedWittVector.truncateFun_out,
      WittVector.coeff_truncateFun, WittVector.mul_coeff_zero, hx, hy] at h
    exact h.symm

@[simp]
theorem wittRed_truncate (x : WittVector p k) :
    wittRed p r k (WittVector.truncate (r + 1) x) = x.coeff 0 :=
  WittVector.coeff_truncate x ⟨0, Nat.succ_pos r⟩

theorem wittRed_surjective : Function.Surjective (wittRed p r k) := fun a =>
  ⟨WittVector.truncate (r + 1) (WittVector.teichmuller p a), by
    rw [wittRed_truncate, WittVector.teichmuller_coeff_zero]⟩

variable [CharP k p]

theorem witt_p_pow_eq_zero :
    ((p : TruncatedWittVector p (r + 1) k) ^ (r + 1)) = 0 := by
  have h : WittVector.truncate (r + 1) ((p : WittVector p k) ^ (r + 1)) =
      (p : TruncatedWittVector p (r + 1) k) ^ (r + 1) := by
    simp
  rw [← h]
  ext i
  rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
  exact WittVector.coeff_p_pow_eq_zero (p := p) (R := k) (ne_of_lt i.isLt)

theorem wittRed_eq_zero_iff [PerfectField k] (x : TruncatedWittVector p (r + 1) k) :
    wittRed p r k x = 0 ↔ ∃ y : TruncatedWittVector p (r + 1) k, x = (p : _) * y := by
  constructor
  · intro hx
    have h0 : x.out.coeff 0 = 0 := by
      have h1 : x.out.coeff 0 = x.coeff ⟨0, Nat.succ_pos r⟩ :=
        TruncatedWittVector.coeff_out x ⟨0, Nat.succ_pos r⟩
      exact h1.trans hx
    let y : WittVector p k := WittVector.mk p fun n => x.out.coeff (n + 1)
    have hy : WittVector.verschiebung y = x.out := by
      ext n
      cases n with
      | zero => simp [WittVector.verschiebung_coeff_zero, h0]
      | succ n => simp [WittVector.verschiebung_coeff_succ, y]
    let e := frobeniusEquiv k p
    let z : WittVector p k := WittVector.mk p fun n => e.symm (y.coeff n)
    have hz : WittVector.frobenius z = y := by
      ext n
      rw [WittVector.coeff_frobenius_charP]
      change e (e.symm (y.coeff n)) = y.coeff n
      exact e.apply_symm_apply _
    have hxp : x.out = z * (p : WittVector p k) := by
      rw [← hy, ← hz, WittVector.verschiebung_frobenius]
    refine ⟨WittVector.truncate (r + 1) z, ?_⟩
    calc x = WittVector.truncate (r + 1) x.out := (TruncatedWittVector.truncateFun_out x).symm
      _ = WittVector.truncate (r + 1) (z * (p : WittVector p k)) := by rw [hxp]
      _ = (p : TruncatedWittVector p (r + 1) k) * WittVector.truncate (r + 1) z := by
        rw [map_mul, map_natCast, mul_comm]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

/-- An integer vanishes in `TruncatedWittVector p (r + 1) k` iff it is divisible by `p^{r+1}`. -/
theorem witt_intCast_eq_zero_iff (m : ℤ) :
    (m : TruncatedWittVector p (r + 1) k) = 0 ↔ ((p ^ (r + 1) : ℕ) : ℤ) ∣ m := by
  constructor
  · intro hm
    suffices ∀ s : ℕ, s ≤ r + 1 → ((p ^ s : ℕ) : ℤ) ∣ m from this (r + 1) le_rfl
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      obtain ⟨q, rfl⟩ := ih (Nat.le_of_succ_le hs)
      have hcast : WittVector.truncate (r + 1) (((p ^ s : ℕ) : ℤ) * q : WittVector p k) = 0 := by
        simpa using hm
      have hcoeff : (((q : WittVector p k) * (p : WittVector p k) ^ s).coeff (0 + s)) = 0 := by
        have h1 := congrArg (fun z : TruncatedWittVector p (r + 1) k => z.coeff ⟨s, hs⟩) hcast
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at h1
        simpa [mul_comm] using h1
      rw [WittVector.mul_pow_charP_coeff_succ] at hcoeff
      have hq0 : (q : k) = 0 := by
        have hbase : (q : WittVector p k).coeff 0 = 0 :=
          (pow_eq_zero_iff (pow_ne_zero s (Fact.out : p.Prime).ne_zero)).mp hcoeff
        have hcc : (q : WittVector p k).coeff 0 = (q : k) := by
          change WittVector.constantCoeff (q : WittVector p k) = (q : k)
          exact map_intCast (WittVector.constantCoeff (p := p)) q
        exact hcc.symm.trans hbase
      have hpq : (p : ℤ) ∣ q := (CharP.intCast_eq_zero_iff k p q).mp hq0
      obtain ⟨t, rfl⟩ := hpq
      exact ⟨t, by push_cast; ring⟩
  · rintro ⟨t, rfl⟩
    push_cast
    rw [witt_p_pow_eq_zero, zero_mul]

/-- The Frobenius-twisted reduction `π'(z) = (π z)^(p^r)` on `TruncatedWittVector p (r + 1) k`. -/
noncomputable def wittRedFrob : TruncatedWittVector p (r + 1) k →+* k :=
  ((frobenius k p) ^ r).comp (wittRed p r k)

theorem wittRedFrob_apply (x : TruncatedWittVector p (r + 1) k) :
    wittRedFrob p r k x = (wittRed p r k x) ^ (p ^ r) := by
  change ((frobenius k p) ^ r) (wittRed p r k x) = (wittRed p r k x) ^ (p ^ r)
  induction r with
  | zero => simp
  | succ s ih =>
    rw [pow_succ']
    change (frobenius k p) (((frobenius k p) ^ s) (wittRed p (s + 1) k x)) = _
    have hpow : ∀ (a : k) (t : ℕ), ((frobenius k p) ^ t) a = a ^ (p ^ t) := fun a t => by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ']
        change frobenius k p (((frobenius k p) ^ t) a) = a ^ (p ^ (t + 1))
        rw [iht, frobenius_def, ← pow_mul, ← pow_succ]
    rw [hpow, frobenius_def, ← pow_mul, ← pow_succ]

theorem wittRedFrob_surjective [PerfectField k] : Function.Surjective (wittRedFrob p r k) := by
  have hbij : Function.Bijective ((frobenius k p) ^ r) := by
    induction r with
    | zero => exact Function.bijective_id
    | succ s ih =>
      rw [pow_succ']
      exact (frobeniusEquiv k p).bijective.comp ih
  exact hbij.surjective.comp (wittRed_surjective p r k)

theorem wittRedFrob_eq_zero_iff [PerfectField k] (x : TruncatedWittVector p (r + 1) k) :
    wittRedFrob p r k x = 0 ↔ ∃ y : TruncatedWittVector p (r + 1) k, x = (p : _) * y := by
  rw [wittRedFrob_apply, pow_eq_zero_iff (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  exact wittRed_eq_zero_iff p r k x

end TruncatedWitt

/-! ### 2. Abstract coefficient reduction and the Cyclic Replacement Rule -/

/-- A reduction `π : O →+* k` from a commutative ring `O` annihilated by `p^{r+1}` to a field `k`
of characteristic `p`, surjective with kernel `p O`. -/
structure PrimePowerReduction (p r : ℕ) (O k : Type u) [CommRing O] [Field k] where
  toRingHom : O →+* k
  surjective : Function.Surjective toRingHom
  ker_eq_p : ∀ x : O, toRingHom x = 0 ↔ ∃ y : O, x = (p : O) * y
  p_pow_eq_zero : (p : O) ^ (r + 1) = 0

/-- The canonical reduction on `TruncatedWittVector p (r + 1) k`. -/
noncomputable def wittReduction (p : ℕ) [Fact p.Prime] (r : ℕ) (k : Type u)
    [Field k] [CharP k p] [PerfectField k] :
    PrimePowerReduction p r (TruncatedWittVector p (r + 1) k) k where
  toRingHom := wittRed p r k
  surjective := wittRed_surjective p r k
  ker_eq_p := wittRed_eq_zero_iff p r k
  p_pow_eq_zero := witt_p_pow_eq_zero p r k

/-- The Frobenius-twisted reduction `π'(z) = (π z)^(p^r)` on `TruncatedWittVector p (r + 1) k`. -/
noncomputable def wittFrobReduction (p : ℕ) [Fact p.Prime] (r : ℕ) (k : Type u)
    [Field k] [CharP k p] [PerfectField k] :
    PrimePowerReduction p r (TruncatedWittVector p (r + 1) k) k where
  toRingHom := wittRedFrob p r k
  surjective := wittRedFrob_surjective p r k
  ker_eq_p := wittRedFrob_eq_zero_iff p r k
  p_pow_eq_zero := witt_p_pow_eq_zero p r k

section CyclicProd

variable {O : Type*} [CommRing O] {d : ℕ}

/-- The cyclic ordered product `M (n - 1) * ⋯ * M 1 * M 0` of a `ZMod n`-indexed family of
matrices, defined via `List.foldl` over `List.finRange n`. -/
def cyclicProd {n : ℕ} (M : ZMod n → Matrix (Fin d) (Fin d) O) : Matrix (Fin d) (Fin d) O :=
  (List.finRange n).foldl (fun acc (i : Fin n) => M (i.val : ZMod n) * acc) 1

private theorem list_foldl_congr {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ b a, a ∈ l → f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem a hx)

private theorem foldl_mul_right {α : Type*} (f : α → Matrix (Fin d) (Fin d) O)
    (l : List α) (A B : Matrix (Fin d) (Fin d) O) :
    l.foldl (fun acc x => f x * acc) (A * B) = l.foldl (fun acc x => f x * acc) A * B := by
  induction l generalizing A with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, ← Matrix.mul_assoc]
    exact ih (f a * A)

private theorem foldl_mul_left_one {α : Type*} (f : α → Matrix (Fin d) (Fin d) O)
    (l : List α) (A : Matrix (Fin d) (Fin d) O) :
    l.foldl (fun acc x => f x * acc) A = l.foldl (fun acc x => f x * acc) 1 * A := by
  simpa using foldl_mul_right f l 1 A

theorem cyclicProd_const {n : ℕ} (A : Matrix (Fin d) (Fin d) O) :
    cyclicProd (n := n) (fun _ => A) = A ^ n := by
  unfold cyclicProd
  suffices ∀ l : List (Fin n), l.foldl (fun acc _ => A * acc) (1 : Matrix (Fin d) (Fin d) O) =
      A ^ l.length by
    simpa [List.length_finRange] using this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Matrix.mul_one, List.length_cons]
    rw [foldl_mul_left_one, ih, pow_succ]

/-- Shifting the index of `cyclicProd` by `1` in `ZMod n` preserves the matrix trace. -/
theorem trace_cyclicProd_shift {n : ℕ} (hn : 0 < n) (M : ZMod n → Matrix (Fin d) (Fin d) O) :
    Matrix.trace (cyclicProd (fun j => M (j + 1))) = Matrix.trace (cyclicProd M) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    unfold cyclicProd
    have h1 : List.finRange (m + 1) = ⟨0, Nat.succ_pos m⟩ :: (List.finRange m).map Fin.succ :=
      List.finRange_succ
    have h2 : List.finRange (m + 1) =
        (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] :=
      List.finRange_succ_last
    have hA : (List.finRange (m + 1)).foldl
        (fun acc (i : Fin (m + 1)) => M ((i.val : ZMod (m + 1)) + 1) * acc) 1 =
        M 0 * (List.finRange m).foldl
          (fun acc (i : Fin m) => M ((i.succ.val : ZMod (m + 1))) * acc) 1 := by
      rw [h2, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have hlast : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ, ZMod.natCast_self]
      rw [hlast]
      congr 1
      apply list_foldl_congr
      intro acc i _
      have hi : ((i.castSucc.val : ZMod (m + 1)) + 1) = (i.succ.val : ZMod (m + 1)) := by
        simp [Fin.val_castSucc, Fin.val_succ]
      rw [hi]
    have hB : (List.finRange (m + 1)).foldl
        (fun acc (i : Fin (m + 1)) => M (i.val : ZMod (m + 1)) * acc) 1 =
        (List.finRange m).foldl
          (fun acc (i : Fin m) => M ((i.succ.val : ZMod (m + 1))) * acc) 1 * M 0 := by
      rw [h1, List.foldl_cons, Nat.cast_zero, Matrix.mul_one, foldl_mul_left_one, List.foldl_map]
    rw [hA, hB, Matrix.trace_mul_comm]

theorem trace_cyclicProd_shift_add {n : ℕ} (hn : 0 < n) (M : ZMod n → Matrix (Fin d) (Fin d) O)
    (a : ℕ) :
    Matrix.trace (cyclicProd (fun j => M (j + (a : ZMod n)))) = Matrix.trace (cyclicProd M) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : (fun j : ZMod n => M (j + ((a + 1 : ℕ) : ZMod n))) =
        fun j => M ((j + 1) + (a : ZMod n)) := by
      funext j; push_cast; ring_nf
    rw [h, trace_cyclicProd_shift hn (fun j => M (j + (a : ZMod n))), ih]

/-- Expanding a cyclic product of sums `B j + E j` over all subsets `S : Finset (ZMod n)` of
marked positions. -/
theorem cyclicProd_add {n : ℕ} [NeZero n]
    (B E : ZMod n → Matrix (Fin d) (Fin d) O) :
    cyclicProd (fun j => B j + E j) =
      ∑ S : Finset (ZMod n), cyclicProd (fun j => if j ∈ S then E j else B j) := by
  unfold cyclicProd
  have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup),
      l.foldl (fun acc (i : Fin n) => (B (i.val : ZMod n) + E (i.val : ZMod n)) * acc) 1 =
      ∑ S ∈ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset.powerset,
        l.foldl (fun acc (i : Fin n) =>
          (if (i.val : ZMod n) ∈ S then E (i.val : ZMod n) else B (i.val : ZMod n)) * acc) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l a ih =>
      intro hl
      have hnd : l.Nodup := (List.nodup_append.mp hl).1
      have ha_not_l : a ∉ l := by
        intro hmem
        exact (List.nodup_append.mp hl).2.2 a hmem a (List.mem_singleton_self a) rfl
      have ha_not_finset : (a.val : ZMod n) ∉ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset := by
        simp only [List.mem_toFinset, List.mem_map]
        rintro ⟨i, hi, hia⟩
        have hval : i = a := by
          apply Fin.ext
          have := congrArg ZMod.val hia
          rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt a.isLt] at this
        exact ha_not_l (hval ▸ hi)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd]
      have hfinset : ((l ++ [a]).map (fun i : Fin n => (i.val : ZMod n))).toFinset =
          insert (a.val : ZMod n) (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset := by
        ext x; simp
      rw [hfinset, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ hEq => by
          have h1 : (a.val : ZMod n) ∉ S₁ := fun hm => ha_not_finset (Finset.mem_powerset.mp hS₁ hm)
          have h2 : (a.val : ZMod n) ∉ S₂ := fun hm => ha_not_finset (Finset.mem_powerset.mp hS₂ hm)
          have := congrArg (fun T => T.erase (a.val : ZMod n)) hEq
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this)]
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro S hS
          have hna : (a.val : ZMod n) ∉ S := fun hm => ha_not_finset (Finset.mem_powerset.mp hS hm)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [hna, ↓reduceIte]
        · apply Finset.sum_congr rfl
          intro S hS
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          congr 1
          apply list_foldl_congr
          intro acc i hi
          have hia : (i.val : ZMod n) ≠ (a.val : ZMod n) := by
            intro hEq
            exact ha_not_finset (hEq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hi))
          simp [hia]
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
        exact ha_not_finset (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self _ _))
  have hfull : ((List.finRange n).map (fun i : Fin n => (i.val : ZMod n))).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
  have h := hgen (List.finRange n) (List.nodup_finRange n)
  rw [hfull, Finset.powerset_univ] at h
  exact h

/-- Scaling marked entries by `c : O` pulls `c ^ S.card` out of `cyclicProd`. -/
theorem cyclicProd_smul_ite {n : ℕ} [NeZero n] (c : O) (S : Finset (ZMod n))
    (B E : ZMod n → Matrix (Fin d) (Fin d) O) :
    cyclicProd (fun j => if j ∈ S then c • E j else B j) =
      (c ^ S.card) • cyclicProd (fun j => if j ∈ S then E j else B j) := by
  unfold cyclicProd
  have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup),
      l.foldl (fun acc (i : Fin n) =>
        (if (i.val : ZMod n) ∈ S then c • E (i.val : ZMod n) else B (i.val : ZMod n)) * acc) 1 =
      (c ^ (S ∩ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset).card) •
        l.foldl (fun acc (i : Fin n) =>
          (if (i.val : ZMod n) ∈ S then E (i.val : ZMod n) else B (i.val : ZMod n)) * acc) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l a ih =>
      intro hl
      have hnd : l.Nodup := (List.nodup_append.mp hl).1
      have ha_not_l : a ∉ l := by
        intro hmem
        exact (List.nodup_append.mp hl).2.2 a hmem a (List.mem_singleton_self a) rfl
      have ha_not_finset : (a.val : ZMod n) ∉ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset := by
        simp only [List.mem_toFinset, List.mem_map]
        rintro ⟨i, hi, hia⟩
        have hval : i = a := by
          apply Fin.ext
          have := congrArg ZMod.val hia
          rwa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt a.isLt] at this
        exact ha_not_l (hval ▸ hi)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd]
      have hfinset : ((l ++ [a]).map (fun i : Fin n => (i.val : ZMod n))).toFinset =
          insert (a.val : ZMod n) (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset := by
        ext x; simp
      rw [hfinset]
      by_cases haS : (a.val : ZMod n) ∈ S
      · simp only [haS, ↓reduceIte]
        have hinter : S ∩ insert (a.val : ZMod n) (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset =
            insert (a.val : ZMod n) (S ∩ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset) := by
          ext x; simp [haS]
        rw [hinter, Finset.card_insert_of_notMem (fun hm => ha_not_finset (Finset.mem_inter.mp hm).2),
          pow_succ', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      · simp only [haS, ↓reduceIte]
        have hinter : S ∩ insert (a.val : ZMod n) (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset =
            S ∩ (l.map (fun i : Fin n => (i.val : ZMod n))).toFinset := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hx⟩
            · exact absurd hxS haS
            · exact ⟨hxS, hx⟩
          · rintro ⟨hxS, hx⟩
            exact ⟨hxS, Or.inr hx⟩
        rw [hinter, Matrix.mul_smul]
  have hfull : ((List.finRange n).map (fun i : Fin n => (i.val : ZMod n))).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
  have h := hgen (List.finRange n) (List.nodup_finRange n)
  rw [hfull, Finset.inter_univ] at h
  exact h

end CyclicProd

section CyclicReplacement

private theorem pow_ge_succ_of_two_le {p : ℕ} (hp : 2 ≤ p) (v : ℕ) : v + 1 ≤ p ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    calc v + 1 + 1 ≤ 2 * (v + 1) := by omega
      _ ≤ p * (p ^ v) := Nat.mul_le_mul hp ih
      _ = p ^ (v + 1) := by rw [pow_succ']

/-- **The Cyclic Replacement Rule.**
Let `red : PrimePowerReduction p r O k` with `p` prime and `n = p^r`. Let `Θ` be a
finite type with a permutation `σ : Θ ≃ Θ` satisfying `σ^[n] = id`, and let `B, B'` be two
shift-equivariant families of `d × d` matrices over `O` with the same reduction under `red`.
Then the sums of traces of their cyclic `n`-fold products coincide in `O`. -/
theorem cyclic_replacement {p r d : ℕ} [Fact p.Prime] {O k : Type u} [CommRing O] [Field k]
    (red : PrimePowerReduction p r O k)
    {Θ : Type*} [Fintype Θ] (σ : Θ ≃ Θ) (hσ : ∀ θ : Θ, σ^[p ^ r] θ = θ)
    (B B' : ZMod (p ^ r) → Θ → Matrix (Fin d) (Fin d) O)
    (hB : ∀ j θ, B j (σ θ) = B (j + 1) θ)
    (hB' : ∀ j θ, B' j (σ θ) = B' (j + 1) θ)
    (hcong : ∀ j θ a b, red.toRingHom (B j θ a b) = red.toRingHom (B' j θ a b)) :
    ∑ θ : Θ, Matrix.trace (cyclicProd (fun j => B' j θ)) =
      ∑ θ : Θ, Matrix.trace (cyclicProd (fun j => B j θ)) := by
  classical
  let n := p ^ r
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := pow_pos hp.pos r
  have : NeZero n := ⟨hn_pos.ne'⟩
  let divP : O → O := fun x =>
    if hx : red.toRingHom x = 0 then ((red.ker_eq_p x).mp hx).choose else 0
  have hdivP : ∀ x : O, red.toRingHom x = 0 → (p : O) * divP x = x := by
    intro x hx
    simp only [divP, hx, ↓reduceDIte]
    exact ((red.ker_eq_p x).mp hx).choose_spec.symm
  let E : ZMod n → Θ → Matrix (Fin d) (Fin d) O :=
    fun j θ => Matrix.of fun a b => divP (B' j θ a b - B j θ a b)
  have hE_eq : ∀ j θ, B' j θ = B j θ + (p : O) • E j θ := by
    intro j θ
    ext a b
    have h0 : red.toRingHom (B' j θ a b - B j θ a b) = 0 := by
      rw [map_sub, hcong j θ a b, sub_self]
    change B' j θ a b = B j θ a b + (p : O) * divP (B' j θ a b - B j θ a b)
    rw [hdivP _ h0, add_sub_cancel]
  have hE_shift : ∀ j θ, E j (σ θ) = E (j + 1) θ := by
    intro j θ
    ext a b
    change divP (B' j (σ θ) a b - B j (σ θ) a b) = divP (B' (j + 1) θ a b - B (j + 1) θ a b)
    rw [hB j θ, hB' j θ]
  have hexp : ∀ θ : Θ,
      Matrix.trace (cyclicProd (fun j => B' j θ)) - Matrix.trace (cyclicProd (fun j => B j θ)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (ZMod n))).filter Finset.Nonempty,
        (p : O) ^ S.card * Matrix.trace (cyclicProd (fun j => if j ∈ S then E j θ else B j θ)) := by
    intro θ
    have h1 : (fun j => B' j θ) = fun j => B j θ + (p : O) • E j θ := funext fun j => hE_eq j θ
    rw [h1, cyclicProd_add, Matrix.trace_sum]
    have hsplit : (Finset.univ : Finset (Finset (ZMod n))) =
        insert ∅ ((Finset.univ : Finset (Finset (ZMod n))).filter Finset.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        ← Finset.ne_empty_iff_nonempty, true_iff]
      exact em (S = ∅)
    conv_lhs => rw [hsplit, Finset.sum_insert (by simp)]
    have hempty : (fun j : ZMod n => if j ∈ (∅ : Finset (ZMod n)) then (p : O) • E j θ else B j θ) =
        fun j => B j θ := by funext j; simp
    rw [hempty, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro S _
    rw [cyclicProd_smul_ite, Matrix.trace_smul, smul_eq_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [hexp]
  let X := Θ × { S : Finset (ZMod n) // S.Nonempty }
  let shiftSet (a : ZMod n) (S : Finset (ZMod n)) : Finset (ZMod n) :=
    S.image (fun j => j - a)
  have hshift_card : ∀ a S, (shiftSet a S).card = S.card := fun a S =>
    Finset.card_image_of_injective S (sub_left_injective)
  have hshift_mem : ∀ a S j, j ∈ shiftSet a S ↔ j + a ∈ S := by
    intro a S j
    simp only [shiftSet, Finset.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨j + a, h, by simp⟩⟩
  have hσ_add : ∀ (a b : ℕ) (θ : Θ), σ^[a + b] θ = σ^[a] (σ^[b] θ) :=
    fun a b θ => Function.iterate_add_apply σ a b θ
  have hσ_mod : ∀ (m : ℕ) (θ : Θ), σ^[m % n] θ = σ^[m] θ := by
    intro m θ
    have hdiv : ∀ q : ℕ, σ^[n * q] θ = θ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, add_comm, hσ_add, hσ, ih]
    conv_rhs => rw [← Nat.mod_add_div m n, hσ_add, hdiv]
  let act (g : Multiplicative (ZMod n)) (x : X) : X :=
    (σ^[(Multiplicative.toAdd g).val] x.1,
      ⟨shiftSet (Multiplicative.toAdd g) x.2.1, x.2.2.image _⟩)
  let _ : MulAction (Multiplicative (ZMod n)) X :=
    { smul := act
      one_smul := fun ⟨θ, S, hS⟩ => by
        apply Prod.ext
        · change σ^[(0 : ZMod n).val] θ = θ
          simp
        · apply Subtype.ext
          change shiftSet (0 : ZMod n) S = S
          ext j
          simp [hshift_mem]
      mul_smul := fun g₁ g₂ ⟨θ, S, hS⟩ => by
        apply Prod.ext
        · change σ^[((Multiplicative.toAdd g₁) + (Multiplicative.toAdd g₂)).val] θ =
            σ^[(Multiplicative.toAdd g₁).val] (σ^[(Multiplicative.toAdd g₂).val] θ)
          rw [ZMod.val_add, hσ_mod, hσ_add]
        · apply Subtype.ext
          change shiftSet (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) S =
            shiftSet (Multiplicative.toAdd g₁) (shiftSet (Multiplicative.toAdd g₂) S)
          ext j
          simp [hshift_mem, add_assoc] }
  let F : X → O := fun x =>
    (p : O) ^ x.2.1.card *
      Matrix.trace (cyclicProd (fun j => if j ∈ x.2.1 then E j x.1 else B j x.1))
  have hsum_eq : (∑ θ : Θ, ∑ S ∈ (Finset.univ : Finset (Finset (ZMod n))).filter Finset.Nonempty,
      (p : O) ^ S.card * Matrix.trace (cyclicProd (fun j => if j ∈ S then E j θ else B j θ))) =
      ∑ x : X, F x := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro θ _
    exact Finset.sum_subtype (p := fun S : Finset (ZMod n) => S.Nonempty)
      (Finset.univ.filter Finset.Nonempty) (fun S => by simp)
      (fun S => (p : O) ^ S.card *
        Matrix.trace (cyclicProd (fun j => if j ∈ S then E j θ else B j θ)))
  rw [hsum_eq]
  have hF_inv : ∀ (g : Multiplicative (ZMod n)) (x : X), F (g • x) = F x := by
    intro g ⟨θ, S, hS⟩
    have hBE : ∀ (a : ℕ) (j : ZMod n),
        B j (σ^[a] θ) = B (j + (a : ZMod n)) θ ∧ E j (σ^[a] θ) = E (j + (a : ZMod n)) θ := by
      intro a
      induction a with
      | zero => intro j; simp
      | succ a ih =>
        intro j
        rw [Function.iterate_succ_apply', hB, hE_shift]
        obtain ⟨hb, he⟩ := ih (j + 1)
        refine ⟨?_, ?_⟩
        · rw [hb]; congr 1; push_cast; ring
        · rw [he]; congr 1; push_cast; ring
    have hcard : (shiftSet (Multiplicative.toAdd g) S).card = S.card := hshift_card _ S
    change (p : O) ^ (shiftSet (Multiplicative.toAdd g) S).card *
      Matrix.trace (cyclicProd (fun j =>
        if j ∈ shiftSet (Multiplicative.toAdd g) S then E j (σ^[(Multiplicative.toAdd g).val] θ)
        else B j (σ^[(Multiplicative.toAdd g).val] θ))) =
      (p : O) ^ S.card * Matrix.trace (cyclicProd (fun j => if j ∈ S then E j θ else B j θ))
    rw [hcard]
    congr 1
    have hfun : (fun j : ZMod n =>
        if j ∈ shiftSet (Multiplicative.toAdd g) S then E j (σ^[(Multiplicative.toAdd g).val] θ)
        else B j (σ^[(Multiplicative.toAdd g).val] θ)) =
      fun j : ZMod n =>
        (fun i => if i ∈ S then E i θ else B i θ) (j + ((Multiplicative.toAdd g).val : ZMod n)) := by
      funext j
      have ⟨hb, he⟩ := hBE (Multiplicative.toAdd g).val j
      rw [ZMod.natCast_zmod_val] at hb he
      simp only [hshift_mem, ZMod.natCast_zmod_val, hb, he]
    rw [hfun]
    exact trace_cyclicProd_shift_add hn_pos (fun i => if i ∈ S then E i θ else B i θ)
      (Multiplicative.toAdd g).val
  let G := Multiplicative (ZMod n)
  let s := MulAction.orbitRel G X
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk s) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_eq_zero
  intro q _
  induction q using Quotient.inductionOn with
  | h x₀ =>
    have hconst : ∀ x ∈ Finset.univ.filter (fun y : X => Quotient.mk s y = Quotient.mk s x₀),
        F x = F x₀ := by
      intro x hx
      have hrel : s.r x x₀ := Quotient.exact (Finset.mem_filter.mp hx).2
      obtain ⟨g, rfl⟩ := hrel
      exact hF_inv g x₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber : (Finset.univ.filter (fun y : X => Quotient.mk s y = Quotient.mk s x₀)).card =
        Fintype.card (MulAction.orbit G x₀) := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      refine Equiv.subtypeEquivRight fun y => ?_
      change Quotient.mk s y = Quotient.mk s x₀ ↔ s.r y x₀
      exact Quotient.eq (r := s)
    rw [hcard_fiber]
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
    have hcardG : Fintype.card G = p ^ r :=
      (Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod (p ^ r))).trans (ZMod.card (p ^ r))
    rw [hcardG] at horb
    have hstab_dvd : Fintype.card (MulAction.stabilizer G x₀) ∣ p ^ r :=
      ⟨Fintype.card (MulAction.orbit G x₀), by linarith⟩
    obtain ⟨v, hv_le, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hstab_dvd
    have horb_eq : Fintype.card (MulAction.orbit G x₀) = p ^ (r - v) := by
      rw [hv_eq] at horb
      have h1 : Fintype.card (MulAction.orbit G x₀) * p ^ v = p ^ (r - v) * p ^ v := by
        rw [horb, ← pow_add, Nat.sub_add_cancel hv_le]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos v) h1
    have hstab_dvd_l : p ^ v ∣ x₀.2.1.card := by
      let H := MulAction.stabilizer G x₀
      let _ : MulAction H x₀.2.1 :=
        { smul := fun g j => ⟨j.1 - Multiplicative.toAdd g.1, by
            have hfix : g.1 • x₀ = x₀ := g.2
            have hSfix : shiftSet (Multiplicative.toAdd g.1) x₀.2.1 = x₀.2.1 :=
              congrArg (fun z : X => z.2.1) hfix
            have hmem : j.1 - Multiplicative.toAdd g.1 ∈ shiftSet (Multiplicative.toAdd g.1) x₀.2.1 :=
              Finset.mem_image_of_mem _ j.2
            rwa [hSfix] at hmem⟩
          one_smul := fun j => by apply Subtype.ext; change j.1 - 0 = j.1; simp
          mul_smul := fun g₁ g₂ j => by
            apply Subtype.ext
            change j.1 - (Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1) =
              (j.1 - Multiplicative.toAdd g₂.1) - Multiplicative.toAdd g₁.1
            ring }
      have hfree : ∀ (g : H) (j : x₀.2.1), g • j = j → g = 1 := by
        intro g j hgj
        have h1 : j.1 - Multiplicative.toAdd g.1 = j.1 := congrArg Subtype.val hgj
        have h2 : Multiplicative.toAdd g.1 = 0 := sub_eq_self.mp h1
        apply Subtype.ext
        exact Multiplicative.toAdd.injective h2
      have hcard_orb : ∀ j : x₀.2.1, Fintype.card (MulAction.orbit H j) = Fintype.card H := by
        intro j
        have ho := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H j
        have hs1 : Fintype.card (MulAction.stabilizer H j) = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨⟨1, one_smul H j⟩, fun ⟨g, hg⟩ => Subtype.ext (hfree g j hg)⟩
        rw [hs1, mul_one] at ho
        exact ho
      let sH := MulAction.orbitRel H x₀.2.1
      have hpart : Fintype.card x₀.2.1 =
          ∑ q : Quotient sH, Fintype.card { j : x₀.2.1 // Quotient.mk sH j = q } := by
        rw [← Fintype.card_sigma]
        apply Fintype.card_congr
        exact
          { toFun := fun j => ⟨Quotient.mk sH j, ⟨j, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨q, ⟨j, hj⟩⟩ => by subst hj; rfl }
      have hsum_orbs :
          (∑ q : Quotient sH, Fintype.card { j : x₀.2.1 // Quotient.mk sH j = q }) =
          Fintype.card (Quotient sH) * Fintype.card H := by
        calc _ = ∑ q : Quotient sH, Fintype.card H := by
              apply Finset.sum_congr rfl
              intro q _
              induction q using Quotient.inductionOn with
              | h j =>
                rw [← hcard_orb j]
                apply Fintype.card_congr
                refine Equiv.subtypeEquivRight fun y => ?_
                change Quotient.mk sH y = Quotient.mk sH j ↔ sH.r y j
                exact Quotient.eq (r := sH)
          _ = _ := by simp
      rw [← hv_eq, ← Fintype.card_coe, hpart, hsum_orbs]
      exact dvd_mul_left _ _
    have hl_pos : 0 < x₀.2.1.card := x₀.2.2.card_pos
    have hpv_le_l : p ^ v ≤ x₀.2.1.card := Nat.le_of_dvd hl_pos hstab_dvd_l
    have hv1_le_l : v + 1 ≤ x₀.2.1.card := le_trans (pow_ge_succ_of_two_le hp.two_le v) hpv_le_l
    have hexp_ge : r + 1 ≤ (r - v) + x₀.2.1.card := by omega
    dsimp only [F]
    rw [horb_eq, ← mul_assoc, Nat.cast_pow, ← pow_add]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hexp_ge
    rw [ht, pow_add, red.p_pow_eq_zero, zero_mul, zero_mul]

end CyclicReplacement

/-! ### 3. Lift-independent powered trace `poweredTrace` -/

section PoweredTrace

variable {p r : ℕ} [Fact p.Prime] {O k : Type u} [CommRing O] [Field k]
variable (red : PrimePowerReduction p r O k)

/-- Rectangular matrix lift along a surjective reduction `red : O →+* k`. -/
noncomputable def liftMatrix {ι κ : Type*} (M : Matrix ι κ k) : Matrix ι κ O :=
  fun i j => (red.surjective (M i j)).choose

omit [Fact p.Prime] in
theorem map_liftMatrix {ι κ : Type*} (M : Matrix ι κ k) :
    (liftMatrix red M).map red.toRingHom = M := by
  ext i j
  exact (red.surjective (M i j)).choose_spec

omit [Fact p.Prime] in
private theorem matrix_map_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ O) (B : Matrix κ μ O) :
    (A * B).map red.toRingHom = A.map red.toRingHom * B.map red.toRingHom := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Independence of `Matrix.trace (Â ^ (p ^ r))` from the choice of matrix lift `Â`. -/
theorem trace_pow_eq_of_mapMatrix_eq {d : ℕ}
    (A₁ A₂ : Matrix (Fin d) (Fin d) O)
    (h : A₁.map red.toRingHom = A₂.map red.toRingHom) :
    Matrix.trace (A₁ ^ (p ^ r)) = Matrix.trace (A₂ ^ (p ^ r)) := by
  have hc := cyclic_replacement red (Equiv.refl Unit) (fun _ => rfl)
    (fun _ _ => A₂) (fun _ _ => A₁) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ a b => (congrFun (congrFun h a) b).symm)
  simpa [cyclicProd_const] using hc

/-- Rectangular cyclicity of lifted `p^r`-th power traces: `tr((Â B̂)^(p^r)) = tr((B̂ Â)^(p^r))`. -/
theorem trace_pow_mul_comm {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) O) (B : Matrix (Fin d₂) (Fin d₁) O) :
    Matrix.trace ((A * B) ^ (p ^ r)) = Matrix.trace ((B * A) ^ (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p ^ r := pow_pos hp.pos r
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : ∀ t : ℕ, (A * B) ^ (t + 1) = A * (B * (A * B) ^ t) := fun t => by
    rw [pow_succ', Matrix.mul_assoc]
  have h2 : ∀ t : ℕ, (B * A) ^ (t + 1) = (B * (A * B) ^ t) * A := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [hm, h1 m, h2 m, Matrix.trace_mul_comm]

/-- Lift-independent `p^r`-th powered trace `t_n^π(f) ∈ O` of a `k`-linear endomorphism
`f : V →ₗ[k] V` of a finite-dimensional `k`-vector space `V`. -/
noncomputable def poweredTrace {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] V) : O :=
  let b := Module.finBasis k V
  Matrix.trace ((liftMatrix red (LinearMap.toMatrix b b f)) ^ (p ^ r))

/-- Evaluating `poweredTrace` using ANY `Fin d`-basis `b` and ANY lift `Â` of `toMatrix b b f`. -/
theorem poweredTrace_eq_trace_pow {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V) (f : V →ₗ[k] V)
    (A : Matrix (Fin d) (Fin d) O)
    (hA : A.map red.toRingHom = LinearMap.toMatrix b b f) :
    poweredTrace red f = Matrix.trace (A ^ (p ^ r)) := by
  let b₀ := Module.finBasis k V
  let P := b₀.toMatrix b
  let Q := b.toMatrix b₀
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b₀
  have hconj : LinearMap.toMatrix b₀ b₀ f = P * LinearMap.toMatrix b b f * Q := by
    have hP : P = LinearMap.toMatrix b b₀ LinearMap.id := by
      ext i j; simp [P, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    have hQ : Q = LinearMap.toMatrix b₀ b LinearMap.id := by
      ext i j; simp [Q, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rw [hP, hQ, ← LinearMap.toMatrix_comp b b b₀, ← LinearMap.toMatrix_comp b₀ b b₀]
    simp
  let P' := liftMatrix red P
  let Q' := liftMatrix red Q
  have h1 : (P' * A * Q').map red.toRingHom =
      (liftMatrix red (LinearMap.toMatrix b₀ b₀ f)).map red.toRingHom := by
    rw [map_liftMatrix, matrix_map_mul, matrix_map_mul, map_liftMatrix, map_liftMatrix, hA, hconj]
  have h2 : Matrix.trace ((liftMatrix red (LinearMap.toMatrix b₀ b₀ f)) ^ (p ^ r)) =
      Matrix.trace ((P' * A * Q') ^ (p ^ r)) :=
    (trace_pow_eq_of_mapMatrix_eq red _ _ h1).symm
  have h3 : Matrix.trace ((P' * A * Q') ^ (p ^ r)) = Matrix.trace ((Q' * (P' * A)) ^ (p ^ r)) :=
    trace_pow_mul_comm (P' * A) Q'
  have h4 : (Q' * (P' * A)).map red.toRingHom = A.map red.toRingHom := by
    rw [matrix_map_mul, matrix_map_mul, map_liftMatrix, map_liftMatrix, ← Matrix.mul_assoc, hQP,
      Matrix.one_mul]
  exact h2.trans (h3.trans (trace_pow_eq_of_mapMatrix_eq red _ _ h4))

/-- Rectangular cyclicity of `poweredTrace`: `t_n(g ∘ f) = t_n(f ∘ g)`. -/
theorem poweredTrace_comp_comm {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f : V →ₗ[k] W) (g : W →ₗ[k] V) :
    poweredTrace red (g.comp f) = poweredTrace red (f.comp g) := by
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let A := liftMatrix red (LinearMap.toMatrix bW bV g)
  let B := liftMatrix red (LinearMap.toMatrix bV bW f)
  have hAB : (A * B).map red.toRingHom = LinearMap.toMatrix bV bV (g.comp f) := by
    rw [matrix_map_mul, map_liftMatrix, map_liftMatrix, LinearMap.toMatrix_comp bV bW bV]
  have hBA : (B * A).map red.toRingHom = LinearMap.toMatrix bW bW (f.comp g) := by
    rw [matrix_map_mul, map_liftMatrix, map_liftMatrix, LinearMap.toMatrix_comp bW bV bW]
  rw [poweredTrace_eq_trace_pow red bV (g.comp f) (A * B) hAB,
    poweredTrace_eq_trace_pow red bW (f.comp g) (B * A) hBA]
  exact trace_pow_mul_comm A B

/-- Conjugation invariance of `poweredTrace` along any linear equivalence. -/
theorem poweredTrace_conj {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (e : V ≃ₗ[k] W) (f : V →ₗ[k] V) :
    poweredTrace red ((e.toLinearMap.comp f).comp e.symm.toLinearMap) = poweredTrace red f := by
  rw [poweredTrace_comp_comm, ← LinearMap.comp_assoc]
  have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    ext x; simp
  rw [h, LinearMap.id_comp]

/-- Transpose invariance of `poweredTrace`: `t_n(f*) = t_n(f)`. -/
theorem poweredTrace_dualMap {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] V) :
    poweredTrace red f.dualMap = poweredTrace red f := by
  let b := Module.finBasis k V
  let b' := b.dualBasis
  let A := liftMatrix red (LinearMap.toMatrix b b f)
  have hT : A.transpose.map red.toRingHom = LinearMap.toMatrix b' b' f.dualMap := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply]
    have hentry := congrFun (congrFun (map_liftMatrix red (LinearMap.toMatrix b b f)) j) i
    simp only [Matrix.map_apply] at hentry
    rw [hentry, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b', Module.Basis.dualBasis_repr, LinearMap.dualMap_apply]
  rw [poweredTrace_eq_trace_pow red b' f.dualMap A.transpose hT,
    poweredTrace_eq_trace_pow red b f A (map_liftMatrix red _)]
  rw [← Matrix.transpose_pow, Matrix.trace_transpose]

/-- Additivity of `poweredTrace` on an invariant subspace `W ≤ V` and its quotient `V ⧸ W`. -/
theorem poweredTrace_invariant_subspace {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] V) (W : Submodule k V) (hW : ∀ x ∈ W, f x ∈ W) :
    poweredTrace red f =
      poweredTrace red (f.restrict hW) +
      poweredTrace red (W.mapQ W f (fun x hx => by
        exact Submodule.mem_comap.mpr (hW x hx))) := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let e : (W × W') ≃ₗ[k] V := Submodule.prodEquivOfIsCompl W W' hW'
  have he_apply : ∀ (w : W) (w' : W'), e (w, w') = (w : V) + (w' : V) := fun _ _ => rfl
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
          refine ⟨⟨w', hw'⟩, ?_⟩
          simp [hw]⟩
  let b1 := Module.finBasis k W
  let b2 := Module.finBasis k W'
  let d1 := Module.finrank k W
  let d2 := Module.finrank k W'
  let eSum : Fin d1 ⊕ Fin d2 ≃ Fin (d1 + d2) := finSumFinEquiv
  let b : Module.Basis (Fin (d1 + d2)) k V :=
    ((b1.prod b2).map e).reindex eSum
  have hb_inl : ∀ j1 : Fin d1, b (eSum (Sum.inl j1)) = (b1 j1 : V) := fun j1 => by
    simp [b, he_apply]
  have hb_inr : ∀ j2 : Fin d2, b (eSum (Sum.inr j2)) = (b2 j2 : V) := fun j2 => by
    simp [b, he_apply]
  have hbrepr_inl : ∀ (v : V) (i1 : Fin d1), b.repr v (eSum (Sum.inl i1)) = b1.repr (e.symm v).1 i1 := by
    intro v i1
    simp [b, Module.Basis.map_repr]
  have hbrepr_inr : ∀ (v : V) (i2 : Fin d2), b.repr v (eSum (Sum.inr i2)) = b2.repr (e.symm v).2 i2 := by
    intro v i2
    simp [b, Module.Basis.map_repr]
  let f1 := f.restrict hW
  let fQ := W.mapQ W f (fun x hx => Submodule.mem_comap.mpr (hW x hx))
  let f2 : W' →ₗ[k] W' := (eQ.symm.toLinearMap.comp fQ).comp eQ.toLinearMap
  have hfQ : poweredTrace red fQ = poweredTrace red f2 := by
    have h := poweredTrace_conj red eQ.symm fQ
    simpa [f2] using h.symm
  rw [hfQ]
  let A1 := liftMatrix red (LinearMap.toMatrix b1 b1 f1)
  let A2 := liftMatrix red (LinearMap.toMatrix b2 b2 f2)
  let f12 : W' →ₗ[k] W := (LinearMap.fst k W W').comp (e.symm.toLinearMap.comp (f.comp W'.subtype))
  let A12 := liftMatrix red (LinearMap.toMatrix b2 b1 f12)
  let M : Matrix (Fin d1 ⊕ Fin d2) (Fin d1 ⊕ Fin d2) O := Matrix.fromBlocks A1 A12 0 A2
  let M' : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) O := Matrix.reindex eSum eSum M
  have hM' : M'.map red.toRingHom = LinearMap.toMatrix b b f := by
    ext i j
    obtain ⟨i', rfl⟩ := eSum.surjective i
    obtain ⟨j', rfl⟩ := eSum.surjective j
    simp only [M', Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [LinearMap.toMatrix_apply]
    cases i' with
    | inl i1 =>
      rw [hbrepr_inl]
      cases j' with
      | inl j1 =>
        rw [hb_inl]
        have hrepr : e.symm (f (b1 j1 : V)) = (f1 (b1 j1), 0) := by
          apply e.injective
          rw [e.apply_symm_apply, he_apply]
          simp [f1]
        have hA1 := congrFun (congrFun (map_liftMatrix red (LinearMap.toMatrix b1 b1 f1)) i1) j1
        simp only [Matrix.map_apply] at hA1
        change red.toRingHom (A1 i1 j1) = b1.repr (e.symm (f (b1 j1 : V))).1 i1
        rw [hrepr]
        simpa [A1, LinearMap.toMatrix_apply] using hA1
      | inr j2 =>
        rw [hb_inr]
        have hA12 := congrFun (congrFun (map_liftMatrix red (LinearMap.toMatrix b2 b1 f12)) i1) j2
        simp only [Matrix.map_apply] at hA12
        change red.toRingHom (A12 i1 j2) = b1.repr (e.symm (f (b2 j2 : V))).1 i1
        simpa [A12, f12, LinearMap.toMatrix_apply] using hA12
    | inr i2 =>
      rw [hbrepr_inr]
      cases j' with
      | inl j1 =>
        rw [hb_inl]
        have hrepr : e.symm (f (b1 j1 : V)) = (f1 (b1 j1), 0) := by
          apply e.injective
          rw [e.apply_symm_apply, he_apply]
          simp [f1]
        simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, hrepr,
          Finsupp.coe_zero, Pi.zero_apply]
      | inr j2 =>
        rw [hb_inr]
        have hA2 := congrFun (congrFun (map_liftMatrix red (LinearMap.toMatrix b2 b2 f2)) i2) j2
        simp only [Matrix.map_apply] at hA2
        have hsnd : (e.symm (f (b2 j2 : V))).2 = f2 (b2 j2) := by
          apply eQ.injective
          have hcomp : eQ (e.symm (f (b2 j2 : V))).2 = W.mkQ (f (b2 j2 : V)) := by
            have hv := e.apply_symm_apply (f (b2 j2 : V))
            have hmk : W.mkQ (e (e.symm (f (b2 j2 : V)))) = W.mkQ (f (b2 j2 : V)) :=
              congrArg W.mkQ hv
            rw [he_apply, map_add, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero W).mpr (e.symm (f (b2 j2 : V))).1.2, zero_add] at hmk
            exact hmk
          rw [hcomp]
          change W.mkQ (f (b2 j2 : V)) = eQ (eQ.symm (fQ (eQ (b2 j2))))
          rw [eQ.apply_symm_apply]
          rfl
        change red.toRingHom (A2 i2 j2) = b2.repr (e.symm (f (b2 j2 : V))).2 i2
        rw [hsnd]
        simpa [A2, LinearMap.toMatrix_apply] using hA2
  rw [poweredTrace_eq_trace_pow red b f M' hM',
    poweredTrace_eq_trace_pow red b1 f1 A1 (map_liftMatrix red _),
    poweredTrace_eq_trace_pow red b2 f2 A2 (map_liftMatrix red _)]
  have hpow_reindex : M' ^ (p ^ r) = Matrix.reindex eSum eSum (M ^ (p ^ r)) := by
    exact (map_pow (Matrix.reindexAlgEquiv O O eSum) M (p ^ r)).symm
  have htrace_reindex : Matrix.trace (Matrix.reindex eSum eSum (M ^ (p ^ r))) =
      Matrix.trace (M ^ (p ^ r)) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eSum.symm _ _ fun _ => rfl
  rw [hpow_reindex, htrace_reindex]
  have hblock_pow : ∀ m : ℕ, ∃ C : Matrix (Fin d1) (Fin d2) O,
      M ^ m = Matrix.fromBlocks (A1 ^ m) C 0 (A2 ^ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      simp [Matrix.fromBlocks_one]
    | succ m ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨A1 ^ m * A12 + C * A2, ?_⟩
      rw [pow_succ, hC]
      simp [M, Matrix.fromBlocks_multiply, pow_succ]
  obtain ⟨C, hC⟩ := hblock_pow (p ^ r)
  rw [hC, Matrix.trace_fromBlocks]

/-- For a unipotent operator `U` with `(U - 1)^(p^r) = 0` (e.g. `U^(p^r) = 1` in char `p`),
`poweredTrace red U = (finrank k V : O)`. -/
theorem poweredTrace_eq_finrank_of_sub_id_pow_eq_zero {V : Type w} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (U : V →ₗ[k] V) (hU : (U - LinearMap.id) ^ (p ^ r) = 0) :
    poweredTrace red U = (Module.finrank k V : O) := by
  suffices ∀ m : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V],
      Module.finrank k V = m → ∀ (U : V →ₗ[k] V), (U - LinearMap.id) ^ (p ^ r) = 0 →
      poweredTrace red U = (m : O) by
    exact this (Module.finrank k V) V rfl U hU
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hdim U hU
    by_cases hm : m = 0
    · subst hm
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      let b := Module.finBasisOfFinrankEq k V hdim
      rw [poweredTrace_eq_trace_pow red b U 0 (by ext i; exact Fin.elim0 i)]
      have hp : p.Prime := Fact.out
      rw [zero_pow (pow_ne_zero r hp.ne_zero), Matrix.trace_zero]
      simp
    · let N := U - LinearMap.id
      let W := LinearMap.ker N
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hN_inj : Function.Injective N := LinearMap.ker_eq_bot.mp hbot
        have hpow_inj : Function.Injective (N ^ (p ^ r)) := by
          have : ∀ t : ℕ, Function.Injective (N ^ t) := fun t => by
            induction t with
            | zero => exact Function.injective_id
            | succ t iht => rw [pow_succ]; exact iht.comp hN_inj
          exact this (p ^ r)
        have hsub : Subsingleton V := ⟨fun x y => hpow_inj (by rw [hU]; rfl)⟩
        exact hm (hdim.symm.trans Module.finrank_zero_of_subsingleton)
      have hW_inv : ∀ x ∈ W, U x ∈ W := by
        intro x hx
        have hUx : U x = x := sub_eq_zero.mp hx
        simpa [hUx] using hx
      rw [poweredTrace_invariant_subspace red U W hW_inv]
      have hU_W : U.restrict hW_inv = LinearMap.id := by
        ext ⟨x, hx⟩
        exact sub_eq_zero.mp hx
      have htrW : poweredTrace red (U.restrict hW_inv) = (Module.finrank k W : O) := by
        rw [hU_W]
        let bW := Module.finBasis k W
        rw [poweredTrace_eq_trace_pow red bW LinearMap.id 1 (by simp)]
        rw [one_pow, Matrix.trace_one, Fintype.card_fin]
      let UQ := W.mapQ W U (fun x hx => Submodule.mem_comap.mpr (hW_inv x hx))
      have hUQ : (UQ - LinearMap.id) ^ (p ^ r) = 0 := by
        have hcomm : ∀ t : ℕ, ((UQ - LinearMap.id) ^ t).comp W.mkQ = W.mkQ.comp (N ^ t) := by
          intro t
          induction t with
          | zero => ext x; rfl
          | succ t iht =>
            rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
              LinearMap.comp_assoc, iht, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
            congr 1
        ext v
        have h := LinearMap.congr_fun (hcomm (p ^ r)) v
        simpa [N, hU] using h
      have hW_pos : 0 < Module.finrank k W := by
        obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
        have : Nontrivial W := ⟨⟨⟨w, hw⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos (R := k)
      have hsum_dim : Module.finrank k (V ⧸ W) + Module.finrank k W = m := by
        rw [← hdim]
        exact Submodule.finrank_quotient_add_finrank W
      have hQ_lt : Module.finrank k (V ⧸ W) < m := by omega
      have htrQ := ih (Module.finrank k (V ⧸ W)) hQ_lt (V ⧸ W) rfl UQ hUQ
      rw [htrW, htrQ, ← Nat.cast_add, add_comm, hsum_dim]

/-- Over an algebraically closed field `k` of characteristic `p`, if `D : V →ₗ[k] V` satisfies
`D ^ (p^r + 1) = 1`, then the powered trace of `D` under `wittReduction` equals the powered trace
of `D ^ (p^r)` under the Frobenius-twisted reduction `wittFrobReduction`. -/
theorem poweredTrace_eq_frob_inv_of_pow_succ_eq_one [CharP k p] [IsAlgClosed k]
    {V : Type w} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (D : V →ₗ[k] V) (hD : D ^ (p ^ r + 1) = 1) :
    poweredTrace (wittReduction p r k) D =
      poweredTrace (wittFrobReduction p r k) (D ^ (p ^ r)) := by
  by_cases hr : r = 0
  · subst hr
    have hred : wittFrobReduction p 0 k = wittReduction p 0 k := by
      have hhom : wittRedFrob p 0 k = wittRed p 0 k := by
        ext x
        simp [wittRedFrob_apply]
      unfold wittFrobReduction wittReduction
      congr 1
    simp [hred]
  have hn1_ne : ((p ^ r + 1 : ℕ) : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ p ^ r + 1 := (CharP.cast_eq_zero_iff k p (p ^ r + 1)).mp h0
    have hp : p.Prime := Fact.out
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p hr)).mp hdvd
    exact hp.not_dvd_one h1
  suffices hdiag : ∃ (d : ℕ) (b : Module.Basis (Fin d) k V) (ev : Fin d → k),
      (∀ i, D (b i) = ev i • b i) ∧ (∀ i, (ev i) ^ (p ^ r + 1) = 1) by
    obtain ⟨d, b, ev, hDb, hev⟩ := hdiag
    let ζ : Fin d → TruncatedWittVector p (r + 1) k :=
      fun i => ((wittReduction p r k).surjective (ev i)).choose
    have hζ : ∀ i, wittRed p r k (ζ i) = ev i :=
      fun i => ((wittReduction p r k).surjective (ev i)).choose_spec
    let M : Matrix (Fin d) (Fin d) (TruncatedWittVector p (r + 1) k) := Matrix.diagonal ζ
    have hM1 : M.map (wittReduction p r k).toRingHom = LinearMap.toMatrix b b D := by
      ext i j
      rw [LinearMap.toMatrix_apply, hDb j, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self]
      by_cases hij : i = j
      · subst hij
        simp [M, wittReduction, hζ]
      · simp [M, Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
    have hM2 : M.map (wittFrobReduction p r k).toRingHom =
        LinearMap.toMatrix b b (D ^ (p ^ r)) := by
      have hDpow : ∀ (t : ℕ) (j : Fin d), (D ^ t) (b j) = (ev j) ^ t • b j := by
        intro t j
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', mul_apply_eq_comp, iht, map_smul, hDb, smul_smul, ← pow_succ]
      ext i j
      rw [LinearMap.toMatrix_apply, hDpow (p ^ r) j, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self]
      by_cases hij : i = j
      · subst hij
        simp [M, wittFrobReduction, wittRedFrob_apply, hζ]
      · simp [M, Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
    rw [poweredTrace_eq_trace_pow (wittReduction p r k) b D M hM1,
      poweredTrace_eq_trace_pow (wittFrobReduction p r k) b (D ^ (p ^ r)) M hM2]
  suffices ∀ m : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V],
      Module.finrank k V = m → ∀ (D : V →ₗ[k] V), D ^ (p ^ r + 1) = 1 →
      ∃ (b : Module.Basis (Fin m) k V) (ev : Fin m → k),
        (∀ i, D (b i) = ev i • b i) ∧ (∀ i, (ev i) ^ (p ^ r + 1) = 1) by
    obtain ⟨b, ev, h1, h2⟩ := this (Module.finrank k V) V rfl D hD
    exact ⟨Module.finrank k V, b, ev, h1, h2⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hdim D hD
    by_cases hm : m = 0
    · subst hm
      exact ⟨Module.finBasisOfFinrankEq k V hdim, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
    · have hnt : Nontrivial V := (Module.finrank_pos_iff (R := k)).mp (by omega)
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue D
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
      have hDv₀ : D v₀ = c • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
      have hc_pow : c ^ (p ^ r + 1) = 1 := by
        have h1 : ∀ t : ℕ, (D ^ t) v₀ = c ^ t • v₀ := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', mul_apply_eq_comp, iht, map_smul, hDv₀, smul_smul, ← pow_succ]
        have h2 := h1 (p ^ r + 1)
        rw [hD, one_apply_eq_self] at h2
        have h3 : (c ^ (p ^ r + 1) - 1) • v₀ = 0 := by
          rw [sub_smul, one_smul, ← h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hv₀_ne)
      have hc_ne : c ≠ 0 := fun h0 => by
        rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc_pow
        exact zero_ne_one hc_pow
      let n1 := p ^ r + 1
      let P : V →ₗ[k] V := ((n1 : k)⁻¹) • ∑ t : Fin n1, ((c⁻¹) ^ t.1) • (D ^ t.1)
      have hDP : D.comp P = c • P := by
        ext x
        simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
        rw [map_smul, map_sum, smul_comm]
        congr 1
        have hshift : ∀ t : Fin n1,
            D (((c⁻¹) ^ t.1) • (D ^ t.1) x) =
              c • (((c⁻¹) ^ ((t.1 + 1) % n1)) • (D ^ ((t.1 + 1) % n1)) x) := by
          intro t
          rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', smul_smul]
          by_cases hlast : t.1 + 1 < n1
          · rw [Nat.mod_eq_of_lt hlast]
            congr 1
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
          · have hEq : t.1 + 1 = n1 := by omega
            rw [hEq, Nat.mod_self, pow_zero, pow_zero, hD, one_apply_eq_self, mul_one]
            have hcinv : (c⁻¹) ^ t.1 = c := by
              have hmul : (c⁻¹) ^ t.1 * c ^ t.1 = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ hc_ne, one_pow]
              have hc1 : c * c ^ t.1 = 1 := by rw [← pow_succ', hEq]; exact hc_pow
              exact mul_right_cancel₀ (pow_ne_zero t.1 hc_ne) (hmul.trans hc1.symm)
            rw [hcinv]
        simp_rw [hshift, ← Finset.smul_sum]
        congr 1
        let e : Fin n1 ≃ Fin n1 :=
          { toFun := fun t => ⟨(t.1 + 1) % n1, Nat.mod_lt _ (Nat.succ_pos _)⟩
            invFun := fun t => ⟨(t.1 + p ^ r) % n1, Nat.mod_lt _ (Nat.succ_pos _)⟩
            left_inv := fun t => by
              apply Fin.ext
              change ((t.1 + 1) % n1 + p ^ r) % n1 = t.1
              rw [Nat.mod_add_mod]
              have : t.1 + 1 + p ^ r = t.1 + n1 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
            right_inv := fun t => by
              apply Fin.ext
              change ((t.1 + p ^ r) % n1 + 1) % n1 = t.1
              rw [Nat.mod_add_mod]
              have : t.1 + p ^ r + 1 = t.1 + n1 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2] }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hP_on_eig : ∀ x : V, D x = c • x → P x = x := by
        intro x hx
        have hDx : ∀ t : ℕ, (D ^ t) x = c ^ t • x := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', mul_apply_eq_comp, iht, map_smul, hx, smul_smul, ← pow_succ]
        simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
        have hterm : ∀ t : Fin n1, ((c⁻¹) ^ t.1) • (D ^ t.1) x = x := fun t => by
          rw [hDx, smul_smul, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, one_smul]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k,
          smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]
      have hP_idem : P.comp P = P := by
        ext x
        apply hP_on_eig (P x)
        exact LinearMap.congr_fun hDP x
      have hPD_comm : P.comp D = D.comp P := by
        ext x
        simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          map_smul, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
      let E := LinearMap.range P
      let W := LinearMap.ker P
      have hEW : IsCompl E W := by
        rw [isCompl_iff]
        constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          rintro x ⟨⟨y, rfl⟩, hxW⟩
          have h1 : P (P y) = P y := LinearMap.congr_fun hP_idem y
          rw [← h1]
          exact LinearMap.mem_ker.mp hxW
        · rw [codisjoint_iff, Submodule.eq_top_iff']
          intro x
          have hsum : P x + (x - P x) = x := add_sub_cancel _ _
          rw [← hsum]
          refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
          rw [LinearMap.mem_ker, map_sub]
          have h1 : P (P x) = P x := LinearMap.congr_fun hP_idem x
          rw [h1, sub_self]
      have hW_inv : ∀ x ∈ W, D x ∈ W := by
        intro x hx
        change P (D x) = 0
        have h1 : P (D x) = D (P x) := LinearMap.congr_fun hPD_comm x
        rw [h1, LinearMap.mem_ker.mp hx, map_zero]
      have hE_eig : ∀ x ∈ E, D x = c • x := by
        rintro _ ⟨y, rfl⟩
        exact LinearMap.congr_fun hDP y
      have hE_pos : 0 < Module.finrank k E := by
        have : Nontrivial E :=
          ⟨⟨⟨v₀, ⟨v₀, hP_on_eig v₀ hDv₀⟩⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos (R := k)
      have hsum_dim : Module.finrank k E + Module.finrank k W = m := by
        rw [← hdim]
        exact Submodule.finrank_add_eq_of_isCompl hEW
      have hW_lt : Module.finrank k W < m := by omega
      let DW := D.restrict hW_inv
      have hDW : DW ^ n1 = 1 := by
        have hpow : ∀ t : ℕ, ∀ x : W, ((DW ^ t) x : V) = (D ^ t) (x : V) := fun t x => by
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change D ((DW ^ t) x : V) = D ((D ^ t) (x : V))
            rw [iht]
        ext x
        rw [hpow n1 x, hD]
        rfl
      obtain ⟨bW, evW, hbW, hevW⟩ := ih (Module.finrank k W) hW_lt W rfl DW hDW
      let bE := Module.finBasis k E
      let eProd : (E × W) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl E W hEW
      have heProd_apply : ∀ (x : E) (y : W), eProd (x, y) = (x : V) + (y : V) := fun _ _ => rfl
      let eIdx : Fin (Module.finrank k E) ⊕ Fin (Module.finrank k W) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr hsum_dim)
      let b : Module.Basis (Fin m) k V := ((bE.prod bW).map eProd).reindex eIdx
      let ev : Fin m → k := fun i =>
        match eIdx.symm i with
        | Sum.inl _ => c
        | Sum.inr j => evW j
      refine ⟨b, ev, fun i => ?_, fun i => ?_⟩
      · obtain ⟨idx, rfl⟩ := eIdx.surjective i
        simp only [b, ev, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply]
        cases idx with
        | inl i1 =>
          simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
            LinearMap.inl_apply, heProd_apply, ZeroMemClass.coe_zero, add_zero]
          exact hE_eig _ (bE i1).2
        | inr i2 =>
          simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
            LinearMap.inr_apply, heProd_apply, ZeroMemClass.coe_zero, zero_add]
          exact congrArg Subtype.val (hbW i2)
      · obtain ⟨idx, rfl⟩ := eIdx.surjective i
        simp only [ev, Equiv.symm_apply_apply]
        cases idx with
        | inl _ => exact hc_pow
        | inr j => exact hevW j

end PoweredTrace

end ExactCategoriesProjectiveInjective.Bimodule
