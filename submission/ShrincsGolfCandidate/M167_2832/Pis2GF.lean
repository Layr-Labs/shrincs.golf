import ShrincsGolfCandidate.M167_2832.Pis2Seed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import VCVio.OracleComp.Constructions.SampleableType

/-!
# PIS-2 (WP1): the ring `GF128`, the bridge for `gfMulSmall`, unit certificates, 4-wise lemmas

The bit-level definitions `gfMulX`, `gfMulSmall`, `pisStart` (and `pisStartOf`) are P1's
`Pis2Seed` (verbatim from MAIN WP7). Bit `i` of a `BitVec 128` is the coefficient of `x^i`,
`P = x^128 + x^7 + x^2 + x + 1`. This file provides, in namespace
`ShrincsGolfCandidate.M167_2832.Pis2GF`:

* `GF128` (a structure around the bits) with a `CommRing` instance pulled back along the
  injective map `GF128.toAR : GF128 → AdjoinRoot gfPoly`, `gfPoly = X^128 + (X^7 + X^2 + X + 1)`
  over `ZMod 2`. No irreducibility of `P` is used anywhere.
* The bridge: `bitsAR_gfMulSmall` (`gfMulSmall k v c` is the product with the polynomial of the
  low `k` bits of `c` in `(ZMod 2)[X] / (P)`), hence `gfMulSmall_eq_mul`
  (`ofBits (gfMulSmall 5 v c) = ofBits v * gfPt c` for `c < 32`) and `pisStart_eq_cubic`
  (`pisStart` is the cubic `cubicEval` at `gfPt c`).
* `gfEnc : GF128 ≃ BitVec 128` (the bits), `natCard_GF128`, `card_GF128`, `Fintype`,
  `DecidableEq`, `SampleableType` -- the gate's section-B names.
* Points `gfPt c`, `pisPt l c = gfPt c`; unit certificates `gfInv_cert` (31 inverses, kernel
  `decide`), `gfPt_sub_isUnit`, `pisPt_ptDiffUnits` (the 231 differences of the 22 points and the
  210 of the 21 points of layer 2 all reduce to the 31 certificates, since `gfPt i - gfPt j =
  gfPt (i ^^^ j)`).
* The gate's section A over a `CommRing` with `PtDiffUnits x` in place of `Function.Injective x`:
  `cubicEval`, `evalAt4`, `evalAt4_bijective`, `evalAt4_uniform`, `cubic_fiber_card_eq_one`,
  `exists_shift`, `cubic_cond_uniform` (same names, same argument order).
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2GF

open Polynomial
open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## 1. Full product (proof side only) -/

theorem gfMulSmall_zero_eq (v : BitVec 128) (c : ℕ) : gfMulSmall 0 v c = 0#128 := rfl

theorem gfMulSmall_succ_eq (k : ℕ) (v : BitVec 128) (c : ℕ) :
    gfMulSmall (k + 1) v c = (if c % 2 = 1 then v else 0#128) ^^^ gfMulSmall k (gfMulX v) (c / 2) :=
  rfl

/-- Product of two arbitrary elements: `gfMulSmall` over all 128 bits of `b`. -/
@[irreducible] def gfMul (a b : BitVec 128) : BitVec 128 := gfMulSmall 128 a b.toNat

/-! ## 2. The polynomial side: `(ZMod 2)[X] / (P)` -/

/-- The field polynomial `P = X^128 + (X^7 + X^2 + X + 1)` over `ZMod 2`. -/
noncomputable def gfPoly : (ZMod 2)[X] := X ^ 128 + (X ^ 7 + X ^ 2 + X + 1)

/-- The polynomial with coefficient `bit i` at `X^i` (`i < 128`). -/
noncomputable def bitsPoly (v : BitVec 128) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 128, if v.getLsbD i then (X : (ZMod 2)[X]) ^ i else 0

/-- Bits to `(ZMod 2)[X] / (P)` (polynomial basis). -/
noncomputable def bitsAR (v : BitVec 128) : AdjoinRoot gfPoly := AdjoinRoot.mk gfPoly (bitsPoly v)

theorem poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  have h : (1 + 1 : (ZMod 2)[X]) = 0 := by
    rw [show (1 + 1 : (ZMod 2)[X]) = C (1 + 1) by simp, show (1 + 1 : ZMod 2) = 0 by decide, C_0]
  calc p + p = (1 + 1) * p := by ring
    _ = 0 := by rw [h, zero_mul]

theorem ar_add_self (y : AdjoinRoot gfPoly) : y + y = 0 := by
  induction y using AdjoinRoot.induction_on with
  | ih p => rw [← map_add, poly_add_self, map_zero]

theorem ar_neg (y : AdjoinRoot gfPoly) : -y = y := neg_eq_of_add_eq_zero_left (ar_add_self y)

theorem ar_nsmul (n : ℕ) (y : AdjoinRoot gfPoly) : n • y = if n % 2 = 0 then 0 else y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega), zero_add]
    · rw [if_neg h, if_pos (by omega), ar_add_self]

theorem ar_zsmul (n : ℤ) (y : AdjoinRoot gfPoly) : n • y = if n % 2 = 0 then 0 else y := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ar_nsmul]
    by_cases h : m % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | negSucc m =>
    rw [negSucc_zsmul, ar_nsmul]
    have he : Int.negSucc m = -((m : ℤ) + 1) := Int.negSucc_eq m
    by_cases h : (m + 1) % 2 = 0
    · rw [if_pos h, if_pos (by rw [he]; omega), neg_zero]
    · rw [if_neg h, if_neg (by rw [he]; omega), ar_neg]

theorem bitsPoly_xor (v w : BitVec 128) : bitsPoly (v ^^^ w) = bitsPoly v + bitsPoly w := by
  unfold bitsPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases v.getLsbD i <;> cases w.getLsbD i <;> simp [poly_add_self]

theorem bitsPoly_zero : bitsPoly 0#128 = 0 := by
  simp [bitsPoly]

theorem bitsPoly_twoPow {k : ℕ} (hk : k < 128) : bitsPoly (BitVec.twoPow 128 k) = X ^ k := by
  unfold bitsPoly
  simp only [BitVec.getLsbD_twoPow, hk, decide_true, Bool.true_and, decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  simp [hk]

theorem bitsPoly_one : bitsPoly 1#128 = 1 := by
  rw [show (1#128 : BitVec 128) = BitVec.twoPow 128 0 by decide, bitsPoly_twoPow (by norm_num),
    pow_zero]

theorem bitsPoly_red : bitsPoly 0x87#128 = X ^ 7 + X ^ 2 + X + 1 := by
  rw [show (0x87#128 : BitVec 128) = BitVec.twoPow 128 7 ^^^ BitVec.twoPow 128 2 ^^^
      BitVec.twoPow 128 1 ^^^ BitVec.twoPow 128 0 by decide]
  rw [bitsPoly_xor, bitsPoly_xor, bitsPoly_xor, bitsPoly_twoPow (by norm_num),
    bitsPoly_twoPow (by norm_num), bitsPoly_twoPow (by norm_num), bitsPoly_twoPow (by norm_num),
    pow_one, pow_zero]

/-- Shift by one: `X * bits(v) = bits(v <<< 1) + v[127] X^128`. -/
theorem bitsPoly_shiftLeft (v : BitVec 128) :
    X * bitsPoly v = bitsPoly (v <<< 1) + (if v.getLsbD 127 then X ^ 128 else 0) := by
  unfold bitsPoly
  rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ' _ 127]
  have h0 : (v <<< 1).getLsbD 0 = false := by simp
  have hs : ∀ i ∈ Finset.range 127, X * (if v.getLsbD i then (X : (ZMod 2)[X]) ^ i else 0) =
      if (v <<< 1).getLsbD (i + 1) then X ^ (i + 1) else 0 := by
    intro i hi
    have hi' : i < 127 := Finset.mem_range.mp hi
    have hb : (v <<< 1).getLsbD (i + 1) = v.getLsbD i := by
      rw [BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel, decide_eq_true (show i + 1 < 128 by omega),
        decide_eq_false (show ¬ (i + 1 < 1) by omega)]
      rfl
    rw [hb]
    split_ifs <;> simp [pow_succ, mul_comm]
  rw [Finset.sum_congr rfl hs, h0]
  simp only [Bool.false_eq_true, if_false, add_zero]
  congr 1
  split_ifs <;> simp [pow_succ, mul_comm]

/-- Shift right by one: `bits(b) = b[0] + X * bits(b >>> 1)`. -/
theorem bitsPoly_ushiftRight (b : BitVec 128) :
    bitsPoly b = (if b.getLsbD 0 then (1 : (ZMod 2)[X]) else 0) + X * bitsPoly (b >>> 1) := by
  unfold bitsPoly
  rw [Finset.mul_sum, Finset.sum_range_succ' _ 127, Finset.sum_range_succ _ 127]
  have h127 : (b >>> 1).getLsbD 127 = false := by
    rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge b _ (by norm_num)
  have hs : ∀ i ∈ Finset.range 127,
      (if b.getLsbD (i + 1) then (X : (ZMod 2)[X]) ^ (i + 1) else 0) =
        X * (if (b >>> 1).getLsbD i then X ^ i else 0) := by
    intro i _
    rw [BitVec.getLsbD_ushiftRight, show 1 + i = i + 1 by omega]
    split_ifs <;> simp [pow_succ, mul_comm]
  rw [Finset.sum_congr rfl hs, h127]
  simp only [pow_zero, Bool.false_eq_true, if_false, mul_zero, add_zero]
  ring

theorem bitsAR_xor (v w : BitVec 128) : bitsAR (v ^^^ w) = bitsAR v + bitsAR w := by
  simp [bitsAR, bitsPoly_xor]

theorem bitsAR_zero : bitsAR 0#128 = 0 := by
  simp [bitsAR, bitsPoly_zero]

theorem bitsAR_one : bitsAR 1#128 = 1 := by
  simp [bitsAR, bitsPoly_one]

/-- `gfMulX` is multiplication by the root `x`. -/
theorem bitsAR_gfMulX (v : BitVec 128) :
    bitsAR (gfMulX v) = AdjoinRoot.root gfPoly * bitsAR v := by
  have key : bitsPoly (gfMulX v) = X * bitsPoly v + (if v.getLsbD 127 then gfPoly else 0) := by
    unfold gfMulX
    rw [bitsPoly_xor, bitsPoly_shiftLeft]
    cases hv : v.getLsbD 127
    · simp only [Bool.false_eq_true, if_false, bitsPoly_zero, add_zero]
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, bitsPoly_red]
      unfold gfPoly
      have hT := poly_add_self (X ^ 128 : (ZMod 2)[X])
      linear_combination -hT
  unfold bitsAR
  rw [key]
  split_ifs <;> simp [AdjoinRoot.mk_X, AdjoinRoot.mk_self]

theorem bitsAR_ofNat (c : ℕ) (hc : c < 2 ^ 128) :
    bitsAR (BitVec.ofNat 128 c) =
      (if c % 2 = 1 then 1 else 0) + AdjoinRoot.root gfPoly * bitsAR (BitVec.ofNat 128 (c / 2)) := by
  have h0 : (BitVec.ofNat 128 c).getLsbD 0 = decide (c % 2 = 1) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp
  have h1 : BitVec.ofNat 128 c >>> 1 = BitVec.ofNat 128 (c / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      Nat.shiftRight_eq_div_pow, pow_one, Nat.mod_eq_of_lt (by omega)]
  unfold bitsAR
  rw [bitsPoly_ushiftRight, h0, h1]
  by_cases h : c % 2 = 1 <;> simp [h, AdjoinRoot.mk_X]

/-- **Bridge.** `gfMulSmall k v c` is the product of `v` with the polynomial of the low `k` bits
of `c`, in `(ZMod 2)[X] / (P)`. -/
theorem bitsAR_gfMulSmall : ∀ (k : ℕ) (v : BitVec 128) (c : ℕ), k ≤ 128 → c < 2 ^ k →
    bitsAR (gfMulSmall k v c) = bitsAR v * bitsAR (BitVec.ofNat 128 c)
  | 0, v, c, _, hc => by
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    rw [gfMulSmall_zero_eq, bitsAR_zero, mul_zero]
  | k + 1, v, c, hk, hc => by
    have hc2 : c / 2 < 2 ^ k := by rw [pow_succ] at hc; omega
    have hc128 : c < 2 ^ 128 :=
      lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hk)
    rw [gfMulSmall_succ_eq, bitsAR_xor, bitsAR_gfMulSmall k (gfMulX v) (c / 2) (by omega) hc2,
      bitsAR_gfMulX, bitsAR_ofNat c hc128]
    by_cases h : c % 2 = 1
    · simp only [h, if_true]; ring
    · simp only [h, if_false, bitsAR_zero]; ring

theorem bitsAR_gfMul (a b : BitVec 128) : bitsAR (gfMul a b) = bitsAR a * bitsAR b := by
  rw [gfMul, bitsAR_gfMulSmall 128 a b.toNat le_rfl b.isLt]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]

theorem bitsPoly_coeff (v : BitVec 128) (j : ℕ) :
    (bitsPoly v).coeff j = if j < 128 ∧ v.getLsbD j = true then 1 else 0 := by
  unfold bitsPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range 128,
      (if v.getLsbD i then (X : (ZMod 2)[X]) ^ i else 0).coeff j =
        if i = j then (if v.getLsbD j then 1 else 0) else 0 := by
    intro i _
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; split_ifs <;> simp
    · rw [if_neg hij]; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j < 128
  · simp [hj]
  · simp [hj]

theorem bitsPoly_degree_lt (v : BitVec 128) : (bitsPoly v).degree < 128 := by
  have h : (bitsPoly v).degree < ((128 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [bitsPoly_coeff, if_neg (by omega)]
  exact_mod_cast h

theorem gfPoly_degree : gfPoly.degree = 128 := by
  unfold gfPoly
  have h7 : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree ≤ 7 := by compute_degree
  have hX : ((X : (ZMod 2)[X]) ^ 128).degree = 128 := by
    rw [Polynomial.degree_X_pow]; norm_cast
  have hlt : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree < ((X : (ZMod 2)[X]) ^ 128).degree := by
    rw [hX]; exact lt_of_le_of_lt h7 (by exact_mod_cast (by norm_num : (7 : ℕ) < 128))
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hX]

theorem gfPoly_monic : gfPoly.Monic := by
  unfold gfPoly
  apply Polynomial.monic_X_pow_add
  have h7 : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree ≤ 7 := by compute_degree
  exact lt_of_le_of_lt h7 (by exact_mod_cast (by norm_num : (7 : ℕ) < 128))

theorem bitsPoly_eq_zero {v : BitVec 128} (h : bitsPoly v = 0) : v = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun p => Polynomial.coeff p i) h
  simp only [bitsPoly_coeff, Polynomial.coeff_zero] at hc
  by_contra hne
  have hv : v.getLsbD i = true := by simpa using hne
  rw [if_pos ⟨hi, hv⟩] at hc
  exact one_ne_zero hc

theorem bitsAR_injective : Function.Injective bitsAR := by
  intro v w h
  have hdvd : gfPoly ∣ bitsPoly v - bitsPoly w := AdjoinRoot.mk_eq_mk.mp h
  have hsub : bitsPoly v - bitsPoly w = bitsPoly (v ^^^ w) := by
    rw [bitsPoly_xor, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (poly_add_self (bitsPoly w))]
  rw [hsub] at hdvd
  have h0 : bitsPoly (v ^^^ w) = 0 := by
    have e1 : bitsPoly (v ^^^ w) %ₘ gfPoly = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd gfPoly_monic).mpr hdvd
    have e2 : bitsPoly (v ^^^ w) %ₘ gfPoly = bitsPoly (v ^^^ w) :=
      (Polynomial.modByMonic_eq_self_iff gfPoly_monic).mpr
        (by rw [gfPoly_degree]; exact bitsPoly_degree_lt _)
    rw [← e2, e1]
  have hx := bitsPoly_eq_zero h0
  calc v = v ^^^ w ^^^ w := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    _ = 0#128 ^^^ w := by rw [hx]
    _ = w := BitVec.zero_xor

/-! ## 3. The element type and its commutative ring structure -/

/-- An element of GF(2^128), stored by its polynomial-basis bits. -/
@[ext] structure GF128 where
  ofBits ::
  toBits : BitVec 128
deriving DecidableEq

namespace GF128

/-- The polynomial-basis reading of an element in `(ZMod 2)[X] / (P)`. -/
noncomputable def toAR (a : GF128) : AdjoinRoot gfPoly := bitsAR a.toBits

theorem toAR_injective : Function.Injective toAR := fun _ _ h => GF128.ext (bitsAR_injective h)

/-! Raw operations; used as local instances only to build `instCommRing`, so that afterwards
every operation on `GF128` has a single instance path. -/

/-- raw zero -/
@[instance_reducible] def zeroI : Zero GF128 := ⟨⟨0#128⟩⟩
/-- raw one -/
@[instance_reducible] def oneI : One GF128 := ⟨⟨1#128⟩⟩
/-- raw addition (xor) -/
@[instance_reducible] def addI : Add GF128 := ⟨fun a b => ⟨a.toBits ^^^ b.toBits⟩⟩
/-- raw negation (identity) -/
@[instance_reducible] def negI : Neg GF128 := ⟨fun a => a⟩
/-- raw subtraction (xor) -/
@[instance_reducible] def subI : Sub GF128 := ⟨fun a b => ⟨a.toBits ^^^ b.toBits⟩⟩
/-- raw multiplication -/
@[instance_reducible] def mulI : Mul GF128 := ⟨fun a b => ⟨gfMul a.toBits b.toBits⟩⟩
/-- raw cast from `ℕ` (parity) -/
@[instance_reducible] def natCastI : NatCast GF128 := ⟨fun n => if n % 2 = 0 then ⟨0#128⟩ else ⟨1#128⟩⟩
/-- raw cast from `ℤ` (parity) -/
@[instance_reducible] def intCastI : IntCast GF128 := ⟨fun n => if n % 2 = 0 then ⟨0#128⟩ else ⟨1#128⟩⟩
/-- raw `ℕ`-scaling (parity) -/
@[instance_reducible] def nsmulI : SMul ℕ GF128 := ⟨fun n a => if n % 2 = 0 then ⟨0#128⟩ else a⟩
/-- raw `ℤ`-scaling (parity) -/
@[instance_reducible] def zsmulI : SMul ℤ GF128 := ⟨fun n a => if n % 2 = 0 then ⟨0#128⟩ else a⟩
/-- raw power -/
@[instance_reducible] def powI : Pow GF128 ℕ := ⟨fun a n => @npowRec GF128 oneI mulI n a⟩

section Raw

attribute [local instance] zeroI oneI addI negI subI mulI natCastI intCastI nsmulI zsmulI powI

private theorem toAR_zero : toAR 0 = 0 := bitsAR_zero
private theorem toAR_one : toAR 1 = 1 := bitsAR_one
private theorem toAR_add (a b : GF128) : toAR (a + b) = toAR a + toAR b := bitsAR_xor _ _
private theorem toAR_mul (a b : GF128) : toAR (a * b) = toAR a * toAR b := bitsAR_gfMul _ _
private theorem toAR_neg (a : GF128) : toAR (-a) = -toAR a := (ar_neg _).symm
private theorem toAR_sub (a b : GF128) : toAR (a - b) = toAR a - toAR b := by
  rw [sub_eq_add_neg, ar_neg]; exact bitsAR_xor _ _
private theorem toAR_nsmul (n : ℕ) (a : GF128) : toAR (n • a) = n • toAR a := by
  rw [ar_nsmul]
  show toAR (if n % 2 = 0 then ⟨0#128⟩ else a) = _
  split_ifs
  · exact bitsAR_zero
  · rfl
private theorem toAR_zsmul (n : ℤ) (a : GF128) : toAR (n • a) = n • toAR a := by
  rw [ar_zsmul]
  show toAR (if n % 2 = 0 then ⟨0#128⟩ else a) = _
  split_ifs
  · exact bitsAR_zero
  · rfl
private theorem toAR_npow (a : GF128) (n : ℕ) : toAR (a ^ n) = toAR a ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact bitsAR_one
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact bitsAR_gfMul _ _
private theorem toAR_natCast (n : ℕ) : toAR (n : GF128) = n := by
  rw [← nsmul_one, ar_nsmul]
  show toAR (if n % 2 = 0 then ⟨0#128⟩ else ⟨1#128⟩) = _
  split_ifs
  · exact bitsAR_zero
  · exact bitsAR_one
private theorem toAR_intCast (n : ℤ) : toAR (n : GF128) = n := by
  rw [← zsmul_one, ar_zsmul]
  show toAR (if n % 2 = 0 then ⟨0#128⟩ else ⟨1#128⟩) = _
  split_ifs
  · exact bitsAR_zero
  · exact bitsAR_one

/-- `GF128` is a commutative ring: pulled back from `(ZMod 2)[X] / (P)` along `toAR`. -/
noncomputable instance instCommRing : CommRing GF128 :=
  Function.Injective.commRing toAR toAR_injective toAR_zero toAR_one toAR_add toAR_mul toAR_neg
    toAR_sub toAR_nsmul toAR_zsmul toAR_npow toAR_natCast toAR_intCast

end Raw

@[simp] theorem toBits_zero : (0 : GF128).toBits = 0#128 := rfl
@[simp] theorem toBits_one : (1 : GF128).toBits = 1#128 := rfl
@[simp] theorem toBits_add (a b : GF128) : (a + b).toBits = a.toBits ^^^ b.toBits := rfl
@[simp] theorem toBits_sub (a b : GF128) : (a - b).toBits = a.toBits ^^^ b.toBits := rfl
@[simp] theorem toBits_neg (a : GF128) : (-a).toBits = a.toBits := rfl
@[simp] theorem toBits_mul (a b : GF128) : (a * b).toBits = gfMul a.toBits b.toBits := rfl

theorem ofBits_xor (v w : BitVec 128) : ofBits (v ^^^ w) = ofBits v + ofBits w := rfl

theorem toAR_mul' (a b : GF128) : toAR (a * b) = toAR a * toAR b := bitsAR_gfMul _ _

/-- `toAR` as a ring homomorphism (the polynomial-basis reading). -/
noncomputable def toRingHom : GF128 →+* AdjoinRoot gfPoly where
  toFun := toAR
  map_one' := bitsAR_one
  map_mul' := toAR_mul'
  map_zero' := bitsAR_zero
  map_add' := fun a b => bitsAR_xor a.toBits b.toBits

instance : Nontrivial GF128 :=
  ⟨⟨0, 1, fun h => absurd (congrArg GF128.toBits h) (by decide)⟩⟩

end GF128

open GF128

/-! ## 4. Encoding, cardinality, sampling (gate section-B names) -/

/-- `BitVec n ≃ Fin (2^n)` by the structure fields. -/
def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Encoding of field elements as 128-bit strings (PRF answer halves, chain starts): the
polynomial-basis bits. -/
def gfEnc : GF128 ≃ BitVec 128 where
  toFun := GF128.toBits
  invFun := GF128.ofBits
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[simp] theorem gfEnc_apply (a : GF128) : gfEnc a = a.toBits := rfl
@[simp] theorem gfEnc_symm_apply (v : BitVec 128) : gfEnc.symm v = GF128.ofBits v := rfl

instance : Fintype GF128 :=
  Fintype.ofEquiv (Fin (2 ^ 128)) ((bitVecEquivFin 128).symm.trans gfEnc.symm)

theorem natCard_GF128 : Nat.card GF128 = 2 ^ 128 := by
  rw [← Nat.card_congr ((bitVecEquivFin 128).symm.trans gfEnc.symm), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem card_GF128 : Fintype.card GF128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_GF128

instance : SampleableType GF128 := SampleableType.ofEquiv gfEnc.symm

/-! ## 5. The bridge for `gfMulSmall` and `pisStart` -/

/-- Evaluation point with bit pattern `c` (chain `c` uses `gfPt c`). -/
def gfPt (c : ℕ) : GF128 := ⟨BitVec.ofNat 128 c⟩

theorem gfMulSmall_eq_mul_of_lt (k : ℕ) (hk : k ≤ 128) (v : BitVec 128) {c : ℕ} (hc : c < 2 ^ k) :
    GF128.ofBits (gfMulSmall k v c) = GF128.ofBits v * gfPt c := by
  apply GF128.toAR_injective
  rw [GF128.toAR_mul']
  exact bitsAR_gfMulSmall k v c hk hc

/-- **Bridge (WP7 form).** `gfMulSmall 5 v c` is the field product `v * x_c` for `c < 32`. -/
theorem gfMulSmall_eq_mul (v : BitVec 128) {c : ℕ} (hc : c < 32) :
    GF128.ofBits (gfMulSmall 5 v c) = GF128.ofBits v * gfPt c :=
  gfMulSmall_eq_mul_of_lt 5 (by norm_num) v (by simpa using hc)

/-- Bit-level form of the bridge. -/
theorem gfMulSmall_eq_gfMul (v : BitVec 128) {c : ℕ} (hc : c < 32) :
    gfMulSmall 5 v c = gfMul v (BitVec.ofNat 128 c) :=
  congrArg GF128.toBits (gfMulSmall_eq_mul v hc)

/-- `gfMulX` is multiplication by `x = gfPt 2`. -/
theorem ofBits_gfMulX (v : BitVec 128) : GF128.ofBits (gfMulX v) = GF128.ofBits v * gfPt 2 := by
  have h := gfMulSmall_eq_mul v (c := 2) (by norm_num)
  rw [← h]
  congr 1
  simp [gfMulSmall]

section FourWise

variable {F : Type} [CommRing F]

/-- The cubic with coefficient vector `a` at `t` (row of `Matrix.vandermonde` times `a`). -/
def cubicEval (a : Fin 4 → F) (t : F) : F := ∑ j : Fin 4, t ^ (j : ℕ) * a j

/-- Horner form of `cubicEval`. -/
theorem cubicEval_horner (a : Fin 4 → F) (t : F) :
    cubicEval a t = ((a 3 * t + a 2) * t + a 1) * t + a 0 := by
  simp only [cubicEval, Fin.sum_univ_four]
  simp
  ring

end FourWise

/-- **`pisStart` is the cubic** over `GF128` at the point `gfPt c` (`c < 32`). -/
theorem pisStart_eq_cubic (a0 a1 a2 a3 : BitVec 128) {c : ℕ} (hc : c < 32) :
    pisStart a0 a1 a2 a3 c =
      gfEnc (cubicEval ![gfEnc.symm a0, gfEnc.symm a1, gfEnc.symm a2, gfEnc.symm a3] (gfPt c)) := by
  have h : GF128.ofBits (pisStart a0 a1 a2 a3 c) =
      ((GF128.ofBits a3 * gfPt c + GF128.ofBits a2) * gfPt c + GF128.ofBits a1) * gfPt c +
        GF128.ofBits a0 := by
    unfold pisStart
    rw [ofBits_xor, gfMulSmall_eq_mul _ hc, ofBits_xor, gfMulSmall_eq_mul _ hc, ofBits_xor,
      gfMulSmall_eq_mul _ hc]
  rw [cubicEval_horner]
  have e0 : (![gfEnc.symm a0, gfEnc.symm a1, gfEnc.symm a2, gfEnc.symm a3] : Fin 4 → GF128) 0 =
    GF128.ofBits a0 := rfl
  have e1 : (![gfEnc.symm a0, gfEnc.symm a1, gfEnc.symm a2, gfEnc.symm a3] : Fin 4 → GF128) 1 =
    GF128.ofBits a1 := rfl
  have e2 : (![gfEnc.symm a0, gfEnc.symm a1, gfEnc.symm a2, gfEnc.symm a3] : Fin 4 → GF128) 2 =
    GF128.ofBits a2 := rfl
  have e3 : (![gfEnc.symm a0, gfEnc.symm a1, gfEnc.symm a2, gfEnc.symm a3] : Fin 4 → GF128) 3 =
    GF128.ofBits a3 := rfl
  rw [e0, e1, e2, e3, ← h]
  rfl

/-- Gate-shaped form (`pisSeedTable`): the start of chain `c` from a coefficient table. -/
theorem cubic_coef_eq_pisStart (coef : Fin 4 → BitVec 128) {c : ℕ} (hc : c < 32) :
    gfEnc (cubicEval (fun j => gfEnc.symm (coef j)) (gfPt c)) =
      pisStart (coef 0) (coef 1) (coef 2) (coef 3) c := by
  have hco : (fun j => gfEnc.symm (coef j)) =
      ![gfEnc.symm (coef 0), gfEnc.symm (coef 1), gfEnc.symm (coef 2), gfEnc.symm (coef 3)] := by
    funext j; fin_cases j <;> rfl
  rw [pisStart_eq_cubic _ _ _ _ hc, hco]

/-- `pisStartOf` (two PRF answers) is the cubic with coefficients `(lo0, hi0, lo1, hi1)`. -/
theorem pisStartOf_eq_cubic (prf0 prf1 : BitVec 256) {c : ℕ} (hc : c < 32) :
    pisStartOf prf0 prf1 c =
      gfEnc (cubicEval ![gfEnc.symm (prf0.extractLsb' 0 128), gfEnc.symm (prf0.extractLsb' 128 128),
        gfEnc.symm (prf1.extractLsb' 0 128), gfEnc.symm (prf1.extractLsb' 128 128)] (gfPt c)) :=
  pisStart_eq_cubic _ _ _ _ hc

/-! ## 6. Unit certificates for the point differences -/

theorem gfPt_sub (i j : ℕ) (hi : i < 2 ^ 128) (hj : j < 2 ^ 128) :
    gfPt i - gfPt j = gfPt (i ^^^ j) := by
  apply GF128.ext
  rw [GF128.toBits_sub]
  apply BitVec.eq_of_toNat_eq
  simp only [gfPt, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hi hj)]

/-- Inverses of the points `1 .. 31` (index 0 unused). -/
def gfInvList : List (BitVec 128) :=
  [0x0#128,
   0x00000000000000000000000000000001#128, 0x80000000000000000000000000000043#128,
   0xffffffffffffffffffffffffffffff82#128, 0xc0000000000000000000000000000062#128,
   0x5555555555555555555555555555557e#128, 0x7fffffffffffffffffffffffffffffc1#128,
   0x6db6db6db6db6db6db6db6db6db6db5a#128, 0x60000000000000000000000000000031#128,
   0x24924924924924924924924924924936#128, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaabf#128,
   0x972e5cb972e5cb972e5cb972e5cb9766#128, 0xbfffffffffffffffffffffffffffffa3#128,
   0x9d3a74e9d3a74e9d3a74e9d3a74e9d77#128, 0x36db6db6db6db6db6db6db6db6db6dad#128,
   0x3333333333333333333333333333332a#128, 0xb000000000000000000000000000005b#128,
   0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeee9b#128, 0x1249249249249249249249249249249b#128,
   0x26bc4d789af135e26bc4d789af135e35#128, 0x9555555555555555555555555555551c#128,
   0x1451451451451451451451451451451e#128, 0x4b972e5cb972e5cb972e5cb972e5cbb3#128,
   0x8b162c58b162c58b162c58b162c58b50#128, 0xdfffffffffffffffffffffffffffff92#128,
   0x591eb23d647ac8f591eb23d647ac8f74#128, 0xce9d3a74e9d3a74e9d3a74e9d3a74ef8#128,
   0x1c71c71c71c71c71c71c71c71c71c712#128, 0x9b6db6db6db6db6db6db6db6db6db695#128,
   0x8d1a3468d1a3468d1a3468d1a3468d5f#128, 0x19999999999999999999999999999995#128,
   0x94a5294a5294a5294a5294a5294a52dd#128]

/-- **Unit certificates**: `inv d * x_d = 1` for `d = 1 .. 31` (5-step `gfMulSmall`, kernel
`decide`). -/
theorem gfInv_cert : ∀ d : Fin 32, d.val ≠ 0 →
    gfMulSmall 5 (gfInvList.getD d.val 0#128) d.val = 1#128 := by
  decide +kernel

theorem gfPt_isUnit {d : ℕ} (h0 : d ≠ 0) (h32 : d < 32) : IsUnit (gfPt d) := by
  have h1 : GF128.ofBits (gfInvList.getD d 0#128) * gfPt d = 1 := by
    rw [← gfMulSmall_eq_mul _ h32, gfInv_cert ⟨d, h32⟩ h0]
    rfl
  exact ⟨⟨gfPt d, GF128.ofBits (gfInvList.getD d 0#128), by rw [mul_comm]; exact h1, h1⟩, rfl⟩

/-- Point differences are units for all bit patterns `i ≠ j < 32`. -/
theorem gfPt_sub_isUnit {i j : ℕ} (hi : i < 32) (hj : j < 32) (hij : i ≠ j) :
    IsUnit (gfPt i - gfPt j) := by
  rw [gfPt_sub i j (by omega) (by omega)]
  have h5 : i ^^^ j < 2 ^ 5 := Nat.xor_lt_two_pow (by simpa using hi) (by simpa using hj)
  refine gfPt_isUnit (fun h => hij ?_) (by simpa using h5)
  have := congrArg (· ^^^ j) h
  simpa [Nat.xor_assoc] using this

/-! ## 7. Section A of the gate over a commutative ring -/

section FourWise

variable {F : Type} [CommRing F]

/-- Values of the cubic at 4 points. -/
def evalAt4 (x : Fin 4 → F) (a : Fin 4 → F) : Fin 4 → F := fun i => cubicEval a (x i)

/-- Vandermonde hypothesis over a commutative ring: all point differences are units. -/
def PtDiffUnits {n : ℕ} (x : Fin n → F) : Prop := ∀ i j : Fin n, i ≠ j → IsUnit (x i - x j)

theorem PtDiffUnits.comp {n m : ℕ} {x : Fin n → F} (hx : PtDiffUnits x) {e : Fin m → Fin n}
    (he : Function.Injective e) : PtDiffUnits (fun k => x (e k)) :=
  fun i j hij => hx (e i) (e j) (fun h => hij (he h))

theorem PtDiffUnits.injective [Nontrivial F] {n : ℕ} {x : Fin n → F} (hx : PtDiffUnits x) :
    Function.Injective x := by
  intro i j h
  by_contra hij
  have hu := hx i j hij
  rw [h, sub_self] at hu
  exact not_isUnit_zero hu

theorem ptDiffUnits_of_injective {K : Type} [Field K] {n : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) : PtDiffUnits x :=
  fun _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hx h)))

theorem evalAt4_eq_mulVec (x a : Fin 4 → F) : evalAt4 x a = (Matrix.vandermonde x).mulVec a := by
  funext i
  simp [evalAt4, cubicEval, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]

/-- Vandermonde bijection over a commutative ring: at 4 points with unit differences,
coefficients ↦ values is a bijection. -/
theorem evalAt4_bijective {x : Fin 4 → F} (hx : PtDiffUnits x) :
    Function.Bijective (evalAt4 x) := by
  have hdet : IsUnit (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    refine IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj => hx j i ?_
    exact (Finset.mem_Ioi.mp hj).ne'
  have hunit : IsUnit (Matrix.vandermonde x) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hfun : evalAt4 x = (Matrix.vandermonde x).mulVec := funext (evalAt4_eq_mulVec x)
  rw [hfun]
  exact ⟨Matrix.mulVec_injective_of_isUnit hunit, Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩

/-- **4-wise joint uniformity**: uniform coefficients give jointly uniform values at any 4
points with unit differences. -/
theorem evalAt4_uniform [SampleableType F] {x : Fin 4 → F} (hx : PtDiffUnits x)
    (y : Fin 4 → F) :
    Pr[= y | evalAt4 x <$> ($ᵗ (Fin 4 → F))] = Pr[= y | ($ᵗ (Fin 4 → F))] :=
  probOutput_map_bijective_uniformSample (Fin 4 → F) (evalAt4_bijective hx) y

/-- Counting form: prescribing the values at 4 points leaves exactly one coefficient vector. -/
theorem cubic_fiber_card_eq_one [Fintype F] [DecidableEq F] {x : Fin 4 → F}
    (hx : PtDiffUnits x) (y : Fin 4 → F) :
    (Finset.univ.filter (fun a : Fin 4 → F => ∀ i, cubicEval a (x i) = y i)).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨a, ha⟩ := (evalAt4_bijective hx).surjective y
  refine ⟨a, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hb
    apply (evalAt4_bijective hx).injective
    rw [ha]; funext i; exact hb i
  · rintro rfl i; exact congrFun ha i

theorem cubicEval_add (a b : Fin 4 → F) (t : F) :
    cubicEval (a + b) t = cubicEval a t + cubicEval b t := by
  simp [cubicEval, Finset.sum_add_distrib, mul_add]

theorem cubicEval_sub (a b : Fin 4 → F) (t : F) :
    cubicEval (a - b) t = cubicEval a t - cubicEval b t := by
  simp [cubicEval, Finset.sum_sub_distrib, mul_sub]

/-- A coefficient vector vanishing on `S` (at most 3 points) with value `δ` at `c ∉ S`. -/
theorem exists_shift {n : ℕ} (hn : 4 ≤ n) {x : Fin n → F} (hx : PtDiffUnits x)
    (S : Finset (Fin n)) (hS : S.card ≤ 3) (c : Fin n) (hc : c ∉ S) (δ : F) :
    ∃ b : Fin 4 → F, (∀ i ∈ S, cubicEval b (x i) = 0) ∧ cubicEval b (x c) = δ := by
  classical
  have hS' : (insert c S).card ≤ 4 := by rw [Finset.card_insert_of_notMem hc]; omega
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hS' (by simpa using hn)
  have hsurj : ∀ i ∈ t, ∃ k, t.orderEmbOfFin ht k = i := by
    intro i hi
    refine ⟨(t.orderIsoOfFin ht).symm ⟨i, hi⟩, ?_⟩
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hxT : PtDiffUnits (fun k => x (t.orderEmbOfFin ht k)) :=
    hx.comp (t.orderEmbOfFin ht).injective
  obtain ⟨b, hb⟩ := (evalAt4_bijective hxT).surjective
    (fun k => if t.orderEmbOfFin ht k = c then δ else 0)
  refine ⟨b, fun i hi => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hsurj i (hst (Finset.mem_insert_of_mem hi))
    have hbk := congrFun hb k
    simp only [evalAt4] at hbk
    rw [← hk, hbk, if_neg]
    intro hkc
    rw [hkc] at hk
    exact hc (by rw [hk]; exact hi)
  · obtain ⟨k, hk⟩ := hsurj c (hst (Finset.mem_insert_self c S))
    have hbk := congrFun hb k
    simp only [evalAt4] at hbk
    rw [← hk, hbk, if_pos hk]

/-- With at most 3 prescribed values on `S`, the value at an undisclosed point `c` is uniform
(count form). -/
theorem cubic_cond_uniform [Fintype F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n → F} (hx : PtDiffUnits x) (S : Finset (Fin n)) (hS : S.card ≤ 3)
    (c : Fin n) (hc : c ∉ S) (y : Fin n → F) (g : F) :
    (Finset.univ.filter (fun a : Fin 4 → F =>
        (∀ i ∈ S, cubicEval a (x i) = y i) ∧ cubicEval a (x c) = g)).card * Fintype.card F =
      (Finset.univ.filter (fun a : Fin 4 → F => ∀ i ∈ S, cubicEval a (x i) = y i)).card := by
  set A : F → Finset (Fin 4 → F) := fun g' => Finset.univ.filter (fun a : Fin 4 → F =>
    (∀ i ∈ S, cubicEval a (x i) = y i) ∧ cubicEval a (x c) = g') with hAdef
  have hA : ∀ g', (A g').card = (A g).card := by
    intro g'
    obtain ⟨b, hb0, hbc⟩ := exists_shift hn hx S hS c hc (g' - g)
    symm
    refine Finset.card_nbij' (fun a => a + b) (fun a => a - b) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [hAdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [cubicEval_add, ha.1 i hi, hb0 i hi, add_zero]
      · rw [cubicEval_add, ha.2, hbc]; ring
    · intro a ha
      simp only [hAdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [cubicEval_sub, ha.1 i hi, hb0 i hi, sub_zero]
      · rw [cubicEval_sub, ha.2, hbc]; ring
    · intro a _; simp
    · intro a _; simp
  have hsum : (Finset.univ.filter (fun a : Fin 4 → F => ∀ i ∈ S, cubicEval a (x i) = y i)).card =
      ∑ g' : F, (A g').card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a => cubicEval a (x c)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [hAdef, Finset.filter_filter]
  rw [hsum, Finset.sum_congr rfl (fun g' _ => hA g'), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

end FourWise

/-! ## 8. The PIS points -/

private theorem htL_le_22_pis (l : ℕ) : htL l ≤ 22 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

/-- Evaluation point of chain `c` in layer `l` (gate name; independent of `l`). -/
def pisPt (l : Fin D_LAYERS) (c : Fin (htL l.val)) : GF128 := gfPt c.val

theorem pisPt_eq (l : Fin D_LAYERS) (c : Fin (htL l.val)) :
    pisPt l c = gfEnc.symm (BitVec.ofNat 128 c.val) := rfl

theorem pisPt_lt_32 {l : Fin D_LAYERS} (c : Fin (htL l.val)) : c.val < 32 :=
  lt_of_lt_of_le c.isLt (le_trans (htL_le_22_pis _) (by norm_num))

/-- The 22 (layer 2: 21) evaluation points of a layer have unit differences: 231 (resp. 210)
differences, all among the 31 certified units. -/
theorem pisPt_ptDiffUnits (l : Fin D_LAYERS) : PtDiffUnits (pisPt l) := fun i j hij =>
  gfPt_sub_isUnit (pisPt_lt_32 i) (pisPt_lt_32 j) (fun h => hij (Fin.ext h))

theorem pisPt_injective (l : Fin D_LAYERS) : Function.Injective (pisPt l) :=
  (pisPt_ptDiffUnits l).injective

/-- `pisSeedTable`'s non-pad start (gate form) is the Scheme's `pisStart`. -/
theorem pisSeed_eq_pisStart (l : Fin D_LAYERS) (ci : Fin (htL l.val)) (coef : Fin 4 → BitVec 128) :
    gfEnc (cubicEval (fun j => gfEnc.symm (coef j)) (pisPt l ci)) =
      pisStart (coef 0) (coef 1) (coef 2) (coef 3) ci.val :=
  cubic_coef_eq_pisStart coef (pisPt_lt_32 ci)

/-! ## 9. The 4-wise family on 22 chain points (M1MAX P2's `PisFamily`) -/

/-- Pointwise transport of a bijection to functions on `Fin 4`. -/
theorem bijective_pi_fin4 {α β : Type} (e : α ≃ β) :
    Function.Bijective (fun (v : Fin 4 → α) => fun i => e (v i)) := by
  constructor
  · intro v w h
    funext i
    exact e.injective (congrFun h i)
  · intro w
    exact ⟨fun i => e.symm (w i), funext fun i => e.apply_symm_apply (w i)⟩

/-- **4-wise family** (field `PisFamily.fourWise` of M1MAX P2's `Pis2Complete`, for
`start a c := pisStart (a 0) (a 1) (a 2) (a 3) c.val`): at any 4 distinct chain points,
coefficient vector ↦ starts is a bijection. -/
theorem pisStart_fourWise : ∀ x : Fin 4 → Fin 22, Function.Injective x →
    Function.Bijective
      (fun a : Fin 4 → BitVec 128 => fun i => pisStart (a 0) (a 1) (a 2) (a 3) (x i).val) := by
  intro x hx
  have hlt : ∀ i, (x i).val < 32 := fun i => lt_trans (x i).isLt (by norm_num)
  have hpt : PtDiffUnits (fun i => gfPt (x i).val) := fun i j hij =>
    gfPt_sub_isUnit (hlt i) (hlt j) (fun h => hij (hx (Fin.ext h)))
  have hfun : (fun a : Fin 4 → BitVec 128 => fun i => pisStart (a 0) (a 1) (a 2) (a 3) (x i).val) =
      (fun v : Fin 4 → GF128 => fun i => gfEnc (v i)) ∘ evalAt4 (fun i => gfPt (x i).val) ∘
        (fun a : Fin 4 → BitVec 128 => fun j => gfEnc.symm (a j)) := by
    funext a i
    exact (cubic_coef_eq_pisStart a (hlt i)).symm
  rw [hfun]
  exact (bijective_pi_fin4 gfEnc).comp ((evalAt4_bijective hpt).comp (bijective_pi_fin4 gfEnc.symm))

/-- The concrete start family on 22 chain points. -/
def pisStartFin (a : Fin 4 → BitVec 128) (c : Fin 22) : BitVec 128 :=
  pisStart (a 0) (a 1) (a 2) (a 3) c.val

theorem pisStartFin_fourWise : ∀ x : Fin 4 → Fin 22, Function.Injective x →
    Function.Bijective (fun a : Fin 4 → BitVec 128 => fun i => pisStartFin a (x i)) :=
  pisStart_fourWise

end ShrincsGolfCandidate.M167_2832.Pis2GF
