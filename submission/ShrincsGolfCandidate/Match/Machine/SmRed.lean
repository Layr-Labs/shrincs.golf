-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-! Arithmetic of the shared-merge reducer, independent of the image and stack. -/
namespace ShrincsGolfCandidate.S2769.Machine.SM
open RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Trio where
  l : Word
  m : Word
  h : Word

def val (x : Trio) := x.l.toNat + 2^64 * x.m.toNat + 2^128 * x.h.toNat
def limbs (n : Node) : Trio := ⟨nodeLo0 n, nodeLo1 n, BitVec.ofNat 64 (nodeHiBit n)⟩

theorem val_limbs (n : Node) : val (limbs n) = n.toNat := by
  have hn := n.isLt
  have hi : nodeHiBit n = n.toNat / 2^128 := by
    rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  simp only [val, limbs, nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hi]
  omega

theorem val_inj (x y : Trio) (h : val x = val y) : x = y := by
  cases x with | mk a b c =>
    cases y with | mk d e f =>
      simp only [val] at h
      have := a.isLt
      have := b.isLt
      have := d.isLt
      have := e.isLt
      congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem cat (x y : Word) (k : Nat) (hk : k ≤ 64) (hx : x.toNat < 2^k) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat % 2^(64-k) * 2^k := by
  have e : (2:Nat)^64 = 2^(64-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hx, Nat.shiftLeft_eq]

def rem (x : Word) := rv64_remu x 135#64
def quo (x : Word) := rv64_divu x 135#64
theorem remN (x : Word) : (rem x).toNat = x.toNat % 135 := rv64_remu_toNat x _ (by decide)
theorem quoN (x : Word) : (quo x).toNat = x.toNat / 135 := rv64_divu_toNat x _ (by decide)

def finish (x y r : Word) : Trio :=
  ⟨x, ((y <<< 7) >>> 7) ||| (r <<< 57), r >>> 7⟩

theorem finish_val (x y r : Word) :
    val (finish x y r) = x.toNat + 2^64 * (y.toNat % 2^57) + r.toNat * 2^121 := by
  have ey := bv_shl_shr_toNat y 7 (by decide)
  simp only [val, finish]
  rw [cat _ _ _ (by decide) (by omega), ey, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

def digit1 (u v : Word) : Word :=
  (rem (u >>> 25) <<< 48 ||| (u <<< 39) >>> 16) ||| v >>> 41
def digit0 (d v w : Word) : Word :=
  (rem d <<< 48 ||| (v <<< 23) >>> 16) ||| w >>> 57

theorem digit1_val (u v : Word) :
    (digit1 u v).toNat = (u.toNat / 2^25 % 135) * 2^48 + (u.toNat % 2^25) * 2^23 + v.toNat / 2^41 := by
  have eu := u.isLt
  have ev := v.isLt
  have mid : (u <<< 39) >>> 16 = (u <<< 39 >>> 39) <<< 23 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [digit1, mid, BitVec.or_assoc, BitVec.or_comm ((u <<< 39 >>> 39) <<< 23), BitVec.or_comm]
  have small : (v >>> 41).toNat < 2^23 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := cat (v >>> 41) (u <<< 39 >>> 39) 23 (by decide) small
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [cat _ _ _ (by decide) (by omega), e, remN, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem digit0_val (d v w : Word) :
    (digit0 d v w).toNat = (d.toNat % 135) * 2^48 + (v.toNat % 2^41) * 2^7 + w.toNat / 2^57 := by
  have ev := v.isLt
  have ew := w.isLt
  have mid : (v <<< 23) >>> 16 = (v <<< 23 >>> 23) <<< 7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [digit0, mid, BitVec.or_assoc, BitVec.or_comm ((v <<< 23 >>> 23) <<< 7), BitVec.or_comm]
  have small : (w >>> 57).toNat < 2^7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := cat (w >>> 57) (v <<< 23 >>> 23) 7 (by decide) small
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [cat _ _ _ (by decide) (by omega), e, remN]
  omega

def redX (x w v u : Word) := finish x w (rem (digit0 (digit1 u v) v w))
def redQ (w v u : Word) : Trio :=
  let d := digit1 u v
  ⟨quo d <<< 48 ||| quo (digit0 d v w), quo (u >>> 25) <<< 32 ||| quo d >>> 16, 0⟩

theorem red_split (x w v u : Word) :
    let z := x.toNat + 2^64*w.toNat + 2^128*v.toNat + 2^192*u.toNat
    val (redX x w v u) = z % CHAIN_RADIX ∧ val (redQ w v u) = z / CHAIN_RADIX := by
  intro z
  have h1 := digit1_val u v
  have h0 := digit0_val (digit1 u v) v w
  have hx := x.isLt
  have hw := w.isLt
  have hv := v.isLt
  have hu := u.isLt
  have ht : (quo (digit0 (digit1 u v) v w)).toNat < 2^48 := by rw [quoN]; omega
  have hm : (quo (digit1 u v) >>> 16).toNat < 2^32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, quoN]; omega
  dsimp only [z, CHAIN_RADIX, HI_A]
  constructor
  · rw [redX, finish_val, remN]; omega
  · dsimp only [val, redQ]
    rw [BitVec.or_comm, cat _ _ _ (by decide) ht, BitVec.or_comm, cat _ _ _ (by decide) hm]
    simp only [quoN, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.reduceToNat]
    omega

def wordAt (a : BitVec 256) (k : Nat) : Word := a.extractLsb' k 64
def rx (a : BitVec 256) := redX (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
def rq (a : BitVec 256) := redQ (wordAt a 64) (wordAt a 128) (wordAt a 192)

theorem sm_red (a : BitVec 256) :
    rx a = limbs (mergeNodeOf a) ∧ val (rq a) = mergeQuot a ∧ mergeQuot a < 2^128 := by
  have ha := a.isLt
  have he : (wordAt a 0).toNat + 2^64*(wordAt a 64).toNat + 2^128*(wordAt a 128).toNat +
      2^192*(wordAt a 192).toNat = a.toNat := by
    simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have h := red_split (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
  dsimp only at h
  rw [he] at h
  exact ⟨val_inj _ _ (by rw [val_limbs, mergeNodeOf_toNat]; exact h.1), h.2,
    by unfold mergeQuot CHAIN_RADIX HI_A; omega⟩

end ShrincsGolfCandidate.S2769.Machine.SM
