import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.Match.Machine.SmAll

/-!
# Public-key root chain, residue packing, and top-slot join (`PkMath + PkWords + PkCalls + PkJoin` merged)

Preserves `PC_kg_root`, `codeAt_kg_root`, `KeygenTopP.read_pk`, and `Pk.run` for `KeygenTopOk.lean`,
and proves `Pk.runV` (compact 69w `CODE_pk_chainV`) and `Pk.vf_sib_ht_top_spec` (28w `CODE_vf_join_top`)
for `verifyImage`.
-/

section PkMathSec

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf

/-- Add the two halves, multiply by five, fold the carry, and subtract at most once. -/
def rootFold (n : Nat) : Nat :=
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  if t < 2^128 - 1 then t else t - (2^128 - 1)

theorem rootFold_eq (n : Nat) (hn : n < 2^256) : rootFold n = 5 * (n % PK_MOD) := by
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  have ht : t < 2 * (2^128 - 1) := by dsimp [t, z]; omega
  have he : t + (2^128 - 1) * (z / 2^128 + 5 * (n / 2^128)) = 5 * n := by
    dsimp [t, z]; omega
  have hm := congrArg (· % (2^128 - 1)) he
  rw [Nat.add_mul_mod_self_left, show 2^128 - 1 = 5 * PK_MOD from pk_r_mul_mod.symm,
    Nat.mul_mod_mul_left] at hm
  change (if t < 2^128 - 1 then t else t - (2^128 - 1)) = _
  rw [← hm, show 5 * PK_MOD = 2^128 - 1 from pk_r_mul_mod]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The factor on the upper limb is the residue of 2^45 modulo five. -/
def nodeResidue (n : Nat) : Nat :=
  (n % 2^64 / 2^19 + 2 * (n / 2^64 % 5)) % 5

theorem nodeResidue_eq (n : Nat) : nodeResidue n = n / 2^19 % 5 := by
  unfold nodeResidue
  have he : n / 2^19 = n % 2^64 / 2^19 + 2^45 * (n / 2^64) := by omega
  conv_rhs => rw [he, Nat.add_mod, Nat.mul_mod, show 2^45 % 5 = 2 by decide, ← Nat.add_mod]

theorem rootPack_words (p : Node × Node) (ans : BitVec 256) :
    (pkRootOf p ans).toNat =
      (nodeResidue p.1.toNat + nodeResidue p.2.toNat) % 5 + rootFold ans.toNat := by
  rw [pkRootOf, pkPack_toNat, Nat.mod_eq_of_lt (pkSumOf_lt ..),
    Nat.mod_eq_of_lt (pkHashOf_lt _), rootFold_eq _ ans.isLt, nodeResidue_eq, nodeResidue_eq]
  unfold pkSumOf pkHashOf
  rw [Nat.add_mod (p.1.toNat / 2 ^ mBit 3 1)]
  rfl

theorem strip_divmod (n : Nat) :
    n / (5 * HMSG_T) = n / 5 / HMSG_T ∧ n % (5 * HMSG_T) / 5 = n / 5 % HMSG_T := by
  unfold HMSG_T
  omega

open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 16000

def CODE_pk_chainKG : List (BitVec 32) := (CODE_kg_start.drop 20).take 61
abbrev PC_kg_root : BitVec 64 := 0x1050#64
theorem codeAt_kg_root : CodeAt keygenImage PC_kg_root CODE_pk_chainKG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 20).take 61 = CODE_pk_chainKG := by decide +kernel
  exact h ▸ List.take_prefix 61 (keygenImage.code.drop 20)

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

namespace KeygenTopP
theorem read_pk (t : MachineState) (pk : PublicKey) (h0 : t.getMem 32#64 = pk.extractLsb' 0 64) (h1 : t.getMem 40#64 = pk.extractLsb' 64 64) :
    readBuffer t 32 16 = pk := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = pk.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

end KeygenTopP

end ShrincsGolfCandidate.S2769.Machine

end PkMathSec

section PkWordsSec

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem noHigh {x : Node} (hx : nodeHiBit x = 0) : x.toNat < 2 ^ 128 := by
  simp only [nodeHiBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq] at hx
  have := x.isLt
  split_ifs at hx <;> omega

theorem limb1 (x : Node) (hx : nodeHiBit x = 0) :
    (nodeLo1 x).toNat = x.toNat / 2^64 := by
  have := noHigh hx
  rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

def rem5 (x : Word) := rv64_remu x 5#64
theorem rem5_nat (x : Word) : (rem5 x).toNat = x.toNat % 5 :=
  rv64_remu_toNat x 5#64 (by decide)

theorem residue_sum (a b : Node) (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    rem5 (((nodeLo0 a >>> 19) + (nodeLo0 b >>> 19)) +
      ((rem5 (nodeLo1 a) + rem5 (nodeLo1 b)) <<< 1)) =
      BitVec.ofNat 64 (pkSumOf a b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt ((pkSumOf_lt a b).trans (by decide))]
  change _ = (a.toNat / 2^19 + b.toNat / 2^19) % 5
  conv_rhs => rw [Nat.add_mod, ← nodeResidue_eq, ← nodeResidue_eq]
  simp only [rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 a ha, limb1 b hb,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  conv_rhs => rw [← Nat.add_mod]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ + _ / 2^19) (by omega),
    Nat.mod_eq_of_lt (a := _ % 5 + _ % 5) (by omega),
    Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def curRem (x : Node) : Word :=
  rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1))

theorem curRem_nat (x : Node) (hx : nodeHiBit x = 0) :
    (curRem x).toNat = x.toNat / 2^19 % 5 := by
  rw [← nodeResidue_eq]
  simp only [curRem, rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 x hx,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem missing (a b : Word) (x : Node) (hx : nodeHiBit x = 0) :
    (rem5 (rem5 a + rem5 b + 5#64 - curRem x) <<< 19) =
      BitVec.ofNat 64 ((((a.toNat % 5 + b.toNat % 5) % 5 % 5 + 5 -
        x.toNat / 2^19 % 5) % 5) * 2^19) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, rem5_nat, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat, curRem_nat x hx]
  omega

def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0

theorem join_limbs (u r : Nat) (hu : u < 27 * 2^101) (hr : r < 5) (x : Node) :
    let a := BitVec.ofNat 64 (u * 2^19)
    let b := BitVec.ofNat 64 (u * 2^19 / 2^64)
    let c := BitVec.ofNat 64 (r * 2^19)
    let y := joined ((u * 5 + r) * 2^19) 19 x
    ((a * 5#64 + c) ||| ((nodeLo0 x <<< 45) >>> 45)) = nodeLo0 y ∧
    b * 5#64 + rv64_mulhu a 5#64 + carry (a * 5#64) c = nodeLo1 y ∧ nodeHiBit y = 0 := by
  intro a b c y
  have hm := u128_mul_add_merkle (rem := u * 2^19) (T := 5) (carry := r * 2^19)
    (by decide) (by omega) (by omega)
  have he : BitVec.ofNat 64 (u * 2^19 % 2^64) = a :=
    BitVec.eq_of_toNat_eq (by simp [a])
  have eq : u * 2^19 * 5 + r * 2^19 = (u * 5 + r) * 2^19 := by omega
  have h0 := hm.1
  have h1 := hm.2.1
  rw [he, eq] at h0 h1
  have mask : ((nodeLo0 x <<< 45) >>> 45) = BitVec.ofNat 64 (2^19 - 1) &&& nodeLo0 x := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide), BitVec.and_comm, bv_and_mask_toNat _ _ (by decide)]
  have hn := join_words (v := (u * 5 + r) * 2^19) (b := 19) (by decide) (by omega) (by omega) x
  refine ⟨?_, ?_, hn.2.2⟩
  · rw [mask, ← hn.1]
    exact congrArg (· ||| _) (h0.trans (BitVec.eq_of_toNat_eq (by simp)))
  · rw [← hn.2.1, BitVec.add_comm (b * 5#64)]
    exact h1

theorem carry_eq (a b : Word) :
    (a+b).toNat + 2^64 * (carry a b).toNat = a.toNat + b.toNat ∧ (carry a b).toNat ≤ 1 := by
  simp only [carry, bv_ult_eq, decide_eq_true_eq, BitVec.toNat_add]
  have := a.isLt
  have := b.isLt
  split_ifs <;> simp only [BitVec.reduceToNat] <;> omega

theorem sum_halves (z : BitVec 256) :
    let a := z.extractLsb' 0 64
    let b := z.extractLsb' 64 64
    let c := z.extractLsb' 128 64
    let d := z.extractLsb' 192 64
    let l := a + c
    let h := b + d + carry a c
    let k := carry b d + carry (b+d) (carry a c)
    l.toNat + 2^64 * h.toNat + 2^128 * k.toNat = z.toNat % 2^128 + z.toNat / 2^128 := by
  intro a b c d l h k
  have splitZ : a.toNat + 2^64*b.toNat + (c.toNat + 2^64*d.toNat) =
      z.toNat % 2^128 + z.toNat / 2^128 := by
    have := z.isLt
    simp only [a,b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    omega
  have A := carry_eq a c
  have B := carry_eq b d
  have C := carry_eq (b+d) (carry a c)
  dsimp only [l,h,k]
  rw [BitVec.toNat_add (carry b d), Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul5_eq (a : Word) :
    (a*5#64).toNat + 2^64*(rv64_mulhu a 5#64).toNat = a.toNat * 5 ∧
    (rv64_mulhu a 5#64).toNat ≤ 4 := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]
  have := a.isLt
  simp only [BitVec.reduceToNat]
  omega

theorem mul_halves (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 2 * 2^128) :
    let l := a * 5#64
    let h := b * 5#64 + rv64_mulhu a 5#64
    let t := k * 5#64 + rv64_mulhu b 5#64 + carry (b*5#64) (rv64_mulhu a 5#64)
    l.toNat + 2^64*h.toNat + 2^128*t.toNat = 5*n := by
  intro l h t
  have A := mul5_eq a
  have B := mul5_eq b
  have C := carry_eq (b*5#64) (rv64_mulhu a 5#64)
  dsimp only [l,h,t]
  have K : (k*5#64).toNat = k.toNat * 5 := by
    rw [BitVec.toNat_mul, show (5#64).toNat = 5 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add (_ + rv64_mulhu b 5#64), BitVec.toNat_add (k*5#64), K,
    Nat.mod_eq_of_lt (a := k.toNat * 5 + _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem end_carry (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) :
    let l := a + k + carry b (carry a k)
    let h := b + carry a k
    let t := n % 2^128 + n / 2^128
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro l h t
  have A := carry_eq a k
  have B := carry_eq b (carry a k)
  have := a.isLt
  have := b.isLt
  have hL := (a+k).isLt
  have hH := (b+carry a k).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + k.toNat := by
    dsimp [t]
    have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a k)).toNat := by omega
  dsimp only [l,h]
  rw [BitVec.toNat_add (a+k), Nat.mod_eq_of_lt (by omega)]
  omega

theorem test_max (a b : Word) :
    ((a &&& b) + 1#64 = 0#64) ↔ a.toNat + 2^64*b.toNat = 2^128-1 := by
  have e (x : Word) : x + 1#64 = 0#64 ↔ x = BitVec.allOnes 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, ← BitVec.toNat_inj (x := x)]
    have := x.isLt
    simp only [BitVec.toNat_allOnes, BitVec.reduceToNat]
    omega
  rw [e, BitVec.and_eq_allOnes_iff]
  have := a.isLt
  have := b.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_allOnes]
  omega

theorem canonical (a b : Word) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then rootFold z.toNat = 0
    else a.toNat + 2^64*b.toNat = rootFold z.toNat := by
  simp only [test_max, rootFold] at *
  have := z.isLt
  split_ifs <;> omega

theorem pack_last (p : Node × Node) (z : BitVec 256) (a b : Word)
    (hab : a.toNat + 2^64*b.toNat = rootFold z.toNat) :
    let c := BitVec.ofNat 64 (pkSumOf p.1 p.2)
    a + c = (pkRootOf p z).extractLsb' 0 64 ∧
    b + carry a c = (pkRootOf p z).extractLsb' 64 64 := by
  intro c
  have hc : c.toNat = pkSumOf p.1 p.2 :=
    bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hp : (pkRootOf p z).toNat = c.toNat + rootFold z.toNat := by
    rw [hc, rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have C := carry_eq a c
  have := (a+c).isLt
  have := (pkRootOf p z).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · omega
  · rw [BitVec.toNat_add]; omega

theorem end_carry_r (a b k r : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) (hr : r.toNat < 5) :
    let kr := k + r
    let l := a + kr + carry b (carry a kr)
    let h := b + carry a kr
    let t := n % 2^128 + n / 2^128 + r.toNat
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro kr l h t
  have hkr : kr.toNat = k.toNat + r.toNat := by
    dsimp [kr]; omega
  have A := carry_eq a kr
  have B := carry_eq b (carry a kr)
  have := a.isLt; have := b.isLt; have hL := (a + kr).isLt; have hH := (b + carry a kr).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + kr.toNat := by
    dsimp [t]; have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a kr)).toNat := by omega
  dsimp only [l, h]
  rw [BitVec.toNat_add (a + kr), Nat.mod_eq_of_lt (by omega)]
  omega

theorem canonical_r (a b : Word) (p : Node × Node) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128 + pkSumOf p.1 p.2
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then (pkRootOf p z).toNat = 0
    else a.toNat + 2^64*b.toNat = (pkRootOf p z).toNat := by
  have hp : (pkRootOf p z).toNat = pkSumOf p.1 p.2 + rootFold z.toNat := by
    rw [rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have hr : pkSumOf p.1 p.2 < 5 := pkSumOf_lt ..
  have hz := z.isLt
  set n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
  set t0 := n % 2^128 + n / 2^128
  have hrf_def : rootFold z.toNat = if t0 < 2^128 - 1 then t0 else t0 - (2^128 - 1) := rfl
  have h5rf : 5 ∣ rootFold z.toNat := ⟨z.toNat % PK_MOD, rootFold_eq z.toNat hz⟩
  obtain ⟨q, hq⟩ := h5rf
  have ht0_lt : t0 < 2 * (2^128 - 1) := by dsimp [t0, n]; omega
  dsimp only at hs
  change a.toNat + 2^64 * b.toNat = (t0 + pkSumOf p.1 p.2) % 2^128 + (t0 + pkSumOf p.1 p.2) / 2^128 at hs
  split_ifs with hmax
  · rw [test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · rw [hp, hrf_def]; omega
        · omega
      · omega
  · rw [test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; rw [hp, hrf_def]; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · omega
        · rw [hp, hrf_def]; omega
      · rw [hp, hrf_def]; omega

theorem words_of_toNat_eq (a b : Word) (pk : PublicKey)
    (h : a.toNat + 2^64 * b.toNat = pk.toNat) :
    a = pk.extractLsb' 0 64 ∧ b = pk.extractLsb' 64 64 := by
  have := a.isLt; have := b.isLt; have := pk.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

end ShrincsGolfCandidate.S2769.Machine.Pk

end PkWordsSec

section PkPackAndCalls

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Scheme (hQuery order)
open HtVer (simPre simPure costMono costAdd costSteps)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev pc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (CODE_pk_chain.drop i).take n
def packCode : List (BitVec 32) := CODE_pk_chain.drop 47

variable {im : Image} {base : Word}

theorem straightPack {r : Result} {i n : Nat}
    (hc : CodeAt im base packCode)
    (hr : symRun ⟨true⟩ (part (47 + i) n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part (47 + i) n) = true) (hle : i + n ≤ 35)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4 * n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i + n))) := by
  have hsub : CodeAt im (pc base i) (part (47 + i) n) := by
    have h0 := CodeAt.sub hc i n (by show i + n ≤ packCode.length; rw [show packCode.length = 35 by decide]; omega)
    simpa [packCode, part, List.drop_drop] using h0
  have h := symRun_reloc hr hi hsub s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem straight_safe {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligsSafe s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n))
    (hcs : symRunConstSafe ⟨true⟩ (part i n) 0x1000#64 60 SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_safe_reloc hr hi (CodeAt.sub hc i n hle) s hp ho hcs
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem straight {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_reloc hr hi (CodeAt.sub hc i n hle) s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem outside {st : SymState} (s : MachineState) (p : Word)
    (h : ∀ kv ∈ st.mem, 4096 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 4192) :
    MemEqOutside hashBufRange s (st.toState s p) := by
  refine SymState.memEqOutside s p fun kv hm a ha e => ?_
  have h1 := ha (4096,4192) (by simp [hashBufRange])
  have h2 := h kv hm
  rw [e] at h1
  omega

shrincs_block p47 := symRun ⟨true⟩ (part 47 11) 0x1000#64 60
shrincs_block p58 := symRun ⟨true⟩ (part 58 9) 0x1000#64 60
shrincs_block p67 := symRun ⟨true⟩ (part 67 5) 0x1000#64 60
shrincs_block p72 := symRun ⟨true⟩ (part 72 3) 0x1000#64 60
shrincs_block p75 := symRun ⟨true⟩ (part 75 2) 0x1000#64 60
shrincs_block p77 := symRun ⟨true⟩ (part 77 5) 0x1000#64 60

abbrev regs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17]
abbrev triple (s : MachineState) : Nat :=
  (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat + 2^128*(s.getReg .x15).toNat
abbrev pair (s : MachineState) : Nat := (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat

/-- Relocatable 35-word fold+pack tail shared by both `keygenImage` and `verifyImage`. -/
theorem fold_run_tail (hc : CodeAt im base packCode) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 0) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 30 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straightPack hc p47 rfl (by decide) s hp (by
    simp only [Result.obligs, p47.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 11)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : Steps im s 11 11 u := st
  have pu : u.pc = pc base 11 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straightPack (i := 11) hc p58 rfl (by decide) u pu trivial rfl
  let v := p58.res.st.toState u (pc base 20)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : Steps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 20 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straightPack (i := 20) hc p67 rfl (by decide) v pv trivial rfl
  let w := p67.res.st.toState v (pc base 25)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : Steps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 25 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have hsub72 : CodeAt im (pc base 25) (part 72 3) := by
    have h0 := CodeAt.sub hc 25 3 (by decide)
    simpa [packCode, part, List.drop_drop] using h0
  have wx := symRun_reloc p72 (by rfl) hsub72 w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 28 else pc base 30 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straightPack (i := 28) hc p75 rfl (by decide) x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem pack_run_tail (hc : CodeAt im base packCode) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 35 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := fold_run_tail hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straightPack hc p77 rfl (by decide) u pu (by
    simp only [Result.obligs, p77.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, Steps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 35) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

def header (j : Nat) := packHdr0 TAG_CIRCUIT (KIND_H_HT + KIND_REP) 3 0 8 j 0

structure Context (s : MachineState) (p : Node × Node) (j : Nat) : Prop where
  x5 : s.getReg .x5 = 0#64
  x6 : s.getReg .x6 = header j
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  x21 : s.getReg .x21 = 5#64
  m8 : s.getMem 0x1008#64 = 0#64
  m48 : s.getMem 0x1030#64 = 0#64
  m56 : s.getMem 0x1038#64 = 0#64

structure Payload (s : MachineState) (j : Nat) (z : BitVec 256) : Prop where
  m0 : s.getMem 0x1000#64 = header j
  m16 : s.getMem 0x1010#64 = z.extractLsb' 0 64
  m24 : s.getMem 0x1018#64 = z.extractLsb' 64 64
  m32 : s.getMem 0x1020#64 = z.extractLsb' 128 64
  m40 : s.getMem 0x1028#64 = z.extractLsb' 192 64

def Frame (s t : MachineState) := RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t
theorem Frame.trans {s t u : MachineState} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨h.1.trans k.1 (fun _ x => x) (fun _ x => x), h.2.trans k.2⟩

theorem call (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SimRun.of_hash hf h.x5 hv he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,le_rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

shrincs_block p0 := symRun ⟨true⟩ (part 0 33) 0x1000#64 60
shrincs_block p34 := symRun ⟨true⟩ (part 34 12) 0x1000#64 60

theorem first (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight hc p0 rfl (by decide) s hp (by simp [Result.obligs,p0.res,Oblig.all]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _ ha hb
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 0 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem second (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straight hc p34 rfl (by decide) s hp (by
    simp [Result.obligs,p34.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 46 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 1 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

def repeats (p : Node × Node) (a : BitVec 256) : OracleComp HashSpec PublicKey := do
  let b ← hQuery (wireHRep 3 0 0 8 0 a)
  let c ← hQuery (wireHRep 3 0 0 8 1 b)
  pure (pkRootOf p c)

/-- Keygen `CODE_pk_chain` (82 words, VM-safe). -/
theorem fold_run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ SafeSteps im s n (n+15) t ∧ t.pc = pc base 77 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straight_safe hc p47 rfl (by decide) s hp (by
    simp only [Result.obligsSafe, p47.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 58)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : SafeSteps im s 11 11 u := st
  have pu : u.pc = pc base 58 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straight_safe hc p58 rfl (by decide) u pu trivial rfl
  let v := p58.res.st.toState u (pc base 67)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : SafeSteps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 67 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straight_safe hc p67 rfl (by decide) v pv trivial rfl
  let w := p67.res.st.toState v (pc base 72)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : SafeSteps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 72 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have wx := symRun_safe_reloc p72 (by rfl) (CodeAt.sub hc 72 3 (by decide)) w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 75 else pc base 77 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straight_safe hc p75 rfl (by decide) x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem pack_run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ SafeSteps im s n (n+15) t ∧ t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := fold_run_safe hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straight_safe hc p77 rfl (by decide) u pu (by
    simp only [Result.obligsSafe, p77.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, SafeSteps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 82) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

theorem call_safe (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash s := ⟨Or.inl (by rw [h.x10, h.x11]; decide), Or.inl (by rw [h.x12]; decide)⟩
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SafeSimRun.of_hash hf h.x5 hv hsafe he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,le_rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

theorem first_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight_safe hc p0 rfl (by decide) s hp (by simp [Result.obligsSafe,p0.res,Oblig.allSafe]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _ ha hb
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  refine (SafeSimRun.steps_then su (call_safe u p 0 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht,htc,hto,ft,ct⟩, _, rfl⟩ _
  exact ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem second_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straight_safe hc p34 rfl (by decide) s hp (by
    simp [Result.obligsSafe,p34.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 46 0x00000073#32 rfl u rfl).trans decode_ecall
  refine (SafeSimRun.steps_then su (call_safe u p 1 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht,htc,hto,ft,ct⟩, _, rfl⟩ _
  exact ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SafeSimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SafeSimRun.bind_flat (first_safe hc s p a (hp.trans (BitVec.add_zero _).symm) hi ha hb ho) (m₂ := 48) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SafeSimRun.bind_flat (second_safe hc u p b pu hu ou) (m₂ := 35) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := pack_run_safe hc v p z pv hv.x12 hv.x20 hv.x21 ov
  refine (SafeSimRun.of_steps_val (pkRootOf p z) st).conseq hn ?_
  rintro t' pk' c3 ⟨rfl, rfl, rfl⟩ _
  exact ⟨pt,h12,key,fu.trans (fv.trans ⟨rt,mt⟩),
    costMono (costAdd cu (costAdd cv (costSteps _ _))) (by omega) (by decide)⟩

/-- Keygen `CODE_pk_chain` (82 words). -/
theorem run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SimRun.bind_flat (first hc s p a (hp.trans (BitVec.add_zero _).symm) hi ha hb ho) (m₂ := 48) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SimRun.bind_flat (second hc u p b pu hu ou) (m₂ := 35) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  have hcTail : CodeAt im (pc base 47) packCode := by
    have h0 := CodeAt.sub hc 47 35 (by decide)
    simpa [packCode, show (CODE_pk_chain.drop 47).take 35 = CODE_pk_chain.drop 47 by decide +kernel] using h0
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := pack_run_tail hcTail v p z (by simpa [pc] using pv) hv.x12 hv.x20 hv.x21 ov
  have pt' : t.pc = pc base 82 := pt.trans (by unfold pc; rw [BitVec.add_assoc]; rfl)
  refine (simPure _ st ⟨pt',h12,key,fu.trans (fv.trans ⟨rt,mt⟩),
    costMono (costAdd cu (costAdd cv (costSteps _ _))) (by omega) (by decide)⟩).conseq hn (fun _ _ _ h _ => h)

/-! ### Golfed Keygen `CODE_pk_chainKG` (61 words at `PC_kg_root = 0x1050`) -/

def partKG (i n : Nat) := (CODE_pk_chainKG.drop i).take n

theorem straightKG_safe {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chainKG)
    (hr : symRun ⟨true⟩ (partKG i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (partKG i n) = true) (hle : i + n ≤ 61)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligsSafe s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4 * n))
    (hcs : symRunConstSafe ⟨true⟩ (partKG i n) 0x1000#64 60 SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.st.toState s (pc base (i + n))) := by
  have h := symRun_safe_reloc hr hi (CodeAt.sub hc i n (by show i + n ≤ CODE_pk_chainKG.length; rw [show CODE_pk_chainKG.length = 61 by decide]; omega)) s hp ho hcs
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

shrincs_block kgP0  := symRun ⟨true⟩ (partKG 0 26) 0x1000#64 60
shrincs_block kgP27 := symRun ⟨true⟩ (partKG 27 3) 0x1000#64 60
shrincs_block kgP17 := symRun ⟨true⟩ (partKG 17 9) 0x1000#64 60
shrincs_block kgP30 := symRun ⟨true⟩ (partKG 30 11) 0x1000#64 60
shrincs_block kgP41 := symRun ⟨true⟩ (partKG 41 9) 0x1000#64 60
shrincs_block kgP50 := symRun ⟨true⟩ (partKG 50 6) 0x1000#64 60
shrincs_block kgP56 := symRun ⟨true⟩ (partKG 56 3) 0x1000#64 60
shrincs_block kgP59 := symRun ⟨true⟩ (partKG 59 2) 0x1000#64 60

theorem call_safe_kg (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside hashBufRange s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash s := ⟨Or.inl (by rw [h.x10, h.x11]; decide), Or.inl (by rw [h.x12]; decide)⟩
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk; interval_cases k
    exacts [v.m0, h.m8, v.m16, v.m24, v.m32, v.m40, h.m48, h.m56]
  refine (SafeSimRun.of_hash hf h.x5 hv hsafe he).conseq le_rfl ?_
  rintro t ans c ⟨rfl, rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;> simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans; rw [h.x12] at hm
  refine ⟨rfl, ⟨h.x5, h.x6, h.x10, h.x11, h.x12, h.x20, h.x21, (mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48, (mem _ (by decide)).trans h.m56⟩, ?_,
    fun r => writeHash_getReg s ans r, fun a ha => mem a (by have := ha (4096, 4192) (by simp [hashBufRange]); omega),
    le_rfl, le_rfl⟩
  · intro i hi; interval_cases i; exacts [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]

theorem fold_run_kg_safe (hc : CodeAt im base CODE_pk_chainKG) (s : MachineState) (p : Node × Node) (z : BitVec 256)
    (hp : s.pc = pc base 30) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 31 ∧ SafeSteps im s n (n + 15) t ∧ t.pc = pc base 61 ∧
      t.getReg .x13 = (pkRootOf p z).extractLsb' 0 64 ∧
      t.getReg .x14 = (pkRootOf p z).extractLsb' 64 64 ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straightKG_safe hc kgP30 rfl (by decide) s hp (by
    simp only [Result.obligsSafe, kgP30.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12]; decide) rfl
  let u := kgP30.res.st.toState s (pc base 41)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : SafeSteps im s 11 11 u := st
  have pu : u.pc = pc base 41 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, kgP30.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0, e1, e2, e3]
    exact sum_halves z
  clear_value u
  have uv := straightKG_safe hc kgP41 rfl (by decide) u pu trivial rfl
  let v := kgP41.res.st.toState u (pc base 50)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : SafeSteps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 50 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, kgP41.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straightKG_safe hc kgP50 rfl (by decide) v pv trivial rfl
  let w := kgP50.res.st.toState v (pc base 56)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : SafeSteps im s 26 41 w := sv.trans vw
  have pw : w.pc = pc base 56 := rfl
  have v20 : v.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := (rv .x20 (by decide)).trans h20
  have hr_nat : (v.getReg .x20).toNat = pkSumOf p.1 p.2 := by
    rw [v20]; exact bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hw := canonical_r (w.getReg .x13) (w.getReg .x14) p z (by
    have hec := end_carry_r (v.getReg .x13) (v.getReg .x14) (v.getReg .x15) (v.getReg .x20)
      (5 * (z.toNat % 2^128 + z.toNat / 2^128)) hv (by omega) (by rw [hr_nat]; exact pkSumOf_lt ..)
    rw [hr_nat] at hec
    simp only [w, SymState.toState_getReg, kgP50.res, RegFile.get, E.eval, BinOp.eval]
    exact hec)
  clear_value w
  have wx := symRun_safe_reloc kgP56 (by rfl)
    (CodeAt.sub hc 56 3 (by show 56 + 3 ≤ CODE_pk_chainKG.length; rw [show CODE_pk_chainKG.length = 61 by decide]; omega)) w pw trivial
  generalize hx : kgP56.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 59 else pc base 61 := by
    rw [← hx]
    simp only [SymState.toState_pc, kgP56.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straightKG_safe hc kgP59 rfl (by decide) x px trivial rfl
    have hpk0 : (0#64 : Word).toNat + 2^64 * (0#64 : Word).toNat = (pkRootOf p z).toNat := by simp [hw]
    obtain ⟨h0, h1⟩ := words_of_toNat_eq 0#64 0#64 (pkRootOf p z) hpk0
    exact ⟨_, 31, le_rfl, (sw.trans wx).trans xy, rfl, h0, h1,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · have x13 : x.getReg .x13 = w.getReg .x13 := by rw [← hx]; rfl
    have x14 : x.getReg .x14 = w.getReg .x14 := by rw [← hx]; rfl
    obtain ⟨h0, h1⟩ := words_of_toNat_eq (w.getReg .x13) (w.getReg .x14) (pkRootOf p z) hw
    exact ⟨x, 29, by decide, sw.trans wx, px, x13.trans h0, x14.trans h1, rx, mx⟩

private theorem run_kg_init_safe (hc : CodeAt im base CODE_pk_chainKG) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base)
    (hx5 : s.getReg .x5 = 0#64) (hx10 : s.getReg .x10 = ADDR_HBUF)
    (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = nodeLo1 p.1) (hx15 : s.getReg .x15 = nodeLo0 p.2) (hx16 : s.getReg .x16 = nodeLo1 p.2)
    (hm0 : s.getMem 0x1000#64 = packHdr0 0 KIND_H_HT 3 0 8 0 0)
    (hm8 : s.getMem 0x1008#64 = 0#64) (hm16 : s.getMem 0x1010#64 = nodeLo0 p.1)
    (hm48 : s.getMem 0x1030#64 = 0#64) (hm56 : s.getMem 0x1038#64 = 0#64)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    ∃ u0, SafeSteps im s kgP0.res.steps kgP0.res.cycles u0 ∧ u0.pc = pc base 26 ∧
      Frame s u0 ∧ Context u0 p 0 ∧ Payload u0 0 a ∧
      u0.getReg .x17 = 0x200000000#64 ∧ u0.getReg .x15 = 2#64 := by
  have s0 := straightKG_safe hc kgP0 rfl (by decide) s (hp.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligsSafe, kgP0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, hx12, ADDR_HBUF, ADDR_HOUT]
    decide) rfl
  let u0 := kgP0.res.st.toState s (pc base 26)
  have hdom0 : packHdr0 0 KIND_H_HT 3 0 8 0 0 + 2048#64 = header 0 := by decide
  have hsum : u0.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    simp only [u0, SymState.toState_getReg, kgP0.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx13, hx15, hx16, ADDR_HBUF, hm16, BitVec.reduceAdd, BitVec.reduceToNat, Nat.reduceMod]
    exact residue_sum p.1 p.2 ha hb
  have f0 : Frame s u0 := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [kgP0.res, Addr.eval, E.eval, hx10, ADDR_HBUF])⟩
  have r0 := fun r (hr : r ∉ ([.x6, .x7, .x13, .x14, .x15, .x16, .x17, .x20, .x21] : List Reg)) => show u0.getReg r = s.getReg r from SymState.regsPreserved rfl s _ r hr
  refine ⟨u0, s0, rfl, f0, ?_, ?_, ?_, by
      simp only [u0, SymState.toState_getReg, kgP0.res, RegFile.get, E.eval, BinOp.eval]⟩
  · refine ⟨(r0 .x5 (by decide)).trans hx5, ?_, (r0 .x10 (by decide)).trans hx10,
      (r0 .x11 (by decide)).trans hx11, (r0 .x12 (by decide)).trans hx12, hsum, by
      simp only [u0, SymState.toState_getReg, kgP0.res, RegFile.get, E.eval, BinOp.eval], ?_, ?_, ?_⟩
    · simp only [u0, SymState.toState_getReg, kgP0.res, RegFile.get, E.eval, BinOp.eval,
        hx10, ADDR_HBUF, BitVec.add_zero, hm0, BitVec.reduceToNat, Nat.reduceMod]; exact hdom0
    all_goals simp [u0, SymState.toState_getMem, kgP0.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hm8, hm48, hm56]
  · have a0 : s.getMem 4160#64 = a.extractLsb' 0 64 := ho 0 (by decide)
    have a1 : s.getMem 4168#64 = a.extractLsb' 64 64 := ho 1 (by decide)
    have a2 : s.getMem 4176#64 = a.extractLsb' 128 64 := ho 2 (by decide)
    have a3 : s.getMem 4184#64 = a.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u0, SymState.toState_getMem, kgP0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx10, hx12, ADDR_HBUF, ADDR_HOUT, hm0, a0, a1, a2, a3, hdom0]
  · simp only [u0, SymState.toState_getReg, kgP0.res, RegFile.get, E.eval, BinOp.eval]

private theorem kgP0_steps : kgP0.res.steps = 26 := rfl
private theorem kgP0_cycles : kgP0.res.cycles = 35 := rfl
private theorem kgP27_steps : kgP27.res.steps = 3 := rfl
private theorem kgP27_cycles : kgP27.res.cycles = 3 := rfl
private theorem kgP17_steps : kgP17.res.steps = 9 := rfl
private theorem kgP17_cycles : kgP17.res.cycles = 9 := rfl
private theorem hdom1_eq : header 0 + 0x200000000#64 = header 1 := by decide

private theorem run_kg_step2_safe (hc : CodeAt im base CODE_pk_chainKG) (u1 : MachineState) (p : Node × Node)
    (b : BitVec 256) (pu1' : u1.pc = pc base 27)
    (hu1_ctx : Context u1 p 0) (hu1_out : HoutAt u1 b)
    (hu1_17 : u1.getReg .x17 = 0x200000000#64) (hu1_15 : u1.getReg .x15 = 2#64) :
    ∃ u3, SafeSteps im u1 12 12 u3 ∧ u3.pc = pc base 26 ∧
      Frame u1 u3 ∧ Context u3 p 1 ∧ Payload u3 1 b ∧ u3.getReg .x15 = 1#64 := by
  have s27a := symRun_safe_reloc kgP27 (by rfl)
    (CodeAt.sub hc 27 3 (by show 27 + 3 ≤ CODE_pk_chainKG.length; rw [show CODE_pk_chainKG.length = 61 by decide]; omega)) u1 pu1' trivial
  generalize hu2 : kgP27.res.st.toState u1 _ = u2 at s27a
  have pu2 : u2.pc = pc base 17 := by
    rw [← hu2, SymState.toState_pc]
    simp only [kgP27.res, E.eval, BinOp.eval, CmpOp.eval, hu1_15, BitVec.reduceAdd, BitVec.reduceEq, bne_self_eq_false]
    exact bv_reloc_off base _ _ _ rfl
  have fu2 : Frame u1 u2 := ⟨by rw [← hu2]; exact SymState.regsPreserved rfl u1 _, by rw [← hu2]; exact fun a _ => SymState.memEq_of_nil rfl u1 _ a⟩
  have hu2_6 : u2.getReg .x6 = header 1 := by
    rw [← hu2, SymState.toState_getReg]
    simp only [kgP27.res, RegFile.get, E.eval, BinOp.eval, hu1_ctx.x6, hu1_17]; exact hdom1_eq
  have hu2_15 : u2.getReg .x15 = 1#64 := by
    rw [← hu2, SymState.toState_getReg]
    simp only [kgP27.res, RegFile.get, E.eval, BinOp.eval, hu1_15]; decide
  have r2 := fun r (hr : r ∉ ([.x6, .x15] : List Reg)) => show u2.getReg r = u1.getReg r by
    rw [← hu2]; exact SymState.regsPreserved rfl u1 _ r hr
  have m2 : ∀ a, u2.getMem a = u1.getMem a := fun a => by rw [← hu2]; exact SymState.memEq_of_nil rfl u1 _ a
  have hu2_10 : u2.getReg .x10 = ADDR_HBUF := (r2 .x10 (by decide)).trans hu1_ctx.x10
  have hu2_12 : u2.getReg .x12 = ADDR_HOUT := (r2 .x12 (by decide)).trans hu1_ctx.x12
  clear hu2
  have s17 := straightKG_safe hc kgP17 rfl (by decide) u2 pu2 (by
    simp only [Result.obligsSafe, kgP17.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2_10, hu2_12, ADDR_HBUF, ADDR_HOUT]; decide) rfl
  let u3 := kgP17.res.st.toState u2 (pc base 26)
  have fu3 : Frame u2 u3 := ⟨SymState.regsPreserved rfl u2 _, outside u2 _ (by
    simp [kgP17.res, Addr.eval, E.eval, hu2_10, ADDR_HBUF])⟩
  have r3 := fun r (hr : r ∉ ([.x7] : List Reg)) => show u3.getReg r = u2.getReg r from
    SymState.regsPreserved rfl u2 _ r hr
  refine ⟨u3, (s27a.trans s17).of_eq (by rw [kgP27_steps, kgP17_steps]) (by rw [kgP27_cycles, kgP17_cycles]), rfl, fu2.trans fu3, ?_, ?_, (r3 .x15 (by decide)).trans hu2_15⟩
  · refine ⟨(r3 .x5 (by decide)).trans ((r2 .x5 (by decide)).trans hu1_ctx.x5),
      (r3 .x6 (by decide)).trans hu2_6, (r3 .x10 (by decide)).trans hu2_10,
      (r3 .x11 (by decide)).trans ((r2 .x11 (by decide)).trans hu1_ctx.x11),
      (r3 .x12 (by decide)).trans hu2_12,
      (r3 .x20 (by decide)).trans ((r2 .x20 (by decide)).trans hu1_ctx.x20),
      (r3 .x21 (by decide)).trans ((r2 .x21 (by decide)).trans hu1_ctx.x21), ?_, ?_, ?_⟩
    all_goals simp [u3, SymState.toState_getMem, kgP17.res, memEval, Addr.eval, E.eval, hu2_10, ADDR_HBUF,
      m2, hu1_ctx.m8, hu1_ctx.m48, hu1_ctx.m56]
  · have b0 : u2.getMem 4160#64 = b.extractLsb' 0 64 := (m2 _).trans (hu1_out 0 (by decide))
    have b1 : u2.getMem 4168#64 = b.extractLsb' 64 64 := (m2 _).trans (hu1_out 1 (by decide))
    have b2 : u2.getMem 4176#64 = b.extractLsb' 128 64 := (m2 _).trans (hu1_out 2 (by decide))
    have b3 : u2.getMem 4184#64 = b.extractLsb' 192 64 := (m2 _).trans (hu1_out 3 (by decide))
    constructor <;> simp [u3, SymState.toState_getMem, kgP17.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_10, hu2_12, hu2_6, ADDR_HBUF, ADDR_HOUT, b0, b1, b2, b3]

private theorem run_kg_tail_safe (hc : CodeAt im base CODE_pk_chainKG) (u4 : MachineState) (p : Node × Node)
    (z : BitVec 256) (pu4' : u4.pc = pc base 27)
    (hu4_ctx : Context u4 p 1) (hu4_out : HoutAt u4 z) (hu4_15 : u4.getReg .x15 = 1#64) :
    ∃ t n, n ≤ 34 ∧ SafeSteps im u4 n (n + 15) t ∧ t.pc = pc base 61 ∧
      t.getReg .x13 = (pkRootOf p z).extractLsb' 0 64 ∧ t.getReg .x14 = (pkRootOf p z).extractLsb' 64 64 ∧
      Frame u4 t := by
  have s27b := symRun_safe_reloc kgP27 (by rfl)
    (CodeAt.sub hc 27 3 (by show 27 + 3 ≤ CODE_pk_chainKG.length; rw [show CODE_pk_chainKG.length = 61 by decide]; omega)) u4 pu4' trivial
  generalize hu5 : kgP27.res.st.toState u4 _ = u5 at s27b
  have pu5 : u5.pc = pc base 30 := by
    rw [← hu5, SymState.toState_pc]
    simp only [kgP27.res, E.eval, BinOp.eval, CmpOp.eval, hu4_15, BitVec.reduceAdd, BitVec.reduceEq]
    exact bv_reloc_off base _ _ _ rfl
  have fu5 : Frame u4 u5 := ⟨by rw [← hu5]; exact SymState.regsPreserved rfl u4 _, by rw [← hu5]; exact fun a _ => SymState.memEq_of_nil rfl u4 _ a⟩
  have r5 := fun r (hr : r ∉ ([.x6, .x15] : List Reg)) => show u5.getReg r = u4.getReg r by
    rw [← hu5]; exact SymState.regsPreserved rfl u4 _ r hr
  have m5 : ∀ a, u5.getMem a = u4.getMem a := fun a => by rw [← hu5]; exact SymState.memEq_of_nil rfl u4 _ a
  clear hu5
  obtain ⟨t, n, hn, st, pt, t13, t14, rt, mt⟩ := fold_run_kg_safe hc u5 p z pu5
    ((r5 .x12 (by decide)).trans hu4_ctx.x12) ((r5 .x20 (by decide)).trans hu4_ctx.x20)
    ((r5 .x21 (by decide)).trans hu4_ctx.x21) (fun i hi => (m5 _).trans (hu4_out i hi))
  refine ⟨t, 3 + n, by omega, (s27b.trans st).of_eq (by rw [kgP27_steps]) (by rw [kgP27_cycles]; omega), pt, t13, t14,
    fu5.trans ⟨fun r hr => rt r (by revert hr; cases r <;> decide), fun a _ => mt a⟩⟩

theorem run_kg_safe (hc : CodeAt im base CODE_pk_chainKG) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base)
    (hx5 : s.getReg .x5 = 0#64) (hx10 : s.getReg .x10 = ADDR_HBUF)
    (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = nodeLo1 p.1) (hx15 : s.getReg .x15 = nodeLo0 p.2) (hx16 : s.getReg .x16 = nodeLo1 p.2)
    (hm0 : s.getMem 0x1000#64 = packHdr0 0 KIND_H_HT 3 0 8 0 0)
    (hm8 : s.getMem 0x1008#64 = 0#64) (hm16 : s.getMem 0x1010#64 = nodeLo0 p.1)
    (hm48 : s.getMem 0x1030#64 = 0#64) (hm56 : s.getMem 0x1038#64 = 0#64)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SafeSimRun im s (repeats p a) 77 (fun t pk c =>
      t.pc = pc base 61 ∧
      t.getReg .x13 = pk.extractLsb' 0 64 ∧ t.getReg .x14 = pk.extractLsb' 64 64 ∧
      Frame s t ∧ Cost c 106 2) := by
  obtain ⟨u0, s0, hu0_pc, f0, hu0_ctx, hu0_pay, hu0_17, hu0_15⟩ :=
    run_kg_init_safe hc s p a hp hx5 hx10 hx11 hx12 hx13 hx15 hx16 hm0 hm8 hm16 hm48 hm56 ha hb ho
  have hf0 : fetch im u0 = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 26 0x00000073#32 rfl u0 hu0_pc).trans decode_ecall
  unfold repeats
  refine SafeSimRun.steps_run (m := 51) (s0.of_eq kgP0_steps kgP0_cycles) ?_ (by decide)
  refine SafeSimRun.bind_flat (call_safe_kg u0 p 0 a hf0 hu0_ctx hu0_pay) (m₂ := 50) ?_
  rintro u1 b c1 ⟨pu1, hu1_ctx, hu1_out, ru1, mu1, cu1⟩ _
  have fu1 : Frame u0 u1 := ⟨fun r _ => ru1 r, mu1⟩
  have pu1' : u1.pc = pc base 27 := by rw [pu1, hu0_pc]; unfold pc; rw [BitVec.add_assoc]; rfl
  obtain ⟨u3, s12, hu3_pc, fu13, hu3_ctx, hu3_pay, hu3_15⟩ :=
    run_kg_step2_safe hc u1 p b pu1' hu1_ctx hu1_out ((ru1 .x17).trans hu0_17) ((ru1 .x15).trans hu0_15)
  have hf3 : fetch im u3 = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 26 0x00000073#32 rfl u3 hu3_pc).trans decode_ecall
  refine SafeSimRun.steps_run (m := 38) s12 ?_ (by decide)
  refine SafeSimRun.bind_flat (call_safe_kg u3 p 1 b hf3 hu3_ctx hu3_pay) (m₂ := 37) ?_
  rintro u4 z c2 ⟨pu4, hu4_ctx, hu4_out, ru4, mu4, cu2⟩ _
  have fu4 : Frame u3 u4 := ⟨fun r _ => ru4 r, mu4⟩
  have pu4' : u4.pc = pc base 27 := by rw [pu4, hu3_pc]; unfold pc; rw [BitVec.add_assoc]; rfl
  obtain ⟨t, n, hn, st, pt, t13, t14, fu4t⟩ :=
    run_kg_tail_safe hc u4 p z pu4' hu4_ctx hu4_out ((ru4 .x15).trans hu3_15)
  refine (SafeSimRun.of_steps_val (pkRootOf p z) st).conseq (by omega) ?_
  rintro t' pk' c3 ⟨rfl, rfl, rfl⟩ _
  exact ⟨pt, t13, t14, f0.trans (fu1.trans (fu13.trans (fu4.trans fu4t))),
    costMono (costAdd (costSteps _ _) (costAdd cu1 (costAdd (costSteps _ _) (costAdd cu2 (costSteps _ _)))))
      (by omega) (by decide)⟩

/-! ### Compact Verify `CODE_pk_chainV` (47 words at `VF_PC_pk_chainV = 0x1a98`) -/

abbrev pcvV (i : Nat) : Word := VF_PC_pk_chainV + BitVec.ofNat 64 (4 * i)
def ppartV (i n : Nat) := (CODE_pk_chainV.drop i).take n

theorem vstep {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (ppartV i n) (pcvV i) 60 = some r)
    (h : i + n ≤ 47) (s : MachineState) (hpc : s.pc = pcvV i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_VF_pk_chainV i n (by show i + n ≤ CODE_pk_chainV.length; rw [show CODE_pk_chainV.length = 47 by decide]; omega)) s hpc ho

shrincs_block pvInit  := symRun { noAlias := true } (ppartV 0 17)  (pcvV 0)  60
shrincs_block pvMid   := symRun { noAlias := true } (ppartV 17 4)  (pcvV 17) 60
shrincs_block pvLoad  := symRun { noAlias := true } (ppartV 21 6)  (pcvV 21) 60
shrincs_block pvMul   := symRun { noAlias := true } (ppartV 27 9)  (pcvV 27) 60
shrincs_block pvCarry := symRun { noAlias := true } (ppartV 36 6)  (pcvV 36) 60
shrincs_block pvChk   := symRun { noAlias := true } (ppartV 42 3)  (pcvV 42) 60
shrincs_block pvZero  := symRun { noAlias := true } (ppartV 45 2)  (pcvV 45) 60

private def triple10 (s : MachineState) : Nat :=
  (s.getReg .x10).toNat + 2^64 * (s.getReg .x11).toNat + 2^128 * (s.getReg .x12).toNat

private theorem fold_run_V (s : MachineState) (p : Node × Node) (z : BitVec 256)
    (hp : s.pc = pcvV 21) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps verifyImage s n (n + 15) t ∧ t.pc = VF_PC_vf_end ∧
      t.getReg .x10 = (pkRootOf p z).extractLsb' 0 64 ∧
      t.getReg .x11 = (pkRootOf p z).extractLsb' 64 64 ∧
      RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st0 := vstep pvLoad (by decide) s hp (by
    simp only [Result.obligs, pvLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide)
  set u0 := pvLoad.res.toState s with hu0
  have r0 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x28] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u0_28 : u0.getReg .x28 = pcvV 27 := rfl
  obtain ⟨u, st1, pu, ru1, mu1, hu_abc⟩ := FtsVerP.add2RunV (s := u0) rfl
  rw [u0_28] at pu
  have pu' : u.pc = pcvV 27 := pu.trans (by decide)
  have ru : RegsPreserved allClob s u := (r0.mono (by decide)).trans (ru1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (mu1 a).trans (m0 a)
  have hu : triple10 u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    have h10 : u.getReg .x10 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).l := congrArg SM.Trio.l hu_abc
    have h11 : u.getReg .x11 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).m := congrArg SM.Trio.m hu_abc
    have h12' : u.getReg .x12 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).h := congrArg SM.Trio.h hu_abc
    unfold triple10
    rw [h10, h11, h12']
    have hcc : ∀ x y, SM.carry x y = carry x y := fun x y => by
      unfold SM.carry carry; by_cases h : ((x + y).ult y = true) <;> simp [h]
    simp only [SM.plus, hcc, FtsVerP.abc, hu0, Result.toState_getReg, pvLoad.res,
      RegFile.get, E.eval, BinOp.eval, h12, BitVec.add_zero, BitVec.zero_add, e0, e1, e2, e3]
    exact sum_halves z
  have uv := vstep pvMul (by decide) u pu' (by simp [Result.obligs, pvMul.res, Oblig.all])
  set v := pvMul.res.toState u with hv_eq
  have rv : RegsPreserved allClob s v := ru.trans (SymState.regsPreserved (clob := allClob) rfl u _) (fun _ h => h) (fun _ h => h)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have hn := z.isLt
  have hv : triple10 v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 : u.getReg .x21 = 5#64 := (ru1 .x21 (by decide)).trans ((r0 .x21 (by decide)).trans h21)
    simp only [triple10, hv_eq, Result.toState_getReg, pvMul.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  have vw := vstep pvCarry (by decide) v rfl (by simp [Result.obligs, pvCarry.res, Oblig.all])
  set w := pvCarry.res.toState v with hw_eq
  have rw' : RegsPreserved allClob s w := rv.trans (SymState.regsPreserved (clob := allClob) rfl v _) (fun _ h => h) (fun _ h => h)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : Steps verifyImage s 30 45 w := (((st0.trans st1).trans uv).trans vw)
  have v20 : v.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    have hv20 : v.getReg .x20 = u.getReg .x20 := by simp [hv_eq, Result.toState_getReg, pvMul.res, RegFile.get, E.eval]
    exact hv20.trans ((ru1 .x20 (by decide)).trans ((r0 .x20 (by decide)).trans h20))
  have hr_nat : (v.getReg .x20).toNat = pkSumOf p.1 p.2 := by
    rw [v20]; exact bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hw := canonical_r (w.getReg .x10) (w.getReg .x11) p z (by
    have hec := end_carry_r (v.getReg .x10) (v.getReg .x11) (v.getReg .x12) (v.getReg .x20)
      (5 * (z.toNat % 2^128 + z.toNat / 2^128)) hv (by omega) (by rw [hr_nat]; exact pkSumOf_lt ..)
    rw [hr_nat] at hec
    simp only [hw_eq, Result.toState_getReg, pvCarry.res, RegFile.get, E.eval, BinOp.eval]
    exact hec)
  have wx := vstep pvChk (by decide) w rfl (by simp [Result.obligs, pvChk.res, Oblig.all])
  set x := pvChk.res.toState w with hx
  have rx : RegsPreserved allClob s x := rw'.trans (SymState.regsPreserved (clob := allClob) rfl w _) (fun _ h => h) (fun _ h => h)
  have mx : ∀ a, x.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x10 &&& w.getReg .x11) + 1#64 = 0#64 then pcvV 45 else VF_PC_vf_end := by
    simp only [hx, Result.toState_pc, pvChk.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact rfl | contradiction
  split_ifs at px hw with he
  · have xy := vstep pvZero (by decide) x px (by simp [Result.obligs, pvZero.res, Oblig.all])
    have hpk0 : (0#64 : Word).toNat + 2^64 * (0#64 : Word).toNat = (pkRootOf p z).toNat := by simp [hw]
    obtain ⟨h0, h1⟩ := words_of_toNat_eq 0#64 0#64 (pkRootOf p z) hpk0
    exact ⟨_, 35, le_rfl, (sw.trans wx).trans xy, rfl, h0, h1,
      rx.trans (SymState.regsPreserved (clob := allClob) rfl x _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · have x10 : x.getReg .x10 = w.getReg .x10 := rfl
    have x11 : x.getReg .x11 = w.getReg .x11 := rfl
    obtain ⟨h0, h1⟩ := words_of_toNat_eq (w.getReg .x10) (w.getReg .x11) (pkRootOf p z) hw
    exact ⟨x, 33, by decide, sw.trans wx, px, x10.trans h0, x11.trans h1, rx, mx⟩

/-- Compact Verify `CODE_pk_chainV` (47w): falls directly into `VF_PC_vf_end`
    with `pk` directly in registers `x10` (lo) and `x11` (hi). -/
theorem runV (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = VF_PC_pk_chainV) (hgp : s.getReg .x3 = 0x1000#64)
    (hm16 : s.getMem 0x1010#64 = nodeLo0 p.1)
    (hx13 : s.getReg .x13 = nodeLo1 p.1) (hx15 : s.getReg .x15 = nodeLo0 p.2) (hx16 : s.getReg .x16 = nodeLo1 p.2)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun verifyImage s (repeats p a) 113 (fun t pk c =>
      t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
      Frame s t ∧ Cost c 137 2) := by
  have st0 := vstep pvInit (by decide) s (hp.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, pvInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u0 := pvInit.res.toState s with hu0
  have c0 : pvInit.res.steps = 17 ∧ pvInit.res.cycles = 26 := ⟨rfl, rfl⟩
  rw [c0.1, c0.2] at st0
  have r0 : RegsPreserved [.x1, .x6, .x13, .x14, .x15, .x16, .x20, .x21] s u0 := SymState.regsPreserved rfl s _
  have m0 : MemEqOutside [(0x1000, 0x1010)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv z hz
    have h0 := hz (0x1000, 0x1010) (by simp)
    simp only [pvInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (intro e; rw [e] at h0; simp [Addr.eval, E.eval, hgp] at h0)
  have f0 : Frame s u0 := ⟨r0.mono (by decide), m0.mono fun z hz r hr => by simp at hr; subst hr; have := hz (0x1000, 0x1060) (by simp [hashBufRange]); omega⟩
  have u0_3 : u0.getReg .x3 = 0x1000#64 := (r0 .x3 (by decide)).trans hgp
  have u0_1 : u0.getReg .x1 = pcvV 17 := rfl
  have u0_6 : u0.getReg .x6 = header 0 := rfl
  have u0_20 : u0.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    simp only [hu0, Result.toState_getReg, pvInit.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, hgp, BitVec.reduceAdd, hm16, hx13, hx15, hx16]
    exact residue_sum _ _ ha hb
  have u0_21 : u0.getReg .x21 = 5#64 := rfl
  have u0_m0 : u0.getMem 0x1000#64 = header 0 := by
    simp [hu0, Result.toState_getMem, pvInit.res, memEval, Addr.eval, E.eval, hgp]; rfl
  have u0_m8 : u0.getMem 0x1008#64 = 0#64 := by
    simp [hu0, Result.toState_getMem, pvInit.res, memEval, Addr.eval, E.eval, hgp]
  have u0_ho : HoutAt u0 a := fun i hi4 => by
    rw [m0 _ (by intro r hr; simp at hr; subst hr; interval_cases i <;> decide)]; exact ho i hi4
  have u0_pc : u0.pc = VF_PC_hash_merge_m + 72#64 := rfl
  let ws0 : Nat → Word := fun w =>
    if w = 0 then header 0 else if w = 1 then 0#64
    else if w = 2 then a.extractLsb' 0 64 else if w = 3 then a.extractLsb' 64 64
    else if w = 4 then a.extractLsb' 128 64 else if w = 5 then a.extractLsb' 192 64 else 0#64
  have hq0 : mkQuery 1 le_rfl ws0 = wireHRep 3 0 0 8 0 a := rfl
  have hh0 := ShrincsGolfCandidate.S2769.Machine.hash64CopyZero_specV codeAt_VF_hash_merge_m
    (by simpa only [show VF_PC_hash_merge_m + 72#64 = VF_PC_hash64_copy_zero from rfl] using codeAt_VF_hash64_copy_zero)
    u0 u0_pc u0_3 ws0 u0_m0 u0_m8 (fun j hj => by interval_cases j <;> exact u0_ho _ (by decide)) rfl rfl
  rw [hq0] at hh0
  unfold repeats
  refine (simPre st0 (SimRun.bind_flat hh0 (m₂ := 69)
    (Q := fun t pk c => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
      Frame u0 t ∧ Cost c 111 2) ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · rintro u1 b c1 ⟨p1, -, -, u1_11, -, b0, b8, b16, b24, u1_m8, r1, m1, rfl⟩ _
    have st1 := vstep pvMid (by decide) u1 (p1.trans (by rw [u0_1]; decide)) (by
      simp only [Result.obligs, pvMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, (r1 .x3 (by decide)).trans u0_3]; decide)
    have c1m : pvMid.res.steps = 4 ∧ pvMid.res.cycles = 4 := ⟨rfl, rfl⟩
    rw [c1m.1, c1m.2] at st1
    set v1 := pvMid.res.toState u1 with hv1
    have r1m : RegsPreserved [.x1, .x6, .x7] u1 v1 := SymState.regsPreserved rfl u1 _
    have m1m : MemEqOutside [(0x1000, 0x1008)] u1 v1 := by
      apply SymState.memEqOutside u1 _
      intro kv hkv z hz
      have h0 := hz (0x1000, 0x1008) (by simp)
      simp only [pvMid.res, List.mem_singleton] at hkv; subst hkv
      intro e; rw [e] at h0; simp [Addr.eval, E.eval, (r1 .x3 (by decide)).trans u0_3] at h0
    have f1 : Frame u0 v1 := ⟨(r1.mono (by decide)).trans (r1m.mono (by decide)) (fun _ h => h) (fun _ h => h),
      m1.trans (m1m.mono fun z hz r hr => by simp at hr; subst hr; have := hz (0x1000, 0x1060) (by simp [hashBufRange]); omega)⟩
    have v1_3 : v1.getReg .x3 = 0x1000#64 := (r1m .x3 (by decide)).trans ((r1 .x3 (by decide)).trans u0_3)
    have v1_1 : v1.getReg .x1 = pcvV 21 := rfl
    have v1_m0 : v1.getMem 0x1000#64 = header 1 := by
      simp [hv1, Result.toState_getMem, pvMid.res, memEval, Addr.eval, E.eval, BinOp.eval,
        (r1 .x3 (by decide)).trans u0_3, (r1 .x6 (by decide)).trans u0_6, u1_11]; rfl
    have v1_m8 : v1.getMem 0x1008#64 = 0#64 := (m1m _ (by decide)).trans u1_m8
    have v1_ho : HoutAt v1 b := fun i hi4 => by
      rw [m1m _ (by intro r hr; simp at hr; subst hr; interval_cases i <;> decide)]
      interval_cases i
      · simpa [ADDR_HOUT] using b0
      · exact b8
      · exact b16
      · exact b24
    have v1_pc : v1.pc = VF_PC_hash_merge_m + 72#64 := rfl
    let ws1 : Nat → Word := fun w =>
      if w = 0 then header 1 else if w = 1 then 0#64
      else if w = 2 then b.extractLsb' 0 64 else if w = 3 then b.extractLsb' 64 64
      else if w = 4 then b.extractLsb' 128 64 else if w = 5 then b.extractLsb' 192 64 else 0#64
    have hq1 : mkQuery 1 le_rfl ws1 = wireHRep 3 0 0 8 1 b := rfl
    have hh1 := ShrincsGolfCandidate.S2769.Machine.hash64CopyZero_specV codeAt_VF_hash_merge_m
      (by simpa only [show VF_PC_hash_merge_m + 72#64 = VF_PC_hash64_copy_zero from rfl] using codeAt_VF_hash64_copy_zero)
      v1 v1_pc v1_3 ws1 v1_m0 v1_m8 (fun j hj => by interval_cases j <;> exact v1_ho _ (by decide)) rfl rfl
    rw [hq1] at hh1
    refine (simPre st1 (SimRun.bind_flat hh1 (m₂ := 35)
      (Q := fun t pk c => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
        Frame v1 t ∧ Cost c 80 1) ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · rintro u2 z c2 ⟨p2, -, -, -, u2_12, z0, z8, z16, z24, -, r2, m2, rfl⟩ _
      have u2_ho : HoutAt u2 z := fun i hi4 => by
        interval_cases i
        · simpa [ADDR_HOUT] using z0
        · exact z8
        · exact z16
        · exact z24
      have u2_20 : u2.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) :=
        (r2 .x20 (by decide)).trans ((r1m .x20 (by decide)).trans ((r1 .x20 (by decide)).trans u0_20))
      have u2_21 : u2.getReg .x21 = 5#64 :=
        (r2 .x21 (by decide)).trans ((r1m .x21 (by decide)).trans ((r1 .x21 (by decide)).trans u0_21))
      obtain ⟨t, n3, hn3, st3, p3, h10, h11, r3, m3⟩ :=
        fold_run_V u2 p z (p2.trans (by rw [v1_1]; decide)) u2_12 u2_20 u2_21 u2_ho
      refine (simPure _ st3 ⟨p3, h10, h11,
        Frame.trans ⟨r2.mono (by decide), m2⟩ ⟨r3, fun a _ => m3 a⟩,
        costMono (costAdd (show Cost ⟨27, 26 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 26 1 by simp [Cost]; omega) (costSteps _ _)) (by omega) le_rfl⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rintro t pk c ⟨pt, t10, t11, ft, ct⟩
      exact ⟨pt, t10, t11, f1.trans ft,
        costMono (costAdd (show Cost ⟨27, 26 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 26 1 by simp [Cost]; omega) (costAdd (costSteps 4 4) ct)) (by omega) (by decide)⟩
  · rintro t pk c ⟨pt, t10, t11, ft, ct⟩
    exact ⟨pt, t10, t11, f0.trans ft, costMono (costAdd (costSteps 17 26) ct) (by omega) (by decide)⟩

/-! ### Top-slot join in `verifyImage` (`CODE_vf_join_top`, 21 words at `0x1fd8`) -/

/-- Layer-3 top sibling slot in `verifyImage`: `mask = -1` triggers `blt x7, x0, vf_join_top`. -/
structure TopSlotV (s : MachineState) (u : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (u * 2 ^ mBit 3 1)
  hi : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 8#64) = BitVec.ofNat 64 (u * 2 ^ mBit 3 1 / 2 ^ 64)
  mask : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 24#64) = 0xffffffffffffffff#64

shrincs_block vfJoinTopPre  := symRun { noAlias := true } (CODE_vf_join_top.take 17) VF_PC_vf_join_top 60
shrincs_block vfJoinTopPost := symRun { noAlias := true } (CODE_vf_join_top.drop 17) (VF_PC_vf_join_top + 68#64) 16

private theorem missing_mul4 (p0 p1 : Word) (x : Node) (hx : nodeHiBit x = 0) :
    let a := rv64_remu p0 5#64 + rv64_remu p1 5#64
    let b := nodeLo0 x >>> 19 + (rv64_remu (nodeLo1 x) 5#64 <<< 1)
    rv64_remu (a + (b <<< 2)) 5#64 <<< 19 =
      BitVec.ofNat 64 ((((p0.toNat % 5 + p1.toNat % 5) % 5 % 5 + 5 - x.toNat / 2^19 % 5) % 5) * 2^19) := by
  intro a b
  have h5 : (5#64 : Word) ≠ 0#64 := by decide
  have hcr : b.toNat % 5 = x.toNat / 2^19 % 5 := by
    have h := curRem_nat x hx
    rw [curRem, rem5_nat] at h
    exact h
  have ha0 : (rv64_remu p0 5#64).toNat = p0.toNat % 5 := rv64_remu_toNat p0 5#64 h5
  have ha1 : (rv64_remu p1 5#64).toNat = p1.toNat % 5 := rv64_remu_toNat p1 5#64 h5
  have hb0 : (nodeLo0 x >>> 19).toNat < 2^45 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (nodeLo0 x).isLt; omega
  have hb1 : (rv64_remu (nodeLo1 x) 5#64).toNat < 5 := by
    rw [rv64_remu_toNat _ _ h5]; exact Nat.mod_lt _ (by decide)
  have hb_lt : b.toNat < 2^46 := by
    change (nodeLo0 x >>> 19 + (rv64_remu (nodeLo1 x) 5#64 <<< 1)).toNat < 2^46
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have ha_nat : a.toNat = p0.toNat % 5 + p1.toNat % 5 := by
    change (rv64_remu p0 5#64 + rv64_remu p1 5#64).toNat = _
    rw [BitVec.toNat_add, ha0, ha1]; omega
  have hcore : (rv64_remu (a + (b <<< 2)) 5#64).toNat =
      ((p0.toNat % 5 + p1.toNat % 5) % 5 % 5 + 5 - x.toNat / 2^19 % 5) % 5 := by
    rw [rv64_remu_toNat _ _ h5, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha_nat,
        show (5#64 : Word).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (a := b.toNat * 2^2) (by omega),
        Nat.mod_eq_of_lt (a := p0.toNat % 5 + p1.toNat % 5 + b.toNat * 2^2) (by omega),
        ← hcr]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hcore, BitVec.toNat_ofNat]

theorem vf_join_top_spec (s : MachineState) (x : Node) (u : Nat) (hx : nodeHiBit x = 0)
    (hpc : s.pc = VF_PC_vf_join_top) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36))
    (h20 : s.getReg .x20 = nodeLo0 x) (h21 : s.getReg .x21 = nodeLo1 x)
    (ht : TopSlotV s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let y := topJoin (pkSumIn s) u x
    ∃ t, Steps verifyImage s 29 50 t ∧ t.pc = VF_PC_vf_sib_ord + 36#64 ∧
      t.getReg .x15 = nodeLo0 y ∧ t.getReg .x16 = nodeLo1 y ∧ nodeHiBit y = 0 ∧
      RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x15, .x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro y
  have st1 := symRun_sound vfJoinTopPre (by simpa using CodeAt.sub codeAt_VF_vf_join_top 0 17 (by decide)) s hpc (by
    simp only [Result.obligs, vfJoinTopPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  set v := vfJoinTopPre.res.toState s with hv
  have rv : RegsPreserved [.x1, .x7, .x10, .x11, .x15, .x16, .x17] s v := SymState.regsPreserved (by decide) s _
  have mv : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  let r := (pkSumIn s % 5 + 5 - x.toNat / 2^19 % 5) % 5
  have hr5 : r < 5 := Nat.mod_lt _ (by decide)
  have huB : u < 27 * 2^101 := (topSlot_range u).mp hu
  have hv15 : v.getReg .x15 = BitVec.ofNat 64 (u * 2^19) := by
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, h5, BitVec.add_zero]; exact ht.lo
  have hv16 : v.getReg .x16 = BitVec.ofNat 64 (u * 2^19 / 2^64) := by
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, h5]; exact ht.hi
  have hv17 : v.getReg .x17 = BitVec.ofNat 64 5 := rfl
  have hm := missing_mul4 (s.getMem 32#64) (s.getMem 40#64) x hx
  change _ = BitVec.ofNat 64 (r * 2^19) at hm
  have hv10 : v.getReg .x10 = BitVec.ofNat 64 (r * 2^19) := by
    refine Eq.trans ?_ hm
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, BinOp.eval, h20, h21, BitVec.reduceToNat, Nat.reduceMod]
  have hv1 : v.getReg .x1 = VF_PC_vf_join_top + 68#64 := rfl
  obtain ⟨w, st2, wp, w15, w16, rw2, mw2⟩ :=
    ShrincsGolfCandidate.S2769.Machine.vfMuladd128_specV codeAt_VF_vf_muladd128 v rfl
      (u * 2^19) 5 (r * 2^19) (by omega) (by decide) (by omega) hv15 hv16 hv17 hv10
  rw [hv1] at wp
  have st3 := symRun_sound vfJoinTopPost ((show (CODE_vf_join_top.drop 17).take 4 = CODE_vf_join_top.drop 17 by decide) ▸ CodeAt.sub codeAt_VF_vf_join_top 17 4 (by decide)) w (wp.trans rfl)
    (by simp [Result.obligs, vfJoinTopPost.res, Oblig.all])
  set t := vfJoinTopPost.res.toState w with ht'
  have rt : RegsPreserved [.x11, .x15] w t := SymState.regsPreserved (by decide) w _
  have mt : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have hmul : u * 2^19 * 5 + r * 2^19 = (u * 5 + r) * 2^19 := by ring
  have hw20 : w.getReg .x20 = nodeLo0 x := (rw2 .x20 (by decide)).trans ((rv .x20 (by decide)).trans h20)
  have hjw := join_words (v := (u * 5 + r) * 2^19) (b := 19) (by decide) (Nat.mul_mod_left _ _) (by omega) x
  have hmask : ((nodeLo0 x <<< 45) >>> 45) = (BitVec.ofNat 64 (2^19 - 1) &&& nodeLo0 x) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ 45 (by decide), BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 2^19 - 1 < 2^64), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨t, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, rfl, ?_, ?_, hjw.2.2,
    (rv.trans (c := [.x1,.x5,.x7,.x10,.x11,.x15,.x16,.x17]) rw2 (by decide) (by decide)).trans rt (fun _ h => h) (by decide),
    fun a => (mt a).trans ((mw2 a).trans (mv a))⟩
  · simp only [ht', Result.toState_getReg, vfJoinTopPost.res, RegFile.get, E.eval, BinOp.eval, w15, hw20, hmul,
      BitVec.reduceToNat, Nat.reduceMod, hmask]
    exact hjw.1
  · rw [rt .x16 (by decide), w16, hmul]; exact hjw.2.1

/-- Full `vf_sib_ord` call when `addr = 0x3520 = mnodeA 36` (layer-3 top sibling): routes through `vf_join_top` -> `vf_sib_ord_done` -> `vf_lr_ord`. -/
theorem vf_sib_ht_top_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (hi : idx < 2 ^ 64)
    (a : Node) (u : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36)) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (ht : TopSlotV s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let b := topJoin (pkSumIn s) u a
    ∃ t n cyc, n ≤ 50 ∧ cyc ≤ 74 ∧ Steps verifyImage s n cyc t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  intro b
  obtain ⟨v, st1, vpc, v5, _, va, rv, mv⟩ := FtsVerP.vf_sib_ht_pre s hpc (BitVec.ofNat 64 (mnodeA 36)) a h5 h20 h21 ha2 (by decide)
  rw [ht.mask, if_pos (by decide)] at vpc
  have vsum : pkSumIn v = pkSumIn s := by simp [pkSumIn, mv]
  have vtop : TopSlotV v u := ⟨(mv _).trans ht.lo, (mv _).trans ht.hi, (mv _).trans ht.mask⟩
  obtain ⟨w, st2, wpc, w15, w16, whi, rw2, mw⟩ :=
    vf_join_top_spec v a u ha2 vpc v5 ((rv .x20 (by decide)).trans h20) ((rv .x21 (by decide)).trans h21) vtop hu
  rw [vsum] at w15 w16 whi
  have wa : NodeRegs w .x12 .x13 .x14 a := ⟨(rw2 .x12 (by decide)).trans va.1, (rw2 .x13 (by decide)).trans va.2.1, (rw2 .x14 (by decide)).trans va.2.2⟩
  obtain ⟨t, n3, hn3, st3, tpc, o1, o2, rt, mt⟩ :=
    FtsVerP.vf_sib_ord_done_spec w wpc idx hi a b ((rw2 .x25 (by decide)).trans ((rv .x25 (by decide)).trans h25)) wa w15 w16 whi
  refine ⟨t, 5 + 29 + n3, 5 + 50 + n3, by omega, by omega, (st1.trans st2).trans st3,
    by rw [tpc, rw2 .x29 (by decide), rv .x29 (by decide)], o1, o2,
    (rv.trans (c := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28]) rw2 (by decide) (by decide)).trans rt (by decide) (by decide),
    fun x => (mt x).trans ((mw x).trans (mv x))⟩

end ShrincsGolfCandidate.S2769.Machine.Pk

end PkPackAndCalls
