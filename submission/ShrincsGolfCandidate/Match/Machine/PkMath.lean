import ShrincsGolfCandidate.S2795.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! Division-free reduction for the packed root and 64-bit limb formulas for its residue. -/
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

theorem pkSum_words (pk : PublicKey) :
    pkUnpackSum pk = (pk.toNat % 2^64 % 5 + pk.toNat / 2^64 % 5) % 5 := by
  have he := Nat.mod_add_div pk.toNat (2^64)
  apply_fun (· % 5) at he
  rw [Nat.add_mod, Nat.mul_mod, show 2^64 % 5 = 1 by decide, one_mul, Nat.mod_mod] at he
  exact he.symm

theorem topSlot_range (u : Nat) :
    u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX ↔ u < 27 * 2^101 := by
  change u * (5 * 2^19) < 135 * 2^120 ↔ _
  omega

theorem strip_divmod (n : Nat) :
    n / (5 * HMSG_T) = n / 5 / HMSG_T ∧ n % (5 * HMSG_T) / 5 = n / 5 % HMSG_T := by
  unfold HMSG_T
  omega

open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 16000

abbrev PC_kg_root : BitVec 64 := 0x23b4#64
theorem codeAt_kg_root : CodeAt keygenImage PC_kg_root CODE_kg_root := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1261).take 84 = CODE_kg_root := by decide +kernel
  exact h ▸ List.take_prefix 84 (keygenImage.code.drop 1261)

abbrev PC_vf_root : BitVec 64 := 0x2620#64
theorem codeAt_vf_root : CodeAt verifyImage PC_vf_root CODE_vf_root := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1416).take 3 = CODE_vf_root := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1416)

abbrev PC_vf_packed : BitVec 64 := 0x29dc#64
theorem codeAt_vf_packed : CodeAt verifyImage PC_vf_packed CODE_vf_packed := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1655).take 83 = CODE_vf_packed := by decide +kernel
  exact h ▸ List.take_prefix 83 (verifyImage.code.drop 1655)

abbrev PC_vf_join : BitVec 64 := 0x262c#64
theorem codeAt_vf_join : CodeAt verifyImage PC_vf_join (CODE_vf_join.take 5) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1419).take 5 = CODE_vf_join.take 5 := by decide +kernel
  exact h ▸ List.take_prefix 5 (verifyImage.code.drop 1419)

abbrev PC_vf_tail : BitVec 64 := 0x2b28#64
theorem codeAt_vf_tail : CodeAt verifyImage PC_vf_tail (CODE_vf_join.drop 5) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1738).take 28 = CODE_vf_join.drop 5 := by decide +kernel
  exact h ▸ List.take_prefix 28 (verifyImage.code.drop 1738)

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

def pkSumIn (s : MachineState) : Nat :=
  ((s.getMem 32#64).toNat % 5 + (s.getMem 40#64).toNat % 5) % 5

theorem pkSumIn_eq {s : MachineState} {pk : PublicKey} (h : PkInMem s pk) :
    pkSumIn s = pkUnpackSum pk := by
  rw [pkSumIn, h.1, h.2, pkSum_words, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (show pk.toNat / 2^64 < 2^64 by have := pk.isLt; omega)]

def PackedAt (t : MachineState) (pk : PublicKey) : Prop :=
  t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64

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
