import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigTail

/-!
# W11A-M19-2867 `unpack_sig` Phase 3 & Full Specification (`UnpackSigProof.lean`)

Proves:
- Shared Merkle byte/bit offset functions (`merkleByteOff`, `merkleBitOff`, `merkleCarryP`)
- `us_chain_loop` (`VF_CODE_unpack_sig[167..185]`, 136 chain nodes, `4b` mid -> `hi60`)
- `us_merkle_dispatch` (`[188..206]`) and `us_merkle_loop` (`[188..286]`, 42 Merkle nodes:
  37 uncarried `11b` mid, 4 WOTS-carried `auth[l][0]` with `P = [13,13,13,12]`,
  and 1 `H_MSG`-carried `auth[3][7]` at `s2 = 41` with `6b` mid + `qMsgHi` at `0x10E8`)
- `unpackSig_spec`: full RV64IM refinement of `VF_CODE_unpack_sig` (`sp = DATA_BASE`,
  `st ≤ 40000`, `cyc ≤ 46000`), returning `a0 = 0 ↔ (decodeSig raw).validTail`
  and establishing `SigInMem t (decodeSig raw)`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Shared Merkle Offset Schedule (`j ∈ 0..42`) -/

def merkleCarryP (j : Nat) : Nat :=
  if j = 5 then 13
  else if j = 15 then 13
  else if j = 25 then 13
  else if j = 34 then 12
  else 0

def merkleByteOff (j : Nat) : Nat :=
  if j ≤ 5 then 2040 + 14 * j
  else if j ≤ 15 then 2122 + 14 * (j - 6)
  else if j ≤ 25 then 2260 + 14 * (j - 16)
  else if j ≤ 34 then 2398 + 14 * (j - 26)
  else if j ≤ 41 then 2522 + 14 * (j - 35)
  else 2618

def merkleBitOff (j : Nat) : Nat :=
  if j ≤ 5 then 544 + 11 * j
  else if j ≤ 15 then 613 + 11 * (j - 6)
  else if j ≤ 25 then 726 + 11 * (j - 16)
  else if j ≤ 34 then 839 + 11 * (j - 26)
  else if j ≤ 41 then 942 + 11 * (j - 35)
  else 1014

theorem merkleByteOff_succ (j : Nat) (hj : j < 42) :
    merkleByteOff (j + 1) = merkleByteOff j + (if j = 41 then 12 else if merkleCarryP j = 0 then 14 else 12) := by
  interval_cases j <;> decide

theorem merkleBitOff_succ (j : Nat) (hj : j < 42) :
    merkleBitOff (j + 1) = merkleBitOff j + (if j = 41 then 6 else if merkleCarryP j = 0 then 11 else 27 - merkleCarryP j) := by
  interval_cases j <;> decide

theorem merkleByteOff_le (j : Nat) (hj : j < 42) :
    merkleByteOff j + (if j = 41 then 12 else if merkleCarryP j = 0 then 14 else 12) ≤ 2618 := by
  unfold merkleByteOff merkleCarryP; split_ifs <;> omega

theorem merkleBitOff_le (j : Nat) (hj : j < 42) :
    merkleBitOff j + (if j = 41 then 6 else if merkleCarryP j = 0 then 11 else 27 - merkleCarryP j) ≤ 1014 := by
  unfold merkleBitOff merkleCarryP; split_ifs <;> omega

/-! ### Bit-Level Reconstruction Helpers -/

private theorem readBuffer_slice_eq' (s : MachineState) (base off len total : Nat)
    (h : off + len ≤ total) :
    readBuffer s (base + off) len = (readBuffer s base total).extractLsb' (8 * off) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (base + off) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s base total (8 * off + bit) (by omega)]
  have hd : (8 * off + bit) / 8 = off + bit / 8 := by omega
  have hm : (8 * off + bit) % 8 = bit % 8 := by omega
  rw [hd, hm, Nat.add_assoc]

private theorem chain_hi_reconstruct (lo56 : BitVec 56) (mid4 : BitVec 4) :
    BitVec.ofNat 64 lo56.toNat ||| ((mid4.zeroExtend 64) <<< 56) =
      (mid4 ++ lo56).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h56 : b < 56
  · have h60 : b < 60 := by omega
    simp only [h56, h60, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and, ↓reduceIte]
    rfl
  · have hf : lo56.toNat.testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le lo56.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    by_cases h60 : b < 60
    · simp only [h56, h60, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        ↓reduceIte, show b - 56 < 64 by omega, hf]
    · have hmf : mid4.getLsbD (b - 56) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le mid4.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h56, h60, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
        show b - 56 < 64 by omega, decide_true, ↓reduceIte, hf, hmf]

private theorem merkle_hi_reconstruct (lo48 : BitVec 48) (mid11 : BitVec 11) :
    BitVec.ofNat 64 lo48.toNat ||| ((mid11.zeroExtend 64) <<< 48) =
      (mid11 ++ lo48).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h48 : b < 48
  · have h59 : b < 59 := by omega
    simp only [h48, h59, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and, ↓reduceIte]
    rfl
  · have hf : lo48.toNat.testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le lo48.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    by_cases h59 : b < 59
    · simp only [h48, h59, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        ↓reduceIte, show b - 48 < 64 by omega, hf]
    · have hmf : mid11.getLsbD (b - 48) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le mid11.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h48, h59, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
        show b - 48 < 64 by omega, decide_true, ↓reduceIte, hf, hmf]

private theorem decodeSig_eq_sigFromNodes (raw : Bytes SIG_BYTES) :
    let tailNat := (raw.extractLsb' 21912 1024).toNat
    let r0 := tailNat / 19 ^ N_QUINTS
    let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (r0 / TAIL_MIX_RADIX)
    let allMid : BitVec 1014 := topBits.extractLsb' 0 46 ++ raw.extractLsb' 20944 968
    decodeSig raw = sigFromNodes
      (fun i => mkNodeC ((raw.extractLsb' 0 16320).extractLsb' (120 * i.val) 120)
                        ((allMid.extractLsb' 0 544).extractLsb' (4 * i.val) 4)
                        ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode (raw.extractLsb' 16320 4624) (allMid.extractLsb' 544 470) (r0 % 18)
        (fun j => ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
      (topBits.extractLsb' 46 129)
      (BitVec.ofNat 23 ((topBits.extractLsb' 175 18).toNat + 2 ^ 18 * ((r0 / 18) % 21)))
      (BitVec.ofNat 23 ((topBits.extractLsb' 193 18).toNat + 2 ^ 18 * ((r0 / 18 / 21) % 18)))
      (BitVec.ofNat 23 ((topBits.extractLsb' 211 18).toNat + 2 ^ 18 * ((r0 / 18 / 21 / 18) % 17)))
      (BitVec.ofNat 23 ((topBits.extractLsb' 229 18).toNat + 2 ^ 18 * ((r0 / 18 / 21 / 18 / 17) % 14)))
      (decide (tailNat < TAIL_LIMIT)) := by
  have hdiv : (raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14 =
      (raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX := by
    simp only [TAIL_MIX_RADIX, Nat.div_div_eq_div_mul]
    rw [show 19 ^ N_QUINTS * 18 * 21 * 18 * 17 * 14 = 19 ^ N_QUINTS * (18 * 21 * 18 * 17 * 14) by ring]
  have h0 : decodeSig raw = sigFromNodes
      (fun i => mkNodeC ((raw.extractLsb' 0 16320).extractLsb' (120 * i.val) 120)
                        ((((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968).extractLsb' 0 544).extractLsb' (4 * i.val) 4)
                        ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode (raw.extractLsb' 16320 4624)
        (((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968).extractLsb' 544 470)
        ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18)
        (fun j => ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
      ((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 46 129)
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 175 18).toNat + 2 ^ 18 * (((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18) % 21)))
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 193 18).toNat + 2 ^ 18 * (((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21) % 18)))
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 211 18).toNat + 2 ^ 18 * (((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18) % 17)))
      (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 229 18).toNat + 2 ^ 18 * (((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17) % 14)))
      (decide ((raw.extractLsb' 21912 1024).toNat < TAIL_LIMIT)) := rfl
  rw [h0]; simp only [hdiv]

private theorem carried_shift_lo_eq (P : Nat) (_hP1 : 1 ≤ P) (hP2 : P ≤ 14)
    (lo96 : BitVec 96) (mid : BitVec (27 - P)) (q : Fin 19) :
    (lo96.extractLsb' 0 64) <<< P = (mkCarriedNodeM P lo96 mid q).1 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkCarriedNodeM
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, Nat.zero_add, show b < 123 by omega]
  by_cases hlt : b < P
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ P = 2 ^ b * (2 * 2 ^ (P - b - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    have hmul : (mid ++ lo96).toNat * 2 ^ P = 2 ^ b * (2 * ((mid ++ lo96).toNat * 2 ^ (P - b - 1))) := by
      rw [hpow]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by positivity), Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
  · have hbp : b - P < 64 := by omega
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hbp, decide_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ b = 2 ^ (b - P) * 2 ^ P := by rw [← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P), ← Nat.shiftRight_eq_div_pow,
      ← Nat.testBit, ← BitVec.getLsbD, BitVec.getLsbD_append]
    simp [show b - P < 96 by omega]

private theorem carried_shift_hi_eq (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 14)
    (lo96 : BitVec 96) (mid : BitVec (27 - P)) (q : Fin 19) :
    let v0 : Word := lo96.extractLsb' 0 64
    let v1 : Word := BitVec.ofNat 64 (lo96.extractLsb' 64 32).toNat ||| ((mid.zeroExtend 64) <<< 32)
    ((v0 >>> (64 - P)) ||| (v1 <<< P)) = (mkCarriedNodeM P lo96 mid q).2.1.zeroExtend 64 := by
  intro v0 v1
  have hv1_bit : ∀ k, k < 64 → v1.getLsbD k = (mid ++ lo96).getLsbD (64 + k) := fun k hk => by
    dsimp only [v1]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    by_cases h32 : k < 32
    · simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        show 64 + k < 96 by omega, ↓reduceIte]
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
      simp [h32]
    · have hf : (lo96.extractLsb' 64 32).toNat.testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le (lo96.extractLsb' 64 32).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h32, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        show ¬ (64 + k < 96) by omega, ↓reduceIte, show k - 32 < 64 by omega, decide_true,
        show 64 + k - 96 = k - 32 by omega, hf]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkCarriedNodeM
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and]
  by_cases h59 : b < 59
  · have hlt123 : 64 + b < 123 := by omega
    have hrhs : (((mid ++ lo96).toNat * 2 ^ P).testBit (64 + b)) = (mid ++ lo96).getLsbD (64 + b - P) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (64 + b) = 2 ^ (64 + b - P) * 2 ^ P := by rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P), ← Nat.shiftRight_eq_div_pow,
        ← Nat.testBit, ← BitVec.getLsbD]
    simp only [h59, hlt123, decide_true, Bool.true_and, hrhs]
    by_cases hltP : b < P
    · have h64 : 64 - P + b < 64 := by omega
      simp only [hltP, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        v0, BitVec.getLsbD_extractLsb', h64, Nat.zero_add, BitVec.getLsbD_append,
        show 64 + b - P < 96 by omega, show 64 + b - P < 64 by omega, ↓reduceIte,
        show 64 - P + b = 64 + b - P by omega, Bool.true_and]
    · have hge64 : ¬ (64 - P + b < 64) := by omega
      have hbp : b - P < 64 := by omega
      simp only [hltP, decide_false, Bool.not_false, Bool.true_and, v0, BitVec.getLsbD_extractLsb',
        hge64, Bool.false_and, Bool.false_or, hv1_bit (b - P) hbp, show 64 + (b - P) = 64 + b - P by omega]
  · have hge64 : ¬ (64 - P + b < 64) := by omega
    have hgeP : ¬ (b < P) := by omega
    have hbp : b - P < 64 := by omega
    simp only [h59, decide_false, Bool.false_and, hgeP, Bool.not_false, Bool.true_and,
      v0, BitVec.getLsbD_extractLsb', hge64, Bool.false_or, hv1_bit (b - P) hbp]
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le (mid ++ lo96).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

private theorem hmsg_lo_reconstruct (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (hqHi : qHi < 18) (q : Fin 19) :
    let t1 : Word := lo96.extractLsb' 0 64
    (((t1 <<< 21) >>> 21) ||| (BitVec.ofNat 64 qHi <<< 43)) = (mkHMsgNodeM lo96 mid6 qHi q).1 := by
  intro t1
  unfold mkHMsgNodeM; dsimp only
  have hlo43 : ((t1 <<< 21) >>> 21) = ((mid6 ++ lo96).extractLsb' 0 43).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [t1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h43 : b < 43
    · simp [h43, show 21 + b < 64 by omega, show ¬ (21 + b < 21) by omega, show 21 + b - 21 = b by omega,
        show b < 96 by omega, show b < 64 by omega]
    · simp [h43, show ¬ (21 + b < 64) by omega]
  rw [hlo43]
  set qLo := (mid6 ++ lo96).extractLsb' 0 43
  have hlt64 : qLo.toNat + 2 ^ 43 * (qHi % 18) < 2 ^ 64 := by have := qLo.isLt; omega
  have hqLo_eq : qLo.zeroExtend 64 = BitVec.ofNat 64 qLo.toNat := BitVec.eq_of_toNat_eq (by simp [BitVec.zeroExtend])
  rw [hqLo_eq, bv_or_shift_eq_add qLo.isLt (by decide) (by omega), Nat.mod_eq_of_lt hqHi, Nat.mul_comm qHi (2 ^ 43)]

private theorem hmsg_hi_reconstruct (lo96 : BitVec 96) (mid6 : BitVec 6) (qHi : Nat) (q : Fin 19) :
    let t1 : Word := lo96.extractLsb' 0 64
    let t2 : Word := BitVec.ofNat 64 (lo96.extractLsb' 64 32).toNat ||| ((mid6.zeroExtend 64) <<< 32)
    ((t1 >>> 43) ||| (t2 <<< 21)) = (mkHMsgNodeM lo96 mid6 qHi q).2.1.zeroExtend 64 := by
  intro t1 t2
  have ht2_bit : ∀ k, k < 64 → t2.getLsbD k = (mid6 ++ lo96).getLsbD (64 + k) := fun k hk => by
    dsimp only [t2]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    by_cases h32 : k < 32
    · simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        show 64 + k < 96 by omega, ↓reduceIte]
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']; simp [h32]
    · have hf : (lo96.extractLsb' 64 32).toNat.testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le (lo96.extractLsb' 64 32).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h32, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        show ¬ (64 + k < 96) by omega, ↓reduceIte, show k - 32 < 64 by omega, decide_true,
        show 64 + k - 96 = k - 32 by omega, hf]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkHMsgNodeM
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  by_cases h59 : b < 59
  · simp only [h59, decide_true, Bool.true_and]
    by_cases h21 : b < 21
    · simp only [h21, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, t1,
        BitVec.getLsbD_extractLsb', show 43 + b < 64 by omega, Nat.zero_add, BitVec.getLsbD_append,
        show 43 + b < 96 by omega, ↓reduceIte, Bool.true_and]
    · simp only [h21, decide_false, Bool.not_false, Bool.true_and, t1, BitVec.getLsbD_extractLsb',
        show ¬ (43 + b < 64) by omega, Bool.false_and, Bool.false_or,
        ht2_bit (b - 21) (by omega), show 64 + (b - 21) = 43 + b by omega]
  · simp only [h59, decide_false, Bool.false_and, show ¬ (b < 21) by omega, Bool.not_false, Bool.true_and,
      t1, BitVec.getLsbD_extractLsb', show ¬ (43 + b < 64) by omega, Bool.false_or,
      ht2_bit (b - 21) (by omega)]
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le (mid6 ++ lo96).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

/-! ### Phase 3 Symbolic Blocks (`VF_CODE_unpack_sig[167..289]`) -/

private theorem usSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_unpack_sig.drop off).take len)
    (hlen : off + len ≤ VF_CODE_unpack_sig.length) :
    CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_unpack_sig off len hlen

private def usBlkC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 167).take 2
private def usBlkC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 170).take 3
private def usBlkC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 174).take 3
private def usBlkC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 178).take 8

private def usBlkMInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 186).take 2
private def usBlkMChk5 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 188).take 3
private def usBlkMHit5 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 191).take 2
private def usBlkMChk15 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 193).take 2
private def usBlkMHit15 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 195).take 2
private def usBlkMChk25 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 197).take 2
private def usBlkMHit25 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 199).take 2
private def usBlkMChk34 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 201).take 2
private def usBlkMHit34 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 203).take 2
private def usBlkMChk41 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 205).take 2

private def usBlkMU1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 207).take 2
private def usBlkMU2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 210).take 3
private def usBlkMU3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 214).take 3
private def usBlkMU4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 218).take 6

private def usBlkMC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 224).take 2
private def usBlkMC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 227).take 3
private def usBlkMC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 231).take 4
private def usBlkMC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 236).take 18

private def usBlkMH1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 254).take 2
private def usBlkMH2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 257).take 3
private def usBlkMH3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 261).take 3
private def usBlkMH4a : List (BitVec 32) := (VF_CODE_unpack_sig.drop 265).take 7
private def usBlkMH4b : List (BitVec 32) := (VF_CODE_unpack_sig.drop 272).take 12

private def usBlkMNext : List (BitVec 32) := (VF_CODE_unpack_sig.drop 284).take 3
private def usBlkValidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 287).take 2
private def usBlkInvalidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 289).take 1

shrincs_block usSymC1 := symRun {} usBlkC1 0x1000#64 4
shrincs_block usSymC2 := symRun {} usBlkC2 0x1000#64 5
shrincs_block usSymC3 := symRun {} usBlkC3 0x1000#64 5
shrincs_block usSymC4 := symRun {} usBlkC4 0x1000#64 12

shrincs_block usSymMInit := symRun {} usBlkMInit 0x1000#64 4
shrincs_block usSymMChk5 := symRun {} usBlkMChk5 0x1000#64 5
shrincs_block usSymMHit5 := symRun {} usBlkMHit5 0x1000#64 4
shrincs_block usSymMChk15 := symRun {} usBlkMChk15 0x1000#64 4
shrincs_block usSymMHit15 := symRun {} usBlkMHit15 0x1000#64 4
shrincs_block usSymMChk25 := symRun {} usBlkMChk25 0x1000#64 4
shrincs_block usSymMHit25 := symRun {} usBlkMHit25 0x1000#64 4
shrincs_block usSymMChk34 := symRun {} usBlkMChk34 0x1000#64 4
shrincs_block usSymMHit34 := symRun {} usBlkMHit34 0x1000#64 4
shrincs_block usSymMChk41 := symRun {} usBlkMChk41 0x1000#64 4

shrincs_block usSymMU1 := symRun {} usBlkMU1 0x1000#64 4
shrincs_block usSymMU2 := symRun {} usBlkMU2 0x1000#64 5
shrincs_block usSymMU3 := symRun {} usBlkMU3 0x1000#64 5
shrincs_block usSymMU4 := symRun {} usBlkMU4 0x1000#64 10

shrincs_block usSymMC1 := symRun {} usBlkMC1 0x1000#64 4
shrincs_block usSymMC2 := symRun {} usBlkMC2 0x1000#64 5
shrincs_block usSymMC3 := symRun {} usBlkMC3 0x1000#64 6
shrincs_block usSymMC4 := symRun {} usBlkMC4 0x1000#64 22

shrincs_block usSymMH1 := symRun {} usBlkMH1 0x1000#64 4
shrincs_block usSymMH2 := symRun {} usBlkMH2 0x1000#64 5
shrincs_block usSymMH3 := symRun {} usBlkMH3 0x1000#64 5
shrincs_block usSymMH4a := symRun {} usBlkMH4a 0x1000#64 10
shrincs_block usSymMH4b := symRun {} usBlkMH4b 0x1000#64 16

shrincs_block usSymMNext := symRun {} usBlkMNext 0x1000#64 5
shrincs_block usSymValidDone := symRun {} usBlkValidDone 0x1000#64 4
shrincs_block usSymInvalidDone := symRun {} usBlkInvalidDone 0x1000#64 3

private theorem usIndepC1 : allPcIndep usBlkC1 = true := by decide
private theorem usIndepC2 : allPcIndep usBlkC2 = true := by decide
private theorem usIndepC3 : allPcIndep usBlkC3 = true := by decide
private theorem usIndepC4 : allPcIndep usBlkC4 = true := by decide
private theorem usIndepMInit : allPcIndep usBlkMInit = true := by decide
private theorem usIndepMChk5 : allPcIndep usBlkMChk5 = true := by decide
private theorem usIndepMHit5 : allPcIndep usBlkMHit5 = true := by decide
private theorem usIndepMChk15 : allPcIndep usBlkMChk15 = true := by decide
private theorem usIndepMHit15 : allPcIndep usBlkMHit15 = true := by decide
private theorem usIndepMChk25 : allPcIndep usBlkMChk25 = true := by decide
private theorem usIndepMHit25 : allPcIndep usBlkMHit25 = true := by decide
private theorem usIndepMChk34 : allPcIndep usBlkMChk34 = true := by decide
private theorem usIndepMHit34 : allPcIndep usBlkMHit34 = true := by decide
private theorem usIndepMChk41 : allPcIndep usBlkMChk41 = true := by decide
private theorem usIndepMU1 : allPcIndep usBlkMU1 = true := by decide
private theorem usIndepMU2 : allPcIndep usBlkMU2 = true := by decide
private theorem usIndepMU3 : allPcIndep usBlkMU3 = true := by decide
private theorem usIndepMU4 : allPcIndep usBlkMU4 = true := by decide
private theorem usIndepMC1 : allPcIndep usBlkMC1 = true := by decide
private theorem usIndepMC2 : allPcIndep usBlkMC2 = true := by decide
private theorem usIndepMC3 : allPcIndep usBlkMC3 = true := by decide
private theorem usIndepMC4 : allPcIndep usBlkMC4 = true := by decide
private theorem usIndepMH1 : allPcIndep usBlkMH1 = true := by decide
private theorem usIndepMH2 : allPcIndep usBlkMH2 = true := by decide
private theorem usIndepMH3 : allPcIndep usBlkMH3 = true := by decide
private theorem usIndepMH4a : allPcIndep usBlkMH4a = true := by decide
private theorem usIndepMH4b : allPcIndep usBlkMH4b = true := by decide
private theorem usIndepMNext : allPcIndep usBlkMNext = true := by decide
private theorem usIndepValidDone : allPcIndep usBlkValidDone = true := by decide
private theorem usIndepInvalidDone : allPcIndep usBlkInvalidDone = true := by decide

private theorem usMemNilC1 : usSymC1.res.st.mem = [] := rfl
private theorem usMemNilC3 : usSymC3.res.st.mem = [] := rfl
private theorem usMemNilMInit : usSymMInit.res.st.mem = [] := rfl
private theorem usMemNilMChk5 : usSymMChk5.res.st.mem = [] := rfl
private theorem usMemNilMHit5 : usSymMHit5.res.st.mem = [] := rfl
private theorem usMemNilMChk15 : usSymMChk15.res.st.mem = [] := rfl
private theorem usMemNilMHit15 : usSymMHit15.res.st.mem = [] := rfl
private theorem usMemNilMChk25 : usSymMChk25.res.st.mem = [] := rfl
private theorem usMemNilMHit25 : usSymMHit25.res.st.mem = [] := rfl
private theorem usMemNilMChk34 : usSymMChk34.res.st.mem = [] := rfl
private theorem usMemNilMHit34 : usSymMHit34.res.st.mem = [] := rfl
private theorem usMemNilMChk41 : usSymMChk41.res.st.mem = [] := rfl
private theorem usMemNilMU1 : usSymMU1.res.st.mem = [] := rfl
private theorem usMemNilMU3 : usSymMU3.res.st.mem = [] := rfl
private theorem usMemNilMC1 : usSymMC1.res.st.mem = [] := rfl
private theorem usMemNilMH1 : usSymMH1.res.st.mem = [] := rfl
private theorem usMemNilMNext : usSymMNext.res.st.mem = [] := rfl
private theorem usMemNilValidDone : usSymValidDone.res.st.mem = [] := rfl
private theorem usMemNilInvalidDone : usSymInvalidDone.res.st.mem = [] := rfl

/-! ### `us_chain_loop` (`[167..185]`, 136 chain nodes) -/

private theorem us_chain_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 1014)
    (hallMid : allMid = (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1088) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 (4 * i) →
      ∃ t,
        Steps verifyImage s (155 * rem) (155 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 186) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2040) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = 544#64 ∧
        (∀ k : Fin N_CHAIN, i ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val)) = (sigChainNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 8)) = (sigChainNode (decodeSig raw) k).2.1.zeroExtend 64) ∧
        (∀ k : Fin N_NODES, t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw hmid h8 h9 h18 h19 h20
    have hi_lt : i < N_CHAIN := by omega
    have hi136 : i < 136 := hi_lt
    -- 1. `[167..168]` + `[169]` `load_le_bytes(s0, 8)`
    have hst1 := symRun_reloc usSymC1 usIndepC1 (usSub 167 2 usBlkC1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymC1.res, Oblig.all])
    set s1 := usSymC1.res.st.toState s (usSymC1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 167)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 169) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilC1 s _
    have hfJ1 : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 724)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 169 0xd2dff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfJ1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 724))) with hs2
    have hs2_pc : s2.pc = 0x16b4#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 170) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstL1, hs3_pc, hs3_10, hregL1, hmemL1⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 15 * i)) 8
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymC1.res, RegFile.get, E.eval, BinOp.eval, h8, BitVec.add_zero])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymC1.res, RegFile.get, E.eval, BinOp.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 170) := by rw [hs3_pc]; decide
    have hraw2 : readBuffer s2 80 SIG_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
    have hs3_10_val : s3.getReg .x10 = raw.extractLsb' (120 * i) 64 := by
      rw [hs3_10, bv_ofNat_toNat_of_lt (by omega),
        readBuffer_slice_eq' s2 80 (15 * i) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw2]
      apply BitVec.eq_of_toNat_eq; simp [show 8 * (15 * i) = 120 * i by omega]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregL1 .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregL1 .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    -- 2. `[170..172]` + `[173]` `load_le_bytes(s0+8, 7)`
    have hobl2 : usSymC2.res.obligs s3 := by
      simp only [Result.obligs, usSymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc usSymC2 usIndepC2 (usSub 170 3 usBlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := usSymC2.res.st.toState s3 (usSymC2.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 173) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymC2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x10, .x11] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8)] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8) (by simp)
      simp only [usSymC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs4_lo : s4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = raw.extractLsb' (120 * i) 64 := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymC2.res, memEval, Addr.eval, E.eval, hs3_9, BitVec.add_zero, ↓reduceIte, hs3_10_val]
    have hfJ2 : fetch verifyImage s4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 740)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 173 0xd1dff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfJ2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 740))) with hs5
    have hs5_pc : s5.pc = 0x16b4#64 := by change s4.pc + _ = _; rw [hs4_pc]; decide
    have hs5_ra : s5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs5, jal_getReg_x1, hs4_pc]; decide
    obtain ⟨s6, hstL2, hs6_pc, hs6_10, hregL2, hmemL2⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s5 hs5_pc (BitVec.ofNat 64 (80 + 15 * i + 8)) 7
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [usSymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add])
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp [usSymC2.res, RegFile.get, E.eval, BinOp.eval])
    rw [hs5_ra] at hs6_pc
    have hs6_pc' : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs6_pc]; decide
    have hraw5 : readBuffer s5 80 SIG_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      unfold MachineState.getByte
      rw [hs5, jal_getMem, hmem2 _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
        simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega),
        hmemL1, hs2, jal_getMem, hmem1]
    have hs6_10_val : s6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hs6_10, bv_ofNat_toNat_of_lt (by omega),
        show 80 + 15 * i + 8 = 80 + (15 * i + 8) by omega,
        readBuffer_slice_eq' s5 80 (15 * i + 8) 7 SIG_BYTES (by unfold SIG_BYTES; omega), hraw5]
      rw [show 8 * (15 * i + 8) = 120 * i + 64 by omega]
    -- 3. `[174..176]` + `[177]` `bit_get(s4, 4)`
    have hst3 := symRun_reloc usSymC3 usIndepC3 (usSub 174 3 usBlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, usSymC3.res, Oblig.all])
    set s7 := usSymC3.res.st.toState s6 (usSymC3.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 177) := by
      rw [hs7, SymState.toState_pc]; simp only [usSymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11, .x21] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilC3 s6 _
    have hfJ3 : fetch verifyImage s7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 840)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 177 0xcb9ff0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfJ3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 840))) with hs8
    have hs8_pc : s8.pc = 0x1660#64 := by change s7.pc + _ = _; rw [hs7_pc]; decide
    have hs8_ra : s8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 178) := by rw [hs8, jal_getReg_x1, hs7_pc]; decide
    have hmid8 : MidBufHolds s8 (allMid.zeroExtend 1088) := fun b hb => by
      have h1 : s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
        unfold MachineState.getByte
        rw [hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem,
          hmem2 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [alignToDword_toNat]; simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hmemL1, hs2, jal_getMem, hmem1]
      rw [h1]; exact hmid b hb
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (4 * i) := by
      rw [hregL2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregL1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    obtain ⟨s9, hstBG, hs9_pc, hs9_10, hregBG, hmemBG⟩ :=
      bitGet_spec codeAt_VF_bit_get s8 hs8_pc (allMid.zeroExtend 1088) hmid8 (4 * i) 4
        (by omega) (by decide) (by decide)
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [usSymC3.res, RegFile.get, E.eval, BinOp.eval, hs6_20, BitVec.add_zero])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp [usSymC3.res, RegFile.get, E.eval, BinOp.eval])
    rw [hs8_ra] at hs9_pc
    have hs9_pc' : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 178) := by rw [hs9_pc]; decide
    have hs9_10_val : s9.getReg .x10 = (allMid.extractLsb' (4 * i) 4).zeroExtend 64 := by
      rw [hs9_10]; apply congrArg (BitVec.zeroExtend 64)
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show 4 * i + b < 1088 by omega]
    -- 4. `[178..185]` merge, store `8(s1)`, advance pointers & loop
    have hs9_8 : s9.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregBG .x8 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x8 (by decide),
        hregL2 .x8 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x8 (by decide), hs3_8]
    have hs9_9 : s9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregBG .x9 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x9 (by decide),
        hregL2 .x9 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x9 (by decide), hs3_9]
    have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregBG .x18 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x18 (by decide),
        hregL2 .x18 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x18 (by decide),
        hregL1 .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x18 (by decide), h18]
    have hs9_19 : s9.getReg .x19 = BitVec.ofNat 64 N_CHAIN := by
      rw [hregBG .x19 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x19 (by decide),
        hregL2 .x19 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x19 (by decide),
        hregL1 .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x19 (by decide), h19]
    have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 (4 * i) := by
      rw [hregBG .x20 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x20 (by decide), hs6_20]
    have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hregBG .x21 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
      simp only [usSymC3.res, RegFile.get, E.eval, BinOp.eval, hs6_10_val, BitVec.add_zero]
    have hobl4 : usSymC4.res.obligs s9 := by
      simp only [Result.obligs, usSymC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs9_9,
        and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst4 := symRun_reloc usSymC4 usIndepC4 (usSub 178 8 usBlkC4 rfl (by decide)) s9 hs9_pc' hobl4
    set s10 := usSymC4.res.st.toState s9 (usSymC4.res.pc.eval s9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 178)) - 0x1000#64)) with hs10
    have hreg4 : RegsPreserved [.x8, .x9, .x10, .x18, .x20, .x21] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmem4 : MemEqOutside [(ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16)] s9 s10 := by
      rw [hs10]; apply SymState.memEqOutside s9 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16) (by simp)
      simp only [usSymC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs9_9] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hreg010 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s s10 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, jal_getReg_ne _ _ _ hr1,
        hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs5, jal_getReg_ne _ _ _ hr1,
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem010 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * (i + 1))] s s10 := fun a ha => by
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * (i + 1)) (by simp)
      rw [hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem,
        hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemL1, hs2, jal_getMem, hmem1]
    have hq_pres : ∀ k : Fin N_NODES, s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k => by
      have hk := k.isLt; unfold N_NODES at hk
      rw [hmem4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, BitVec.toNat_add]; omega),
        hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem,
        hmem2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, BitVec.toNat_add]; omega),
        hmemL1, hs2, jal_getMem, hmem1]
    have hcn_eq : sigChainNode (decodeSig raw) ⟨i, hi_lt⟩ =
        mkNodeC ((raw.extractLsb' 0 16320).extractLsb' (120 * i) 120)
                ((allMid.extractLsb' 0 544).extractLsb' (4 * i) 4)
                ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ i) % 19, Nat.mod_lt _ (by decide)⟩ := by
      rw [decodeSig_eq_sigFromNodes raw, sigChainNode_sigFromNodes, hallMid]
    have hs10_cnode :
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = (sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).1 ∧
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = (sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      rw [hcn_eq]; unfold mkNodeC; dsimp only
      constructor
      · rw [hmem4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem, hs4_lo]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show b < 120 by omega, show 120 * i + b < 16320 by omega]
      · have ha8 : ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
        rw [ha8, hs10, SymState.toState_getMem]
        simp only [usSymC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9_9, hs9_21, hs9_10_val,
          show (56#64 : Word).toNat % 64 = 56 from rfl, ↓reduceIte]
        rw [chain_hi_reconstruct]
        apply congrArg (BitVec.zeroExtend 64)
        apply congrArg₂ (· ++ ·)
        · apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 4 * i + b < 544 by omega]
        · apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 120 by omega, show 120 * i + (64 + b) < 16320 by omega,
            show 120 * i + 64 + b < 16320 by omega, show 120 * i + (64 + b) = 120 * i + 64 + b by omega]
    have hst010 : Steps verifyImage s 155 155 s10 :=
      Steps.of_eq (((((((((hst1.trans hstJ1).trans hstL1).trans hst2).trans hstJ2).trans hstL2).trans hst3).trans hstJ3).trans hstBG).trans hst4)
        (by simp [usSymC1.res, usSymC2.res, usSymC3.res, usSymC4.res])
        (by simp [usSymC1.res, usSymC2.res, usSymC3.res, usSymC4.res])
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 N_CHAIN) = decide (i + 1 < N_CHAIN) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    cases m with
    | zero =>
      have hi135 : i = 135 := by unfold N_CHAIN at hi; omega
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 186) := by
        rw [hs10, SymState.toState_pc]; simp only [usSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show ¬ (i + 1 < N_CHAIN) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s10, by simpa using hst010, hs10_pc,
        by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_8, bv_ofNat_add]; subst hi135; rfl,
        by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_9, BitVec.add_assoc, bv_ofNat_add]; subst hi135; rfl,
        by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_20, bv_ofNat_add]; subst hi135; rfl,
        ?_, hq_pres, hreg010, by subst hi135; simpa [N_CHAIN] using hmem010⟩
      intro k hk
      have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; have := k.isLt; unfold N_CHAIN at this hi; omega)
      rw [hkeq]; exact hs10_cnode
    | succ m' =>
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) := by
        rw [hs10, SymState.toState_pc]; simp only [usSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show i + 1 < N_CHAIN by omega, decide_true, ↓reduceIte]
        decide
      have hraw10 : readBuffer s10 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        unfold MachineState.getByte
        rw [hmem010 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
      have hmid10 : MidBufHolds s10 (allMid.zeroExtend 1088) := fun b hb => by
        have h1 : s10.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
          unfold MachineState.getByte
          rw [hmem010 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [alignToDword_toNat]; simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        rw [h1]; exact hmid b hb
      obtain ⟨t, hstT, htpc, ht8, ht9, ht20, htcn, htq, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s10 hs10_pc hraw10 hmid10
          (by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_8, bv_ofNat_add]; rw [show 80 + 15 * i + 15 = 80 + 15 * (i + 1) by omega])
          (by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_9, BitVec.add_assoc, bv_ofNat_add]; congr 1)
          (by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_18, bv_ofNat_add])
          (by rw [hreg4 .x19 (by decide), hs9_19])
          (by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_20, bv_ofNat_add]; rw [show 4 * i + 4 = 4 * (i + 1) by omega])
      refine ⟨t, Steps.of_eq (hst010.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ht20, ?_,
        fun k => (htq k).trans (hq_pres k),
        hreg010.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htcn k hgt
        · have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hkeq]
          constructor
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_cnode.1
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_cnode.2
      · refine (hmem010.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega

/-! ### `us_merkle_dispatch` (`[188..206]`) and `us_merkle_loop` (`[188..286]`) -/

private theorem us_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 188))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 11 ∧
      Steps verifyImage s st st t ∧
      t.pc = (if j = 41 then VF_US_BASE + BitVec.ofNat 64 (4 * 254)
              else if merkleCarryP j = 0 then VF_US_BASE + BitVec.ofNat 64 (4 * 207)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 224)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (merkleCarryP j) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj42 : j < 42 := hj
  have hst1 := symRun_reloc usSymMChk5 usIndepMChk5 (usSub 188 3 usBlkMChk5 rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymMChk5.res, Oblig.all])
  set s1 := usSymMChk5.res.st.toState s (usSymMChk5.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMChk5 s _
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg1 .x18 (by decide), h18]
  by_cases h5 : j = 5
  · subst h5
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 191) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMChk5.res, E.eval, CmpOp.eval, h18]; decide
    have hstH := symRun_reloc usSymMHit5 usIndepMHit5 (usSub 191 2 usBlkMHit5 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, usSymMHit5.res, Oblig.all])
    set s2 := usSymMHit5.res.st.toState s1 (usSymMHit5.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 191)) - 0x1000#64)) with hs2
    refine ⟨_, s2, by simp [usSymMChk5.res, usSymMHit5.res],
      Steps.of_eq (hst1.trans hstH) rfl (by simp [usSymMChk5.res, usSymMHit5.res]),
      by rw [hs2, SymState.toState_pc]; simp only [usSymMHit5.res, E.eval]; decide,
      by rw [hs2, SymState.toState_getReg]; simp [usSymMHit5.res, RegFile.get, E.eval, merkleCarryP],
      hreg1.trans (SymState.regsPreserved (clob := [.x21]) (by decide) s1 _) (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide),
      fun a => (SymState.memEq_of_nil usMemNilMHit5 s1 _ a).trans (hmem1 a)⟩
  · have hbne5 : (BitVec.ofNat 64 j != 5#64) = true := bne_iff_ne.mpr (fun heq => h5 (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 193) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMChk5.res, E.eval, CmpOp.eval, h18, hbne5, ↓reduceIte]; decide
    have hst2 := symRun_reloc usSymMChk15 usIndepMChk15 (usSub 193 2 usBlkMChk15 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, usSymMChk15.res, Oblig.all])
    set s2 := usSymMChk15.res.st.toState s1 (usSymMChk15.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 193)) - 0x1000#64)) with hs2
    have hreg2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilMChk15 s1 _
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg2 .x18 (by decide), hs1_18]
    by_cases h15 : j = 15
    · subst h15
      have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 195) := by
        rw [hs2, SymState.toState_pc]; simp only [usSymMChk15.res, E.eval, CmpOp.eval, hs1_18]; decide
      have hstH := symRun_reloc usSymMHit15 usIndepMHit15 (usSub 195 2 usBlkMHit15 rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, usSymMHit15.res, Oblig.all])
      set s3 := usSymMHit15.res.st.toState s2 (usSymMHit15.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 195)) - 0x1000#64)) with hs3
      refine ⟨_, s3, by simp [usSymMChk5.res, usSymMChk15.res, usSymMHit15.res],
        Steps.of_eq ((hst1.trans hst2).trans hstH) rfl (by simp [usSymMChk5.res, usSymMChk15.res, usSymMHit15.res]),
        by rw [hs3, SymState.toState_pc]; simp only [usSymMHit15.res, E.eval]; decide,
        by rw [hs3, SymState.toState_getReg]; simp [usSymMHit15.res, RegFile.get, E.eval, merkleCarryP],
        (hreg1.trans hreg2 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
          (SymState.regsPreserved (clob := [.x21]) (by decide) s2 _) (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide),
        fun a => ((SymState.memEq_of_nil usMemNilMHit15 s2 _ a).trans (hmem2 a)).trans (hmem1 a)⟩
    · have hbne15 : (BitVec.ofNat 64 j != 15#64) = true := bne_iff_ne.mpr (fun heq => h15 (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
      have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 197) := by
        rw [hs2, SymState.toState_pc]; simp only [usSymMChk15.res, E.eval, CmpOp.eval, hs1_18, hbne15, ↓reduceIte]; decide
      have hst3 := symRun_reloc usSymMChk25 usIndepMChk25 (usSub 197 2 usBlkMChk25 rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, usSymMChk25.res, Oblig.all])
      set s3 := usSymMChk25.res.st.toState s2 (usSymMChk25.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hs3
      have hreg3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMChk25 s2 _
      have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg3 .x18 (by decide), hs2_18]
      by_cases h25 : j = 25
      · subst h25
        have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 199) := by
          rw [hs3, SymState.toState_pc]; simp only [usSymMChk25.res, E.eval, CmpOp.eval, hs2_18]; decide
        have hstH := symRun_reloc usSymMHit25 usIndepMHit25 (usSub 199 2 usBlkMHit25 rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, usSymMHit25.res, Oblig.all])
        set s4 := usSymMHit25.res.st.toState s3 (usSymMHit25.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 199)) - 0x1000#64)) with hs4
        refine ⟨_, s4, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMHit25.res],
          Steps.of_eq (((hst1.trans hst2).trans hst3).trans hstH) rfl (by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMHit25.res]),
          by rw [hs4, SymState.toState_pc]; simp only [usSymMHit25.res, E.eval]; decide,
          by rw [hs4, SymState.toState_getReg]; simp [usSymMHit25.res, RegFile.get, E.eval, merkleCarryP],
          ((hreg1.trans hreg2 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
            hreg3 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
            (SymState.regsPreserved (clob := [.x21]) (by decide) s3 _) (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide),
          fun a => (((SymState.memEq_of_nil usMemNilMHit25 s3 _ a).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
      · have hbne25 : (BitVec.ofNat 64 j != 25#64) = true := bne_iff_ne.mpr (fun heq => h25 (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
        have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 201) := by
          rw [hs3, SymState.toState_pc]; simp only [usSymMChk25.res, E.eval, CmpOp.eval, hs2_18, hbne25, ↓reduceIte]; decide
        have hst4 := symRun_reloc usSymMChk34 usIndepMChk34 (usSub 201 2 usBlkMChk34 rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, usSymMChk34.res, Oblig.all])
        set s4 := usSymMChk34.res.st.toState s3 (usSymMChk34.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 201)) - 0x1000#64)) with hs4
        have hreg4 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMChk34 s3 _
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg4 .x18 (by decide), hs3_18]
        by_cases h34 : j = 34
        · subst h34
          have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 203) := by
            rw [hs4, SymState.toState_pc]; simp only [usSymMChk34.res, E.eval, CmpOp.eval, hs3_18]; decide
          have hstH := symRun_reloc usSymMHit34 usIndepMHit34 (usSub 203 2 usBlkMHit34 rfl (by decide)) s4 hs4_pc
            (by simp [Result.obligs, usSymMHit34.res, Oblig.all])
          set s5 := usSymMHit34.res.st.toState s4 (usSymMHit34.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 203)) - 0x1000#64)) with hs5
          refine ⟨_, s5, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMHit34.res],
            Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hstH) rfl (by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMHit34.res]),
            by rw [hs5, SymState.toState_pc]; simp only [usSymMHit34.res, E.eval]; decide,
            by rw [hs5, SymState.toState_getReg]; simp [usSymMHit34.res, RegFile.get, E.eval, merkleCarryP],
            (((hreg1.trans hreg2 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              hreg3 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              hreg4 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              (SymState.regsPreserved (clob := [.x21]) (by decide) s4 _) (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide),
            fun a => ((((SymState.memEq_of_nil usMemNilMHit34 s4 _ a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
        · have hbne34 : (BitVec.ofNat 64 j != 34#64) = true := bne_iff_ne.mpr (fun heq => h34 (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
          have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 205) := by
            rw [hs4, SymState.toState_pc]; simp only [usSymMChk34.res, E.eval, CmpOp.eval, hs3_18, hbne34, ↓reduceIte]; decide
          have hst5 := symRun_reloc usSymMChk41 usIndepMChk41 (usSub 205 2 usBlkMChk41 rfl (by decide)) s4 hs4_pc
            (by simp [Result.obligs, usSymMChk41.res, Oblig.all])
          set s5 := usSymMChk41.res.st.toState s4 (usSymMChk41.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 205)) - 0x1000#64)) with hs5
          have hreg5 : RegsPreserved [.x5] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMChk41 s4 _
          have hcp0 : merkleCarryP j = 0 := by unfold merkleCarryP; simp [h5, h15, h25, h34]
          have hregAll : RegsPreserved [.x5, .x21] s s5 :=
            (((hreg1.trans hreg2 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              hreg3 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              hreg4 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)).trans
              hreg5 (fun _ h => h) (fun r hr => by simp at hr; subst hr; decide)
          have hmemAll : ∀ a, s5.getMem a = s.getMem a := fun a =>
            ((((hmem5 a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)
          have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (merkleCarryP j) := by
            rw [hreg5 .x21 (by decide), hreg4 .x21 (by decide), hreg3 .x21 (by decide), hreg2 .x21 (by decide), hs1, SymState.toState_getReg]
            simp [usSymMChk5.res, RegFile.get, E.eval, hcp0]
          by_cases h41 : j = 41
          · subst h41
            refine ⟨_, s5, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMChk41.res],
              Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) rfl (by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMChk41.res]),
              by rw [hs5, SymState.toState_pc]; simp only [usSymMChk41.res, E.eval, CmpOp.eval, hs4_18]; decide,
              hs5_21, hregAll, hmemAll⟩
          · have hbeq41 : (BitVec.ofNat 64 j == 41#64) = false := beq_false_of_ne (fun heq => h41 (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
            refine ⟨_, s5, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMChk41.res],
              Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) rfl (by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMChk41.res]),
              by rw [hs5, SymState.toState_pc]; simp only [usSymMChk41.res, E.eval, CmpOp.eval, hs4_18, hbeq41, h41, hcp0, ↓reduceIte, Bool.false_eq_true]; decide,
              hs5_21, hregAll, hmemAll⟩

private theorem decodeMerkleNode_uncarried (raw : Bytes SIG_BYTES) (allMid : BitVec 1014)
    (hallMid : allMid = (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968)
    (j : Fin N_MERKLE) (hcp : merkleCarryP j.val = 0) (h41 : j.val ≠ 41) :
    (sigMerkleNode (decodeSig raw) j).1 = raw.extractLsb' (8 * merkleByteOff j.val) 64 ∧
    (sigMerkleNode (decodeSig raw) j).2.1 =
      allMid.extractLsb' (merkleBitOff j.val) 11 ++ raw.extractLsb' (8 * (merkleByteOff j.val + 8)) 48 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq : j.val ≠ 5 ∧ j.val ≠ 15 ∧ j.val ≠ 25 ∧ j.val ≠ 34 := by
    unfold merkleCarryP at hcp; split_ifs at hcp; omega
  have hsm : sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16320 4624) (allMid.extractLsb' 544 470)
        ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18)
        (fun k => ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩) j := by
    rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, hallMid]
  rw [hsm]; unfold decodeMerkleNode merkleByteOff merkleBitOff
  set bOff := if j.val ≤ 5 then 2040 + 14 * j.val else if j.val ≤ 15 then 2122 + 14 * (j.val - 6) else if j.val ≤ 25 then 2260 + 14 * (j.val - 16) else if j.val ≤ 34 then 2398 + 14 * (j.val - 26) else if j.val ≤ 41 then 2522 + 14 * (j.val - 35) else 2618
  set mOff := if j.val ≤ 5 then 544 + 11 * j.val else if j.val ≤ 15 then 613 + 11 * (j.val - 6) else if j.val ≤ 25 then 726 + 11 * (j.val - 16) else if j.val ≤ 34 then 839 + 11 * (j.val - 26) else if j.val ≤ 41 then 942 + 11 * (j.val - 35) else 1014
  have hmk : ∀ (loBase midBase : Nat),
      loBase + 112 ≤ 4624 → midBase + 11 ≤ 470 →
      16320 + loBase = 8 * bOff → 544 + midBase = mOff →
      (mkNodeM ((raw.extractLsb' 16320 4624).extractLsb' loBase 112)
               ((allMid.extractLsb' 544 470).extractLsb' midBase 11)
               ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩).1 =
        raw.extractLsb' (8 * bOff) 64 ∧
      (mkNodeM ((raw.extractLsb' 16320 4624).extractLsb' loBase 112)
               ((allMid.extractLsb' 544 470).extractLsb' midBase 11)
               ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩).2.1 =
        allMid.extractLsb' mOff 11 ++ raw.extractLsb' (8 * (bOff + 8)) 48 := by
    intro loBase midBase hlo hmid hloEq hmidEq
    unfold mkNodeM; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show b < 112 by omega, show loBase + b < 4624 by omega,
        show 16320 + (loBase + b) = 8 * bOff + b by omega]
    · have hmEq : (allMid.extractLsb' 544 470).extractLsb' midBase 11 = allMid.extractLsb' mOff 11 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show midBase + b < 470 by omega,
          show 544 + (midBase + b) = mOff + b by omega]
      have hlEq : ((raw.extractLsb' 16320 4624).extractLsb' loBase 112).extractLsb' 64 48 = raw.extractLsb' (8 * (bOff + 8)) 48 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 112 by omega, show loBase + (64 + b) < 4624 by omega,
          show 16320 + (loBase + (64 + b)) = 8 * (bOff + 8) + b by omega]
      rw [hmEq, hlEq]
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  by_cases h0 : j.val < 5
  · simp only [h0, ↓reduceDIte]
    rw [hnest _ 0 560 _ 112 (by omega), hnest _ 0 55 _ 11 (by omega), Nat.zero_add, Nat.zero_add]
    exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
  · by_cases h2 : j.val < 15
    · simp only [h0, hneq.1, h2, ↓reduceDIte]
      rw [hnest _ 656 1008 _ 112 (by omega), hnest _ 69 99 _ 11 (by omega)]
      exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
    · by_cases h4 : j.val < 25
      · simp only [h0, hneq.1, h2, hneq.2.1, h4, ↓reduceDIte]
        rw [hnest _ 1760 1008 _ 112 (by omega), hnest _ 182 99 _ 11 (by omega)]
        exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
      · by_cases h6 : j.val < 34
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, ↓reduceDIte]
          rw [hnest _ 2864 896 _ 112 (by omega), hnest _ 295 88 _ 11 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
        · have h8 : j.val < 41 := by omega
          simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, hneq.2.2.2, h8, ↓reduceDIte]
          rw [hnest _ 3856 672 _ 112 (by omega), hnest _ 398 66 _ 11 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)

private theorem decodeMerkleNode_carried (raw : Bytes SIG_BYTES) (allMid : BitVec 1014)
    (hallMid : allMid = (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968)
    (j : Fin N_MERKLE) (hcp : merkleCarryP j.val ≠ 0) :
    sigMerkleNode (decodeSig raw) j =
      mkCarriedNodeM (merkleCarryP j.val) (raw.extractLsb' (8 * merkleByteOff j.val) 96)
        (allMid.extractLsb' (merkleBitOff j.val) (27 - merkleCarryP j.val))
        ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hsm : sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16320 4624) (allMid.extractLsb' 544 470)
        ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18)
        (fun k => ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩) j := by
    rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, hallMid]
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [hsm]; unfold decodeMerkleNode
  rcases j with ⟨jv, hjv⟩; dsimp only at hcp ⊢
  have hcases : jv = 5 ∨ jv = 15 ∨ jv = 25 ∨ jv = 34 := by
    unfold merkleCarryP at hcp; split_ifs at hcp <;> simp_all
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [show merkleCarryP 5 = 13 by decide, show merkleByteOff 5 = 2110 by decide, show merkleBitOff 5 = 599 by decide,
      show ¬ (5 < 5) by decide, ↓reduceDIte]
    rw [hnest _ 16320 4624 560 96 (by decide), hnest _ 544 470 55 14 (by decide)]; rfl
  · simp only [show merkleCarryP 15 = 13 by decide, show merkleByteOff 15 = 2248 by decide, show merkleBitOff 15 = 712 by decide,
      show ¬ (15 < 5) by decide, show (15 : Nat) ≠ 5 by decide, show ¬ (15 < 15) by decide, ↓reduceDIte]
    rw [hnest _ 16320 4624 1664 96 (by decide), hnest _ 544 470 168 14 (by decide)]; rfl
  · simp only [show merkleCarryP 25 = 13 by decide, show merkleByteOff 25 = 2386 by decide, show merkleBitOff 25 = 825 by decide,
      show ¬ (25 < 5) by decide, show (25 : Nat) ≠ 5 by decide, show ¬ (25 < 15) by decide,
      show (25 : Nat) ≠ 15 by decide, show ¬ (25 < 25) by decide, ↓reduceDIte]
    rw [hnest _ 16320 4624 2768 96 (by decide), hnest _ 544 470 281 14 (by decide)]; rfl
  · simp only [show merkleCarryP 34 = 12 by decide, show merkleByteOff 34 = 2510 by decide, show merkleBitOff 34 = 927 by decide,
      show ¬ (34 < 5) by decide, show (34 : Nat) ≠ 5 by decide, show ¬ (34 < 15) by decide,
      show (34 : Nat) ≠ 15 by decide, show ¬ (34 < 25) by decide, show (34 : Nat) ≠ 25 by decide,
      show ¬ (34 < 34) by decide, ↓reduceDIte]
    rw [hnest _ 16320 4624 3760 96 (by decide), hnest _ 544 470 383 15 (by decide)]; rfl

private theorem decodeMerkleNode_hmsg (raw : Bytes SIG_BYTES) (allMid : BitVec 1014)
    (hallMid : allMid = (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968) :
    sigMerkleNode (decodeSig raw) ⟨41, by decide⟩ =
      mkHMsgNodeM (raw.extractLsb' (8 * merkleByteOff 41) 96)
        (allMid.extractLsb' (merkleBitOff 41) 6)
        ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18)
        ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 41)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hsm : sigMerkleNode (decodeSig raw) ⟨41, by decide⟩ =
      decodeMerkleNode (raw.extractLsb' 16320 4624) (allMid.extractLsb' 544 470)
        ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18)
        (fun k => ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩) ⟨41, by decide⟩ := by
    rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, hallMid]
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [hsm]; unfold decodeMerkleNode
  simp only [show ¬ (41 < 5) by decide, show (41 : Nat) ≠ 5 by decide, show ¬ (41 < 15) by decide,
    show (41 : Nat) ≠ 15 by decide, show ¬ (41 < 25) by decide, show (41 : Nat) ≠ 25 by decide,
    show ¬ (41 < 34) by decide, show (41 : Nat) ≠ 34 by decide, show ¬ (41 < 41) by decide, ↓reduceDIte,
    merkleByteOff, merkleBitOff]
  rw [hnest _ 16320 4624 4528 96 (by decide), hnest _ 544 470 464 6 (by decide)]
  simp only [show ¬ (41 ≤ 5) by decide, show ¬ (41 ≤ 15) by decide, show ¬ (41 ≤ 25) by decide,
    show ¬ (41 ≤ 34) by decide, show (41 : Nat) ≤ 41 by decide, ↓reduceIte,
    show 16320 + 4528 = 8 * (2522 + 14 * (41 - 35)) by decide, show 544 + 464 = 942 + 11 * (41 - 35) by decide]

private theorem us_merkle_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 1014)
    (hallMid : allMid = (BitVec.ofNat TOP_BITS ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)).extractLsb' 0 46 ++ raw.extractLsb' 20944 968) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 188) →
      s.getReg .x2 = US_SP_FRAME →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1088) →
      s.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) →
      ∃ st t,
        st ≤ 160 * rem ∧
        Steps verifyImage s st st t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 287) ∧
        (∀ k : Fin N_MERKLE, j ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val))) = (sigMerkleNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val) + 8)) = (sigMerkleNode (decodeSig raw) k).2.1.zeroExtend 64) ∧
        (∀ k : Fin N_NODES, t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hraw hmid hqm h8 h9 h18 h19 h20
    have hj_lt : j < N_MERKLE := by omega
    have hj42 : j < 42 := hj_lt
    have hbo_le := merkleByteOff_le j hj42
    have hbi_le := merkleBitOff_le j hj42
    -- 1. Dispatch (`[188..206]`)
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ := us_merkle_dispatch j hj_lt s hpc h18
    have hsD_2 : sD.getReg .x2 = US_SP_FRAME := by rw [hregD .x2 (by decide), h2]
    have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by rw [hregD .x8 (by decide), h8]
    have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
    have hsD_18 : sD.getReg .x18 = BitVec.ofNat 64 j := by rw [hregD .x18 (by decide), h18]
    have hsD_19 : sD.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by rw [hregD .x19 (by decide), h19]
    have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by rw [hregD .x20 (by decide), h20]
    have hrawD : readBuffer sD 80 SIG_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hmemD]
    have hmidD : MidBufHolds sD (allMid.zeroExtend 1088) := fun b hb => by
      have : sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
        unfold MachineState.getByte; rw [hmemD]
      rw [this]; exact hmid b hb
    -- 2. Body (`us_m_uncarried`, `us_m_carried`, or `us_m_hmsg`) -> `[284]`
    have hbody : ∃ stB sB,
        stB ≤ 146 ∧
        Steps verifyImage sD stB stB sB ∧
        sB.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 284) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (merkleBitOff (j + 1)) ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).1 ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8)) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).2.1.zeroExtend 64 ∧
        (∀ k : Fin N_NODES, sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x21, .x28, .x29, .x30] sD sB ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      by_cases h41 : j = 41
      · -- `H_MSG`-carried `auth[3][7]` (`[254..283]`)
        subst h41
        have hpcH : sD.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 254) := by simpa using hsD_pc
        -- `[254..255]` + `[256]` `load_le_bytes(s0, 8)`
        have hstH1 := symRun_reloc usSymMH1 usIndepMH1 (usSub 254 2 usBlkMH1 rfl (by decide)) sD hpcH
          (by simp [Result.obligs, usSymMH1.res, Oblig.all])
        set c1 := usSymMH1.res.st.toState sD (usSymMH1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 254)) - 0x1000#64)) with hc1
        have hc1_pc : c1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 256) := by
          rw [hc1, SymState.toState_pc]; simp only [usSymMH1.res, E.eval]; decide
        have hregH1 : RegsPreserved [.x10, .x11] sD c1 := SymState.regsPreserved (by decide) sD _
        have hmemH1 : ∀ a, c1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMH1 sD _
        have hfJ1 : fetch verifyImage c1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 1072)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 256 0xbd1ff0ef#32 rfl c1 hc1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 1072))) with hc2
        have hc2_pc : c2.pc = 0x16b4#64 := by change c1.pc + _ = _; rw [hc1_pc]; decide
        have hc2_ra : c2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 257) := by rw [hc2, jal_getReg_x1, hc1_pc]; decide
        obtain ⟨c3, hstL1, hc3_pc, hc3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c2 hc2_pc (BitVec.ofNat 64 (80 + merkleByteOff 41)) 8
            (by decide) (by decide) (by decide)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [usSymMH1.res, RegFile.get, E.eval, BinOp.eval, hsD_8, BitVec.add_zero])
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp [usSymMH1.res, RegFile.get, E.eval, BinOp.eval])
        rw [hc2_ra] at hc3_pc
        have hc3_pc' : c3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 257) := by rw [hc3_pc]; decide
        have hraw2 : readBuffer c2 80 SIG_BYTES = raw := by
          rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
          refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hc2, jal_getMem, hmemH1]
        have hc3_10_val : c3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff 41) 64 := by
          rw [hc3_10, bv_ofNat_toNat_of_lt (by decide),
            readBuffer_slice_eq' c2 80 (merkleByteOff 41) 8 SIG_BYTES (by decide), hraw2]
          apply BitVec.eq_of_toNat_eq; simp
        have hc3_2 : c3.getReg .x2 = US_SP_FRAME := by
          rw [hregL1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregH1 .x2 (by decide), hsD_2]
        have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff 41) := by
          rw [hregL1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregH1 .x8 (by decide), hsD_8]
        have hc3_9 : c3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) := by
          rw [hregL1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregH1 .x9 (by decide), hsD_9]
        -- `[257..259]` + `[260]` `load_le_bytes(s0+8, 4)`
        have hoblH2 : usSymMH2.res.obligs c3 := by
          simp only [Result.obligs, usSymMH2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc3_2]; decide
        have hstH2 := symRun_reloc usSymMH2 usIndepMH2 (usSub 257 3 usBlkMH2 rfl (by decide)) c3 hc3_pc' hoblH2
        set c4 := usSymMH2.res.st.toState c3 (usSymMH2.res.pc.eval c3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 257)) - 0x1000#64)) with hc4
        have hc4_pc : c4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 260) := by
          rw [hc4, SymState.toState_pc]; simp only [usSymMH2.res, E.eval]; decide
        have hregH2 : RegsPreserved [.x10, .x11] c3 c4 := SymState.regsPreserved (by decide) c3 _
        have hmemH2 : MemEqOutside [(US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] c3 c4 := by
          rw [hc4]; apply SymState.memEqOutside c3 _
          intro kv hkv a ha; have h0 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [usSymMH2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc3_2] at heq; subst heq; revert h0; decide
        have hc4_sp56 : c4.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff 41) 64 := by
          rw [hc4, SymState.toState_getMem]; simp [usSymMH2.res, memEval, Addr.eval, E.eval, BinOp.eval, hc3_2, hc3_10_val]
        have hfJ2 : fetch verifyImage c4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 1088)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 260 0xbc1ff0ef#32 rfl c4 hc4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 1088))) with hc5
        have hc5_pc : c5.pc = 0x16b4#64 := by change c4.pc + _ = _; rw [hc4_pc]; decide
        have hc5_ra : c5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 261) := by rw [hc5, jal_getReg_x1, hc4_pc]; decide
        obtain ⟨c6, hstL2, hc6_pc, hc6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c5 hc5_pc (BitVec.ofNat 64 (80 + merkleByteOff 41 + 8)) 4
            (by decide) (by decide) (by decide)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [usSymMH2.res, RegFile.get, E.eval, BinOp.eval, hc3_8, bv_ofNat_add])
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp [usSymMH2.res, RegFile.get, E.eval, BinOp.eval])
        rw [hc5_ra] at hc6_pc
        have hc6_pc' : c6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 261) := by rw [hc6_pc]; decide
        have hraw5 : readBuffer c5 80 SIG_BYTES = raw := by
          rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
          rw [hc5, jal_getMem, hmemH2 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            simp only [US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega),
            hmemL1, hc2, jal_getMem, hmemH1]
        have hc6_10_val : c6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff 41 + 8)) 32).toNat := by
          rw [hc6_10, bv_ofNat_toNat_of_lt (by decide),
            show 80 + merkleByteOff 41 + 8 = 80 + (merkleByteOff 41 + 8) by decide,
            readBuffer_slice_eq' c5 80 (merkleByteOff 41 + 8) 4 SIG_BYTES (by decide), hraw5]
        have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) := by
          rw [hregL2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregH2 .x9 (by decide), hc3_9]
        have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff 41) := by
          rw [hregL2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregH2 .x20 (by decide),
            hregL1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregH1 .x20 (by decide), hsD_20]
        -- `[261..263]` + `[264]` `bit_get(s4, 6)`
        have hoblH3 : usSymMH3.res.obligs c6 := by
          simp only [Result.obligs, usSymMH3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc6_9]; decide
        have hstH3 := symRun_reloc usSymMH3 usIndepMH3 (usSub 261 3 usBlkMH3 rfl (by decide)) c6 hc6_pc' hoblH3
        set c7 := usSymMH3.res.st.toState c6 (usSymMH3.res.pc.eval c6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 261)) - 0x1000#64)) with hc7
        have hc7_pc : c7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 264) := by
          rw [hc7, SymState.toState_pc]; simp only [usSymMH3.res, E.eval]; decide
        have hregH3 : RegsPreserved [.x10, .x11] c6 c7 := SymState.regsPreserved (by decide) c6 _
        have hmemH3 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + 42))] c6 c7 := by
          rw [hc7]; apply SymState.memEqOutside c6 _
          intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + 42)) (by simp)
          simp only [usSymMH3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc6_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hc7_s24 : c7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) + 24#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff 41 + 8)) 32).toNat := by
          rw [hc7, SymState.toState_getMem]; simp [usSymMH3.res, memEval, Addr.eval, E.eval, BinOp.eval, hc6_9, hc6_10_val]
        have hfJ3 : fetch verifyImage c7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 1188)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 264 0xb5dff0ef#32 rfl c7 hc7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 1188))) with hc8
        have hc8_pc : c8.pc = 0x1660#64 := by change c7.pc + _ = _; rw [hc7_pc]; decide
        have hc8_ra : c8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 265) := by rw [hc8, jal_getReg_x1, hc7_pc]; decide
        have hmid8 : MidBufHolds c8 (allMid.zeroExtend 1088) := fun b hb => by
          have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
            unfold MachineState.getByte
            rw [hc8, jal_getMem,
              hmemH3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [alignToDword_toNat]; simp [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
              hmemL2, hc5, jal_getMem,
              hmemH2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [alignToDword_toNat]; simp [ADDR_MIDBUF, US_SP_FRAME, BitVec.toNat_add]; omega),
              hmemL1, hc2, jal_getMem, hmemH1]
          rw [h1]; exact hmidD b hb
        obtain ⟨c9, hstBG, hc9_pc, hc9_10, hregBG, hmemBG⟩ :=
          bitGet_spec codeAt_VF_bit_get c8 hc8_pc (allMid.zeroExtend 1088) hmid8 (merkleBitOff 41) 6
            (by decide) (by decide) (by decide)
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [usSymMH3.res, RegFile.get, E.eval, BinOp.eval, hc6_20, BitVec.add_zero])
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp [usSymMH3.res, RegFile.get, E.eval, BinOp.eval])
        rw [hc8_ra] at hc9_pc
        have hc9_pc' : c9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 265) := by rw [hc9_pc]; decide
        have hc9_2 : c9.getReg .x2 = US_SP_FRAME := by
          rw [hregBG .x2 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregH3 .x2 (by decide),
            hregL2 .x2 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregH2 .x2 (by decide), hc3_2]
        have hc9_8 : c9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff 41) := by
          rw [hregBG .x8 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregH3 .x8 (by decide),
            hregL2 .x8 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregH2 .x8 (by decide), hc3_8]
        have hc9_9 : c9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) := by
          rw [hregBG .x9 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregH3 .x9 (by decide), hc6_9]
        have hc9_20 : c9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff 41) := by
          rw [hregBG .x20 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregH3 .x20 (by decide), hc6_20]
        have hc9_v0 : c9.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff 41) 64 := by
          rw [hmemBG, hc8, jal_getMem,
            hmemH3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemL2, hc5, jal_getMem, hc4_sp56]
        have hc9_v1lo : c9.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) + 24#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff 41 + 8)) 32).toNat := by
          rw [hmemBG, hc8, jal_getMem, hc7_s24]
        have hc9_qm : c9.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) := by
          rw [hmemBG, hc8, jal_getMem,
            hmemH3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemL2, hc5, jal_getMem,
            hmemH2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemL1, hc2, jal_getMem, hmemH1, hmemD, hqm]
        have hc9_mid : c9.getReg .x10 = (allMid.extractLsb' (merkleBitOff 41) 6).zeroExtend 64 := by
          rw [hc9_10]; apply congrArg (BitVec.zeroExtend 64)
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show merkleBitOff 41 + b < 1088 by rw [show merkleBitOff 41 = 1008 by decide]; omega]
        -- `[265..271]` load `56(sp)`, `24(s1)`, zero `24(s1)`, compute `t2` (`hi38`) & `t3` (`qMsgLo43`)
        have hoblH4a : usSymMH4a.res.obligs c9 := by
          simp only [Result.obligs, usSymMH4a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9]; decide
        have hstH4a := symRun_reloc usSymMH4a usIndepMH4a (usSub 265 7 usBlkMH4a rfl (by decide)) c9 hc9_pc' hoblH4a
        set c9a := usSymMH4a.res.st.toState c9 (usSymMH4a.res.pc.eval c9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 265)) - 0x1000#64)) with hc9a
        have hc9a_pc : c9a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 272) := by
          rw [hc9a, SymState.toState_pc]; simp only [usSymMH4a.res, E.eval]; decide
        have hregH4a : RegsPreserved [.x6, .x7, .x10, .x28] c9 c9a := SymState.regsPreserved (by decide) c9 _
        have hmemH4a : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + 42))] c9 c9a := by
          rw [hc9a]; apply SymState.memEqOutside c9 _
          intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + 42)) (by simp)
          simp only [usSymMH4a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc9_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hc9a_8 : c9a.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff 41) := by rw [hregH4a .x8 (by decide), hc9_8]
        have hc9a_9 : c9a.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) := by rw [hregH4a .x9 (by decide), hc9_9]
        have hc9a_20 : c9a.getReg .x20 = BitVec.ofNat 64 (merkleBitOff 41) := by rw [hregH4a .x20 (by decide), hc9_20]
        have hc9a_6 : c9a.getReg .x6 = raw.extractLsb' (8 * merkleByteOff 41) 64 := by
          rw [hc9a, SymState.toState_getReg]; simp [usSymMH4a.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc9_2, hc9_v0]
        have hc9a_7 : c9a.getReg .x7 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff 41 + 8)) 32).toNat |||
            ((allMid.extractLsb' (merkleBitOff 41) 6).zeroExtend 64 <<< 32) := by
          rw [hc9a, SymState.toState_getReg]
          simp only [usSymMH4a.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc9_9, hc9_v1lo, hc9_mid,
            show (32#64 : Word).toNat % 64 = 32 from rfl]
        have hc9a_28 : c9a.getReg .x28 = (raw.extractLsb' (8 * merkleByteOff 41) 64 <<< 21) >>> 21 := by
          rw [hc9a, SymState.toState_getReg]
          simp only [usSymMH4a.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hc9_2, hc9_v0,
            show (21#64 : Word).toNat % 64 = 21 from rfl]
        have hc9a_qm : c9a.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) := by
          rw [hmemH4a _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hc9_qm]
        -- `[272..283]` load `qMsgHi` at `0x10E8`, combine `qMsg` & `hi59`, store `0(s1)` & `8(s1)`
        have hoblH4b : usSymMH4b.res.obligs c9a := by
          simp only [Result.obligs, usSymMH4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc9a_9, BitVec.add_zero]; decide
        have hstH4b := symRun_reloc usSymMH4b usIndepMH4b (usSub 272 12 usBlkMH4b rfl (by decide)) c9a hc9a_pc hoblH4b
        set c10 := usSymMH4b.res.st.toState c9a (usSymMH4b.res.pc.eval c9a + ((VF_US_BASE + BitVec.ofNat 64 (4 * 272)) - 0x1000#64)) with hc10
        have hregH4b : RegsPreserved [.x5, .x8, .x20, .x28, .x29, .x30] c9a c10 := SymState.regsPreserved (by decide) c9a _
        have hmemH4b : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + 41), ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 16)] c9a c10 := by
          rw [hc10]; apply SymState.memEqOutside c9a _
          intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 41), ADDR_NARR.toNat + 32 * (N_CHAIN + 41) + 16) (by simp)
          simp only [usSymMH4b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc9a_9, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + 41), ADDR_NARR.toNat + 32 * (N_CHAIN + 42)),
                                     (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c10 := by
          intro a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 41), ADDR_NARR.toNat + 32 * (N_CHAIN + 42)) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          have h0' : a.toNat < 13856 ∨ 13888 ≤ a.toNat := h0
          rw [hmemH4b a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0'.imp id (fun h => le_trans (by decide : 13872 ≤ 13888) h)),
            hmemH4a a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0'.imp (fun h => lt_of_lt_of_le h (by decide : 13856 ≤ 13880)) id),
            hmemBG, hc8, jal_getMem,
            hmemH3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0'.imp (fun h => lt_of_lt_of_le h (by decide : 13856 ≤ 13880)) id),
            hmemL2, hc5, jal_getMem,
            hmemH2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hmemL1, hc2, jal_getMem, hmemH1]
        have hdm := decodeMerkleNode_hmsg raw allMid hallMid
        set lo96 : BitVec 96 := raw.extractLsb' (8 * merkleByteOff 41) 96
        set mid6 : BitVec 6 := allMid.extractLsb' (merkleBitOff 41) 6
        have hv0_eq : raw.extractLsb' (8 * merkleByteOff 41) 64 = lo96.extractLsb' 0 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [lo96, BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
        have hv1lo_eq : raw.extractLsb' (8 * (merkleByteOff 41 + 8)) 32 = lo96.extractLsb' 64 32 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [lo96, BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
            show 8 * merkleByteOff 41 + (64 + b) = 8 * (merkleByteOff 41 + 8) + b by omega]
        refine ⟨_, c10, by simp [usSymMH1.res, usSymMH2.res, usSymMH3.res, usSymMH4a.res, usSymMH4b.res],
          (((((((((hstH1.trans hstJ1).trans hstL1).trans hstH2).trans hstJ2).trans hstL2).trans hstH3).trans hstJ3).trans hstBG).trans hstH4a).trans hstH4b,
          by rw [hc10, SymState.toState_pc]; simp only [usSymMH4b.res, E.eval]; decide,
          by rw [hc10, SymState.toState_getReg]; simp [usSymMH4b.res, RegFile.get, E.eval, BinOp.eval, hc9a_8, merkleByteOff],
          by rw [hc10, SymState.toState_getReg]; simp [usSymMH4b.res, RegFile.get, E.eval, BinOp.eval, hc9a_20, merkleBitOff],
          ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hc10, SymState.toState_getMem]
          simp only [usSymMH4b.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9a_9, hc9a_28, BitVec.add_zero,
            show (43#64 : Word).toNat % 64 = 43 from rfl]
          have hne8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) + 8#64 := by decide
          have hqm_at : c9a.getMem 0x10e8#64 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) := hc9a_qm
          rw [if_neg hne8, if_pos trivial, hqm_at, hv0_eq, hdm]
          exact hmsg_lo_reconstruct lo96 mid6 _ (Nat.mod_lt _ (by decide)) _
        · rw [hc10, SymState.toState_getMem]
          simp only [usSymMH4b.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9a_9, hc9a_6, hc9a_7,
            show (43#64 : Word).toNat % 64 = 43 from rfl, show (21#64 : Word).toNat % 64 = 21 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) + 8#64 := by decide
          rw [ha, if_pos rfl, hv0_eq, hv1lo_eq, hdm]
          exact hmsg_hi_reconstruct lo96 mid6 _ _
        · intro k
          have hk := k.isLt; unfold N_NODES at hk
          rw [hmemH4b _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemH4a _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hc8, jal_getMem,
            hmemH3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemL2, hc5, jal_getMem,
            hmemH2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [US_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
            hmemL1, hc2, jal_getMem, hmemH1]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregH4b r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregH4a r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)), hc8, jal_getReg_ne _ _ _ hr1,
            hregH3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc5, jal_getReg_ne _ _ _ hr1,
            hregH2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc2, jal_getReg_ne _ _ _ hr1,
            hregH1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · by_cases hcp : merkleCarryP j = 0
        · -- Uncarried branch (`[207..223]`)
          have hpcU : sD.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 207) := by simpa [h41, hcp] using hsD_pc
          have hbo14 : merkleByteOff j + 14 ≤ 2618 := by simpa [h41, hcp] using hbo_le
          have hbi11 : merkleBitOff j + 11 ≤ 1014 := by simpa [h41, hcp] using hbi_le
          have hstU1 := symRun_reloc usSymMU1 usIndepMU1 (usSub 207 2 usBlkMU1 rfl (by decide)) sD hpcU
            (by simp [Result.obligs, usSymMU1.res, Oblig.all])
          set u1 := usSymMU1.res.st.toState sD (usSymMU1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hu1
          have hu1_pc : u1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 209) := by
            rw [hu1, SymState.toState_pc]; simp only [usSymMU1.res, E.eval]; decide
          have hregU1 : RegsPreserved [.x10, .x11] sD u1 := SymState.regsPreserved (by decide) sD _
          have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMU1 sD _
          have hfJ1 : fetch verifyImage u1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 884)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 209 0xc8dff0ef#32 rfl u1 hu1_pc]; rfl
          have hstJ1 := Steps.of_jal_ra hfJ1
          set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 884))) with hu2
          have hu2_pc : u2.pc = 0x16b4#64 := by change u1.pc + _ = _; rw [hu1_pc]; decide
          have hu2_ra : u2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 210) := by rw [hu2, jal_getReg_x1, hu1_pc]; decide
          obtain ⟨u3, hstL1, hu3_pc, hu3_10, hregL1, hmemL1⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes u2 hu2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                  simp only [usSymMU1.res, RegFile.get, E.eval, BinOp.eval, hsD_8, BitVec.add_zero])
              (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                  simp [usSymMU1.res, RegFile.get, E.eval, BinOp.eval])
          rw [hu2_ra] at hu3_pc
          have hu3_pc' : u3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 210) := by rw [hu3_pc]; decide
          have hraw2 : readBuffer u2 80 SIG_BYTES = raw := by
            rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
          have hu3_10_val : u3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hu3_10, bv_ofNat_toNat_of_lt (by omega),
              readBuffer_slice_eq' u2 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw2]
            apply BitVec.eq_of_toNat_eq; simp
          have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregL1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
          have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregL1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
          -- `[210..212]` + `[213]` `load_le_bytes(s0+8, 6)`
          have hoblU2 : usSymMU2.res.obligs u3 := by
            simp only [Result.obligs, usSymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9,
              BitVec.add_zero, and_true, true_and]
            apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hstU2 := symRun_reloc usSymMU2 usIndepMU2 (usSub 210 3 usBlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
          set u4 := usSymMU2.res.st.toState u3 (usSymMU2.res.pc.eval u3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 210)) - 0x1000#64)) with hu4
          have hu4_pc : u4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 213) := by
            rw [hu4, SymState.toState_pc]; simp only [usSymMU2.res, E.eval]; decide
          have hregU2 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
          have hmemU2 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8)] u3 u4 := by
            rw [hu4]; apply SymState.memEqOutside u3 _
            intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8) (by simp)
            simp only [usSymMU2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu3_9, BitVec.add_zero] at heq
            have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
          have hu4_lo : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hu4, SymState.toState_getMem]; simp [usSymMU2.res, memEval, Addr.eval, E.eval, hu3_9, hu3_10_val]
          have hfJ2 : fetch verifyImage u4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 900)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 213 0xc7dff0ef#32 rfl u4 hu4_pc]; rfl
          have hstJ2 := Steps.of_jal_ra hfJ2
          set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 900))) with hu5
          have hu5_pc : u5.pc = 0x16b4#64 := by change u4.pc + _ = _; rw [hu4_pc]; decide
          have hu5_ra : u5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 214) := by rw [hu5, jal_getReg_x1, hu4_pc]; decide
          obtain ⟨u6, hstL2, hu6_pc, hu6_10, hregL2, hmemL2⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes u5 hu5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 6
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                  simp only [usSymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8, bv_ofNat_add])
              (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                  simp [usSymMU2.res, RegFile.get, E.eval, BinOp.eval])
          rw [hu5_ra] at hu6_pc
          have hu6_pc' : u6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 214) := by rw [hu6_pc]; decide
          have hraw5 : readBuffer u5 80 SIG_BYTES = raw := by
            rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
            rw [hu5, jal_getMem, hmemU2 _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
              simp only [ADDR_NARR, N_CHAIN, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega),
              hmemL1, hu2, jal_getMem, hmemU1]
          have hu6_10_val : u6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 48).toNat := by
            rw [hu6_10, bv_ofNat_toNat_of_lt (by omega),
              show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega,
              readBuffer_slice_eq' u5 80 (merkleByteOff j + 8) 6 SIG_BYTES (by unfold SIG_BYTES; omega), hraw5]
          -- `[214..216]` + `[217]` `bit_get(s4, 11)`
          have hstU3 := symRun_reloc usSymMU3 usIndepMU3 (usSub 214 3 usBlkMU3 rfl (by decide)) u6 hu6_pc'
            (by simp [Result.obligs, usSymMU3.res, Oblig.all])
          set u7 := usSymMU3.res.st.toState u6 (usSymMU3.res.pc.eval u6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 214)) - 0x1000#64)) with hu7
          have hu7_pc : u7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 217) := by
            rw [hu7, SymState.toState_pc]; simp only [usSymMU3.res, E.eval]; decide
          have hregU3 : RegsPreserved [.x10, .x11, .x21] u6 u7 := SymState.regsPreserved (by decide) u6 _
          have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usMemNilMU3 u6 _
          have hfJ3 : fetch verifyImage u7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 1000)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 217 0xc19ff0ef#32 rfl u7 hu7_pc]; rfl
          have hstJ3 := Steps.of_jal_ra hfJ3
          set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 1000))) with hu8
          have hu8_pc : u8.pc = 0x1660#64 := by change u7.pc + _ = _; rw [hu7_pc]; decide
          have hu8_ra : u8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 218) := by rw [hu8, jal_getReg_x1, hu7_pc]; decide
          have hmid8 : MidBufHolds u8 (allMid.zeroExtend 1088) := fun b hb => by
            have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
              unfold MachineState.getByte
              rw [hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
                hmemU2 _ (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng; left
                  rw [alignToDword_toNat]; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                hmemL1, hu2, jal_getMem, hmemU1]
            rw [h1]; exact hmidD b hb
          have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregL2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
              hregL1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
          obtain ⟨u9, hstBG, hu9_pc, hu9_10, hregBG, hmemBG⟩ :=
            bitGet_spec codeAt_VF_bit_get u8 hu8_pc (allMid.zeroExtend 1088) hmid8 (merkleBitOff j) 11
              (by omega) (by decide) (by decide)
              (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                  simp only [usSymMU3.res, RegFile.get, E.eval, BinOp.eval, hu6_20, BitVec.add_zero])
              (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                  simp [usSymMU3.res, RegFile.get, E.eval, BinOp.eval])
          rw [hu8_ra] at hu9_pc
          have hu9_pc' : u9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 218) := by rw [hu9_pc]; decide
          have hu9_10_val : u9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) 11).zeroExtend 64 := by
            rw [hu9_10]; apply congrArg (BitVec.zeroExtend 64)
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show merkleBitOff j + b < 1088 by omega]
          have hu9_8 : u9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregBG .x8 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x8 (by decide),
              hregL2 .x8 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x8 (by decide), hu3_8]
          have hu9_9 : u9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregBG .x9 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x9 (by decide),
              hregL2 .x9 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x9 (by decide), hu3_9]
          have hu9_20 : u9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregBG .x20 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hregU3 .x20 (by decide), hu6_20]
          have hu9_21 : u9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 48).toNat := by
            rw [hregBG .x21 (by decide), hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
            simp only [usSymMU3.res, RegFile.get, E.eval, BinOp.eval, hu6_10_val, BitVec.add_zero]
          -- `[218..223]` merge, store `8(s1)`, jump `[284]`
          have hoblU4 : usSymMU4.res.obligs u9 := by
            simp only [Result.obligs, usSymMU4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu9_9,
              and_true, true_and]
            apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hstU4 := symRun_reloc usSymMU4 usIndepMU4 (usSub 218 6 usBlkMU4 rfl (by decide)) u9 hu9_pc' hoblU4
          set u10 := usSymMU4.res.st.toState u9 (usSymMU4.res.pc.eval u9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 218)) - 0x1000#64)) with hu10
          have hregU4 : RegsPreserved [.x8, .x10, .x20, .x21] u9 u10 := SymState.regsPreserved (by decide) u9 _
          have hmemU4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] u9 u10 := by
            rw [hu10]; apply SymState.memEqOutside u9 _
            intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
            simp only [usSymMU4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hu9_9] at heq
            have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
          have hdm := decodeMerkleNode_uncarried raw allMid hallMid ⟨j, hj_lt⟩ hcp h41
          refine ⟨_, u10, by simp [usSymMU1.res, usSymMU2.res, usSymMU3.res, usSymMU4.res],
            ((((((((hstU1.trans hstJ1).trans hstL1).trans hstU2).trans hstJ2).trans hstL2).trans hstU3).trans hstJ3).trans hstBG).trans hstU4,
            by rw [hu10, SymState.toState_pc]; simp only [usSymMU4.res, E.eval]; decide,
            by rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_8, bv_ofNat_add]
               rw [merkleByteOff_succ j hj42, if_neg h41, if_pos hcp]; congr 1,
            by rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_20, bv_ofNat_add]
               rw [merkleBitOff_succ j hj42, if_neg h41, if_pos hcp],
            by rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
                 hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem, hu4_lo, hdm.1],
            by have ha8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
                 apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
               rw [ha8, hu10, SymState.toState_getMem]
               simp only [usSymMU4.res, memEval, Addr.eval, E.eval, BinOp.eval, hu9_9, hu9_21, hu9_10_val,
                 show (48#64 : Word).toNat % 64 = 48 from rfl, ↓reduceIte]
               rw [merkle_hi_reconstruct, hdm.2],
            fun k => by
              have hk := k.isLt; unfold N_NODES at hk
              rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
                hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
                hmemU2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
                hmemL1, hu2, jal_getMem, hmemU1],
            fun r hr => by
              have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
              rw [hregU4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)), hu8, jal_getReg_ne _ _ _ hr1,
                hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu5, jal_getReg_ne _ _ _ hr1,
                hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2, jal_getReg_ne _ _ _ hr1,
                hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            fun a ha => by
              have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
              rw [hmemU4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
                hmemU2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                hmemL1, hu2, jal_getMem, hmemU1]⟩
        · -- WOTS-Carried branch (`[224..253]`)
          set P := merkleCarryP j
          have hP_rng : 12 ≤ P ∧ P ≤ 13 := by unfold P merkleCarryP at hcp ⊢; split_ifs at hcp ⊢ <;> omega
          have hpcC : sD.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 224) := by simpa [h41, hcp] using hsD_pc
          have hbo12 : merkleByteOff j + 12 ≤ 2618 := by simpa [h41, hcp] using hbo_le
          have hbiP : merkleBitOff j + (27 - P) ≤ 1014 := by simpa [h41, hcp, P] using hbi_le
          have hstC1 := symRun_reloc usSymMC1 usIndepMC1 (usSub 224 2 usBlkMC1 rfl (by decide)) sD hpcC
            (by simp [Result.obligs, usSymMC1.res, Oblig.all])
          set c1 := usSymMC1.res.st.toState sD (usSymMC1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 224)) - 0x1000#64)) with hc1
          have hc1_pc : c1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 226) := by
            rw [hc1, SymState.toState_pc]; simp only [usSymMC1.res, E.eval]; decide
          have hregC1 : RegsPreserved [.x10, .x11] sD c1 := SymState.regsPreserved (by decide) sD _
          have hmemC1 : ∀ a, c1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMC1 sD _
          have hfJ1 : fetch verifyImage c1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 952)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 226 0xc49ff0ef#32 rfl c1 hc1_pc]; rfl
          have hstJ1 := Steps.of_jal_ra hfJ1
          set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 952))) with hc2
          have hc2_pc : c2.pc = 0x16b4#64 := by change c1.pc + _ = _; rw [hc1_pc]; decide
          have hc2_ra : c2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by rw [hc2, jal_getReg_x1, hc1_pc]; decide
          obtain ⟨c3, hstL1, hc3_pc, hc3_10, hregL1, hmemL1⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes c2 hc2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                  simp only [usSymMC1.res, RegFile.get, E.eval, BinOp.eval, hsD_8, BitVec.add_zero])
              (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                  simp [usSymMC1.res, RegFile.get, E.eval, BinOp.eval])
          rw [hc2_ra] at hc3_pc
          have hc3_pc' : c3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by rw [hc3_pc]; decide
          have hraw2 : readBuffer c2 80 SIG_BYTES = raw := by
            rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hc2, jal_getMem, hmemC1]
          have hc3_10_val : c3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hc3_10, bv_ofNat_toNat_of_lt (by omega),
              readBuffer_slice_eq' c2 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw2]
            apply BitVec.eq_of_toNat_eq; simp
          have hmem03 : ∀ a, c3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hc2, jal_getMem, hmemC1]
          have hc3_2 : c3.getReg .x2 = US_SP_FRAME := by
            rw [hregL1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
          have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregL1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
          have hc3_9 : c3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregL1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x9 (by decide), hsD_9]
          -- `[227..229]` + `[230]` `load_le_bytes(s0+8, 4)`
          have hoblC2 : usSymMC2.res.obligs c3 := by
            simp only [Result.obligs, usSymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc3_2]; decide
          have hstC2 := symRun_reloc usSymMC2 usIndepMC2 (usSub 227 3 usBlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
          set c4 := usSymMC2.res.st.toState c3 (usSymMC2.res.pc.eval c3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 227)) - 0x1000#64)) with hc4
          have hc4_pc : c4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 230) := by
            rw [hc4, SymState.toState_pc]; simp only [usSymMC2.res, E.eval]; decide
          have hregC2 : RegsPreserved [.x10, .x11] c3 c4 := SymState.regsPreserved (by decide) c3 _
          have hmemC2 : MemEqOutside [(US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] c3 c4 := by
            rw [hc4]; apply SymState.memEqOutside c3 _
            intro kv hkv a ha; have h0 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            simp only [usSymMC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc3_2] at heq; subst heq; revert h0; decide
          have hc4_sp56 : c4.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hc4, SymState.toState_getMem]; simp [usSymMC2.res, memEval, Addr.eval, E.eval, BinOp.eval, hc3_2, hc3_10_val]
          have hfJ2 : fetch verifyImage c4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 968)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 230 0xc39ff0ef#32 rfl c4 hc4_pc]; rfl
          have hstJ2 := Steps.of_jal_ra hfJ2
          set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 968))) with hc5
          have hc5_pc : c5.pc = 0x16b4#64 := by change c4.pc + _ = _; rw [hc4_pc]; decide
          have hc5_ra : c5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 231) := by rw [hc5, jal_getReg_x1, hc4_pc]; decide
          obtain ⟨c6, hstL2, hc6_pc, hc6_10, hregL2, hmemL2⟩ :=
            loadLeBytes_spec codeAt_VF_load_le_bytes c5 hc5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 4
              (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
              (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                  simp only [usSymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8, bv_ofNat_add])
              (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                  simp [usSymMC2.res, RegFile.get, E.eval, BinOp.eval])
          rw [hc5_ra] at hc6_pc
          have hc6_pc' : c6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 231) := by rw [hc6_pc]; decide
          have hraw5 : readBuffer c5 80 SIG_BYTES = raw := by
            rw [← hrawD]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
            rw [hc5, jal_getMem, hmemC2 _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
              simp only [US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega), hmem03]
          have hc6_10_val : c6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hc6_10, bv_ofNat_toNat_of_lt (by omega),
              show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega,
              readBuffer_slice_eq' c5 80 (merkleByteOff j + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hraw5]
          have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregL2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x9 (by decide), hc3_9]
          have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregL2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
              hregL1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
          have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 P := by
            rw [hregL2 .x21 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x21 (by decide),
              hregL1 .x21 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x21 (by decide), hsD_21]
          -- `[231..234]` + `[235]` `bit_get(s4, 27 - P)`
          have hoblC3 : usSymMC3.res.obligs c6 := by
            simp only [Result.obligs, usSymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc6_9,
              and_true, true_and]
            apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hstC3 := symRun_reloc usSymMC3 usIndepMC3 (usSub 231 4 usBlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
          set c7 := usSymMC3.res.st.toState c6 (usSymMC3.res.pc.eval c6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 231)) - 0x1000#64)) with hc7
          have hc7_pc : c7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 235) := by
            rw [hc7, SymState.toState_pc]; simp only [usSymMC3.res, E.eval]; decide
          have hregC3 : RegsPreserved [.x5, .x10, .x11] c6 c7 := SymState.regsPreserved (by decide) c6 _
          have hmemC3 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c6 c7 := by
            rw [hc7]; apply SymState.memEqOutside c6 _
            intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            simp only [usSymMC3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc6_9] at heq
            have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
          have hc7_s24 : c7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
              BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hc7, SymState.toState_getMem]; simp [usSymMC3.res, memEval, Addr.eval, E.eval, BinOp.eval, hc6_9, hc6_10_val]
          have hfJ3 : fetch verifyImage c7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 1072)))) := by
            rw [CodeAt.fetch_at codeAt_VF_unpack_sig 235 0xbd1ff0ef#32 rfl c7 hc7_pc]; rfl
          have hstJ3 := Steps.of_jal_ra hfJ3
          set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 1072))) with hc8
          have hc8_pc : c8.pc = 0x1660#64 := by change c7.pc + _ = _; rw [hc7_pc]; decide
          have hc8_ra : c8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 236) := by rw [hc8, jal_getReg_x1, hc7_pc]; decide
          have hmid8 : MidBufHolds c8 (allMid.zeroExtend 1088) := fun b hb => by
            have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = sD.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
              unfold MachineState.getByte
              rw [hc8, jal_getMem,
                hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [alignToDword_toNat]; simp [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
                hmemL2, hc5, jal_getMem,
                hmemC2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; rw [alignToDword_toNat]; simp [ADDR_MIDBUF, US_SP_FRAME, BitVec.toNat_add]; omega),
                hmem03]
            rw [h1]; exact hmidD b hb
          obtain ⟨c9, hstBG, hc9_pc, hc9_10, hregBG, hmemBG⟩ :=
            bitGet_spec codeAt_VF_bit_get c8 hc8_pc (allMid.zeroExtend 1088) hmid8 (merkleBitOff j) (27 - P)
              (by omega) (by omega) (by omega)
              (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                  simp only [usSymMC3.res, RegFile.get, E.eval, BinOp.eval, hc6_20, BitVec.add_zero])
              (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                  simp only [usSymMC3.res, RegFile.get, E.eval, BinOp.eval, hc6_21]
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
                    bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
          rw [hc8_ra] at hc9_pc
          have hc9_pc' : c9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 236) := by rw [hc9_pc]; decide
          have hc9_2 : c9.getReg .x2 = US_SP_FRAME := by
            rw [hregBG .x2 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x2 (by decide),
              hregL2 .x2 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x2 (by decide), hc3_2]
          have hc9_8 : c9.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
            rw [hregBG .x8 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x8 (by decide),
              hregL2 .x8 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x8 (by decide), hc3_8]
          have hc9_9 : c9.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            rw [hregBG .x9 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x9 (by decide), hc6_9]
          have hc9_20 : c9.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
            rw [hregBG .x20 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x20 (by decide), hc6_20]
          have hc9_21 : c9.getReg .x21 = BitVec.ofNat 64 P := by
            rw [hregBG .x21 (by decide), hc8, jal_getReg_ne _ _ _ (by decide), hregC3 .x21 (by decide), hc6_21]
          have hc9_v0 : c9.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
            rw [hmemBG, hc8, jal_getMem,
              hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [US_SP_FRAME, ADDR_NARR, N_CHAIN]; omega),
              hmemL2, hc5, jal_getMem, hc4_sp56]
          have hc9_v1lo : c9.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
              BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
            rw [hmemBG, hc8, jal_getMem, hc7_s24]
          have hc9_mid : c9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) (27 - P)).zeroExtend 64 := by
            rw [hc9_10]; apply congrArg (BitVec.zeroExtend 64)
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show merkleBitOff j + b < 1088 by omega]
          -- `[236..253]` merge, shift by `P`, store `0(s1)` & `8(s1)`, jump `[284]`
          have hoblC4 : usSymMC4.res.obligs c9 := by
            simp only [Result.obligs, usSymMC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9,
              BitVec.add_zero, and_true, true_and]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; try omega))
          have hstC4 := symRun_reloc usSymMC4 usIndepMC4 (usSub 236 18 usBlkMC4 rfl (by decide)) c9 hc9_pc' hoblC4
          set c10 := usSymMC4.res.st.toState c9 (usSymMC4.res.pc.eval c9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 236)) - 0x1000#64)) with hc10
          have hregC4 : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x20, .x28, .x29, .x30] c9 c10 := SymState.regsPreserved (by decide) c9 _
          have hmemC4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c9 c10 := by
            rw [hc10]; apply SymState.memEqOutside c9 _
            intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            simp only [usSymMC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;>
              (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hc9_9, BitVec.add_zero] at heq
               have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
          have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                       (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c10 := by
            intro a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
            have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
            rw [hmemC4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
              hmemBG, hc8, jal_getMem,
              hmemC3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
              hmemL2, hc5, jal_getMem,
              hmemC2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1), hmem03]
          have hdm := decodeMerkleNode_carried raw allMid hallMid ⟨j, hj_lt⟩ hcp
          set lo96 : BitVec 96 := raw.extractLsb' (8 * merkleByteOff j) 96
          set mid : BitVec (27 - P) := allMid.extractLsb' (merkleBitOff j) (27 - P)
          have hv0_eq : raw.extractLsb' (8 * merkleByteOff j) 64 = lo96.extractLsb' 0 64 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
          have hv1lo_eq : raw.extractLsb' (8 * (merkleByteOff j + 8)) 32 = lo96.extractLsb' 64 32 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [lo96, BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
              show 8 * merkleByteOff j + (64 + b) = 8 * (merkleByteOff j + 8) + b by omega]
          have hPmod : (BitVec.ofNat 64 P).toNat % 64 = P := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
          have h64Pmod : (64#64 - BitVec.ofNat 64 P).toNat % 64 = 64 - P := by
            rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
          refine ⟨_, c10, by simp [usSymMC1.res, usSymMC2.res, usSymMC3.res, usSymMC4.res],
            ((((((((hstC1.trans hstJ1).trans hstL1).trans hstC2).trans hstJ2).trans hstL2).trans hstC3).trans hstJ3).trans hstBG).trans hstC4,
            by rw [hc10, SymState.toState_pc]; simp only [usSymMC4.res, E.eval]; decide,
            ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
          · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_8]
            rw [merkleByteOff_succ j hj42, if_neg h41, if_neg hcp]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_20, hc9_21]
            rw [merkleBitOff_succ j hj42, if_neg h41, if_neg hcp]
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_sub]
            simp only [BitVec.toNat_ofNat]; omega
          · rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, BitVec.add_zero]
            have hne8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
              intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
            rw [if_neg hne8, if_pos trivial, hPmod, hv0_eq, hdm]
            exact carried_shift_lo_eq P (by omega) (by omega) lo96 mid _
          · rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, hc9_v1lo, hc9_mid,
              show (32#64 : Word).toNat % 64 = 32 from rfl]
            have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
            rw [ha, if_pos rfl, hPmod, h64Pmod, hv0_eq, hv1lo_eq, hdm]
            exact carried_shift_hi_eq P (by omega) (by omega) lo96 mid _
          · intro k
            have hk := k.isLt; unfold N_NODES at hk
            have hqne : ∀ off : Nat, (off = 0 ∨ off = 8 ∨ off = 24) →
                ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + BitVec.ofNat 64 off := fun off hoff heq => by
              have hto := congrArg BitVec.toNat heq
              simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
            have hqne0 : ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
              have h0 := hqne 0 (by decide); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
            rw [hc10, SymState.toState_getMem]
            simp only [usSymMC4.res, memEval, Addr.eval, E.eval, hc9_9, BitVec.add_zero]
            rw [if_neg (hqne 8 (by decide)), if_neg hqne0, if_neg (hqne 24 (by decide)),
              hmemBG, hc8, jal_getMem,
              hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
              hmemL2, hc5, jal_getMem,
              hmemC2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [US_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
              hmem03]
          · intro r hr
            have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
            rw [hregC4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)), hc8, jal_getReg_ne _ _ _ hr1,
              hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc5, jal_getReg_ne _ _ _ hr1,
              hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hc2, jal_getReg_ne _ _ _ hr1,
              hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    obtain ⟨stB, sB, hstB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_lo, hsB_hi, hsB_q, hregB, hmemB⟩ := hbody
    -- 3. `us_m_next` (`[284..286]`)
    have hstN := symRun_reloc usSymMNext usIndepMNext (usSub 284 3 usBlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, usSymMNext.res, Oblig.all])
    set sN := usSymMNext.res.st.toState sB (usSymMNext.res.pc.eval sB + ((VF_US_BASE + BitVec.ofNat 64 (4 * 284)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil usMemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregB .x9 (by decide), hsD_9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by rw [hregB .x18 (by decide), hsD_18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by rw [hregB .x19 (by decide), hsD_19]
    have hregAll : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30] s sN :=
      (hregD.trans hregB (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
        (fun r hr => reg_mem_of_subset rfl hr)).trans hregN (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)
    have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                 (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hq_pres : ∀ k : Fin N_NODES, sN.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
        s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k => by rw [hmemN, hsB_q k, hmemD]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    cases m with
    | zero =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 287) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨_, sN, by simp only [usSymMNext.res]; omega,
        Steps.of_eq ((hstD.trans hstB).trans hstN) rfl (by simp [usSymMNext.res]),
        hsN_pc, ?_, hq_pres, hregAll,
        hmemAll.mono (fun a ha rng hrng => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · unfold N_MERKLE at hj; unfold N_CHAIN N_NODES at h0; unfold N_CHAIN; omega
          · exact h1)⟩
      intro k hk
      have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; have := k.isLt; unfold N_MERKLE at this hj; omega)
      rw [hkeq, hmemN, hmemN]; exact ⟨hsB_lo, hsB_hi⟩
    | succ m' =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 188) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]
        decide
      have hrawN : readBuffer sN 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
        rw [hmemAll _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
      have hmidN : MidBufHolds sN (allMid.zeroExtend 1088) := fun b hb => by
        have h1 : sN.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 b) := by
          unfold MachineState.getByte
          rw [hmemAll _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rw [alignToDword_toNat]
            rcases hrng with rfl | rfl <;> (left; simp [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega))]
        rw [h1]; exact hmid b hb
      have hqmN : sN.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) := by
        rw [hmemAll _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (left; simp [ADDR_HMSG_TGT1, ADDR_NARR, N_CHAIN, US_SP_FRAME]; try omega)), hqm]
      obtain ⟨stT, t, hstT_le, hstT, htpc, htmn, htq, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc
          (by rw [hregAll .x2 (by decide), h2]) hrawN hmidN hqmN
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9, BitVec.add_assoc, bv_ofNat_add]; congr 1)
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hregN .x19 (by decide), hsB_19])
          (by rw [hregN .x20 (by decide), hsB_20])
      refine ⟨_, t, by simp only [usSymMNext.res]; omega,
        Steps.of_eq (((hstD.trans hstB).trans hstN).trans hstT) rfl (by simp [usSymMNext.res]),
        htpc, ?_, fun k => (htq k).trans (hq_pres k),
        hregAll.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : j + 1 ≤ k.val
        · exact htmn k hgt
        · have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hkeq]
          constructor
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN]
            exact hsB_lo
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN]
            exact hsB_hi
      · refine (hmemAll.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · unfold N_MERKLE at hj; unfold N_CHAIN N_NODES at h0; unfold N_CHAIN; omega
          · exact h1
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

private theorem sigMerkleNode_decodeSig_q (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) :
    (sigMerkleNode (decodeSig raw) j).2.2 =
      ⟨((raw.extractLsb' 21912 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes]
  unfold decodeMerkleNode
  by_cases h0 : j.val < 5; · rw [dif_pos h0]; rfl
  rw [dif_neg h0]
  by_cases h1 : j.val = 5; · rw [dif_pos h1]; rfl
  rw [dif_neg h1]
  by_cases h2 : j.val < 15; · rw [dif_pos h2]; rfl
  rw [dif_neg h2]
  by_cases h3 : j.val = 15; · rw [dif_pos h3]; rfl
  rw [dif_neg h3]
  by_cases h4 : j.val < 25; · rw [dif_pos h4]; rfl
  rw [dif_neg h4]
  by_cases h5 : j.val = 25; · rw [dif_pos h5]; rfl
  rw [dif_neg h5]
  by_cases h6 : j.val < 34; · rw [dif_pos h6]; rfl
  rw [dif_neg h6]
  by_cases h7 : j.val = 34; · rw [dif_pos h7]; rfl
  rw [dif_neg h7]
  by_cases h8 : j.val < 41; · rw [dif_pos h8]; rfl
  rw [dif_neg h8]; rfl

/-! ### Full `unpack_sig` Specification (`unpackSig_spec`) -/

def unpackSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Full specification of `unpack_sig` (`VF_CODE_unpack_sig`, 299 insns, `st ≤ 40000`, `cyc ≤ 46000`). -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) :
    ∃ st cyc t,
      st ≤ 40000 ∧ cyc ≤ 46000 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeSig raw).validTail then 0#64 else 1#64) ∧
      ((decodeSig raw).validTail = true → SigInMem t (decodeSig raw)) ∧
      RegsPreserved unpackSigClob s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_HMSG_TGT1.toNat + 8),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136),
                    (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := (raw.extractLsb' 21912 1024).toNat
  have hvt_eq : (decodeSig raw).validTail = decide (tailNat < TAIL_LIMIT) := rfl
  obtain ⟨st1, cyc1, s1, hst1_le, hcyc1_le, hst1, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24,
      hs1_sp32, hs1_sp40, hs1_sp48, hs1_pc, hs1_valid, hreg1, hmem1⟩ :=
    us_phase1_tail s hpc hsp raw hraw
  by_cases hval : tailNat < TAIL_LIMIT
  · -- Valid tail path
    have hvalT : (decodeSig raw).validTail = true := by rw [hvt_eq, decide_eq_true_eq]; exact hval
    have hs1_pc' : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 66) := by rw [hs1_pc, if_pos hval]
    obtain ⟨hs1_tl, hs1_20, hs1_q⟩ := hs1_valid hval
    have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
      rw [hmem1 _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
        rcases hrng with rfl | rfl | rfl <;> (left; simp only [ADDR_TAIL, ADDR_NARR, US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
    -- Phase 2 `[66..166]`
    obtain ⟨st2, cyc2, s2, hst2_le, hcyc2_le, hst2, hs2_pc, hs2_salt0, hs2_salt1, hs2_salt2, hs2_qm,
        hs2_ctrs, hs2_mid, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hreg2, hmem2⟩ :=
      us_phase2_top_mid s1 hs1_pc' raw hraw1 hval hs1_tl hs1_20
    set topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)
    set allMid : BitVec 1014 := topBits.extractLsb' 0 46 ++ raw.extractLsb' 20944 968
    have hraw2 : readBuffer s2 80 SIG_BYTES = raw := by
      rw [← hraw1]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
      rw [hmem2 _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
        rcases hrng with rfl | rfl | rfl <;> (left; simp only [ADDR_SALT, ADDR_HMSG_TGT1, ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
    -- Chain loop `[167..185]`
    obtain ⟨s3, hst3, hs3_pc, hs3_8, hs3_9, hs3_20, hs3_cnodes, hs3_q, hreg3, hmem3⟩ :=
      us_chain_loop raw allMid rfl N_CHAIN 0 (by decide) (by decide) s2 hs2_pc hraw2 hs2_mid
        hs2_8 (by simpa using hs2_9) hs2_18 hs2_19 hs2_20
    -- Merkle init `[186..187]`
    have hstMI := symRun_reloc usSymMInit usIndepMInit (usSub 186 2 usBlkMInit rfl (by decide)) s3 hs3_pc
      (by simp [Result.obligs, usSymMInit.res, Oblig.all])
    set s4 := usSymMInit.res.st.toState s3 (usSymMInit.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 186)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 188) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymMInit.res, E.eval]; decide
    have hregMI : RegsPreserved [.x18, .x19] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMInit s3 _
    have hs4_2 : s4.getReg .x2 = US_SP_FRAME := by
      rw [hregMI .x2 (by decide), hreg3 .x2 (by decide), hreg2 .x2 (by decide), hs1_2]
    have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
      rw [← hraw2]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk; unfold MachineState.getByte
      rw [hmemMI, hmem3 _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
        simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
    have hmid4 : MidBufHolds s4 (allMid.zeroExtend 1088) := fun k hk => by
      have h1 : s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s2.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte
        rw [hmemMI, hmem3 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [alignToDword_toNat]; simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      rw [h1]; exact hs2_mid k hk
    have hqm4 : s4.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS % 18) := by
      rw [hmemMI, hmem3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_qm]
    -- Merkle loop `[188..286]`
    obtain ⟨st5, s5, hst5_le, hst5, hs5_pc, hs5_mnodes, hs5_q, hreg5, hmem5⟩ :=
      us_merkle_loop raw allMid rfl N_MERKLE 0 (by decide) (by decide) s4 hs4_pc hs4_2 hraw4 hmid4 hqm4
        (by rw [hregMI .x8 (by decide), hs3_8]; rfl)
        (by rw [hregMI .x9 (by decide), hs3_9])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval, N_MERKLE])
        (by rw [hregMI .x20 (by decide), hs3_20]; rfl)
    -- Valid exit `[287..288]` + epilogue `[290..298]`
    have hstVD := symRun_reloc usSymValidDone usIndepValidDone (usSub 287 2 usBlkValidDone rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymValidDone.res, Oblig.all])
    set s6 := usSymValidDone.res.st.toState s5 (usSymValidDone.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 287)) - 0x1000#64)) with hs6
    have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 290) := by
      rw [hs6, SymState.toState_pc]; simp only [usSymValidDone.res, E.eval]; decide
    have hregVD : RegsPreserved [.x10] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemVD : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilValidDone s5 _
    have hs6_2 : s6.getReg .x2 = US_SP_FRAME := by rw [hregVD .x2 (by decide), hreg5 .x2 (by decide), hs4_2]
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      us_epilogue s6 hs6_pc hs6_2
    have hmem1t_sp : ∀ off : Nat, off ≤ 48 → t.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
      rw [hmemEp, hmemVD,
        hmem5 _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · right; simp [US_SP_FRAME, ADDR_NARR, N_NODES, BitVec.toNat_add]; omega
          · left; simp [US_SP_FRAME, BitVec.toNat_add]; omega),
        hmemMI,
        hmem3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [US_SP_FRAME, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
        hmem2 _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> (right; simp [US_SP_FRAME, ADDR_SALT, ADDR_CTRS, ADDR_HMSG_TGT1, ADDR_MIDBUF, BitVec.toNat_add]; omega))]
    have hmem2t_sc : ∀ a : Word, a.toNat < ADDR_CTRS.toNat + 32 → t.getMem a = s2.getMem a := fun a ha => by
      rw [hmemEp, hmemVD,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_CTRS, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_ofNat] at ha ⊢; omega)),
        hmemMI,
        hmem3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_CTRS, ADDR_NARR, BitVec.toNat_ofNat] at ha ⊢; omega)]
    refine ⟨_, _, t,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hst5_le ⊢; omega,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hst5_le ⊢; omega,
      (((((hst1.trans hst2).trans hst3).trans hstMI).trans hst5).trans hstVD).trans hstEp,
      by have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [htpc, ← hmemEp, h0, hs1_sp0],
      by rw [hvalT, if_pos rfl, hregEp .x10 (by decide), hs6, SymState.toState_getReg]; simp [usSymValidDone.res, RegFile.get, E.eval],
      ?_, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_,
        by rw [hmem2t_sc ADDR_SALT (by decide), hs2_salt0],
        by rw [hmem2t_sc (ADDR_SALT + 8#64) (by decide), hs2_salt1],
        by rw [hmem2t_sc (ADDR_SALT + 16#64) (by decide), hs2_salt2],
        fun l => by rw [hmem2t_sc _ (by have := l.isLt; simp [ADDR_CTRS, BitVec.toNat_add]; omega), hs2_ctrs l]⟩
      · intro i
        have hi := i.isLt; unfold N_CHAIN at hi
        have hcn := hs3_cnodes i (Nat.zero_le _)
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEp, hmemVD, hmem5 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemMI]
          exact hcn.1
        · rw [hmemEp, hmemVD, hmem5 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemMI]
          exact hcn.2
        · rw [hmemEp, hmemVD, hs5_q ⟨i.val, by unfold N_NODES; omega⟩, hmemMI,
            hs3_q ⟨i.val, by unfold N_NODES; omega⟩,
            hmem2 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> (right; simp [ADDR_NARR, ADDR_CTRS, ADDR_HMSG_TGT1, ADDR_MIDBUF, BitVec.toNat_add]; omega)),
            hs1_q ⟨i.val, by unfold N_NODES; omega⟩]
          rw [decodeSig_eq_sigFromNodes raw, sigChainNode_sigFromNodes]; rfl
      · intro j
        have hj := j.isLt; unfold N_MERKLE at hj
        have hmn := hs5_mnodes j (Nat.zero_le _)
        refine ⟨by rw [hmemEp, hmemVD]; exact hmn.1, by rw [hmemEp, hmemVD]; exact hmn.2, ?_⟩
        rw [hmemEp, hmemVD, hs5_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩, hmemMI,
          hs3_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩,
          hmem2 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (right; simp [ADDR_NARR, N_CHAIN, ADDR_CTRS, ADDR_HMSG_TGT1, ADDR_MIDBUF, BitVec.toNat_add]; omega)),
          hs1_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩, sigMerkleNode_decodeSig_q raw j]
        rfl
    · -- `RegsPreserved unpackSigClob s t`
      intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [ht1, ← hmemEp, h0, hs1_sp0]
      · by_cases hr2 : r = .x2
        · subst hr2; rw [ht2, hsp]
        · by_cases hr8 : r = .x8
          · subst hr8; rw [ht8, ← hmemEp, hmem1t_sp 8 (by decide), hs1_sp8]
          · by_cases hr9 : r = .x9
            · subst hr9; rw [ht9, ← hmemEp, hmem1t_sp 16 (by decide), hs1_sp16]
            · by_cases hr18 : r = .x18
              · subst hr18; rw [ht18, ← hmemEp, hmem1t_sp 24 (by decide), hs1_sp24]
              · by_cases hr19 : r = .x19
                · subst hr19; rw [ht19, ← hmemEp, hmem1t_sp 32 (by decide), hs1_sp32]
                · by_cases hr20 : r = .x20
                  · subst hr20; rw [ht20, ← hmemEp, hmem1t_sp 40 (by decide), hs1_sp40]
                  · by_cases hr21 : r = .x21
                    · subst hr21; rw [ht21, ← hmemEp, hmem1t_sp 48 (by decide), hs1_sp48]
                    · have hne : ∀ c ∈ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31], r ≠ c := by
                        intro c hc heq; subst heq
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        all_goals first | exact hr1 rfl | exact hr2 rfl | exact hr8 rfl | exact hr9 rfl |
                          exact hr18 rfl | exact hr19 rfl | exact hr20 rfl | exact hr21 rfl |
                          exact hr (by decide)
                      rw [hregEp r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hregVD r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hreg5 r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hregMI r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hreg3 r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hreg2 r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hreg1 r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl)]
    · -- `MemEqOutside`
      intro a ha
      have h0 := ha (ADDR_SALT.toNat, ADDR_HMSG_TGT1.toNat + 8) (by simp)
      have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136) (by simp)
      have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      rw [hmemEp, hmemVD,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h3.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) id
          · exact h4.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) id),
        hmemMI,
        hmem3 a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          exact h3.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
        hmem2 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · simp only [ADDR_SALT, ADDR_CTRS, ADDR_HMSG_TGT1, BitVec.toNat_ofNat] at h0 ⊢; omega
          · simp only [ADDR_SALT, ADDR_HMSG_TGT1, BitVec.toNat_ofNat] at h0 ⊢; omega
          · exact h1),
        hmem1 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> assumption)]
  · -- Invalid tail path (`[289]` + epilogue `[290..298]`)
    have hvalF : (decodeSig raw).validTail = false := by rw [hvt_eq, decide_eq_false_iff_not]; exact hval
    have hs1_pc' : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 289) := by rw [hs1_pc, if_neg hval]
    have hstID := symRun_reloc usSymInvalidDone usIndepInvalidDone (usSub 289 1 usBlkInvalidDone rfl (by decide)) s1 hs1_pc'
      (by simp [Result.obligs, usSymInvalidDone.res, Oblig.all])
    set s2 := usSymInvalidDone.res.st.toState s1 (usSymInvalidDone.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 289)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 290) := by
      rw [hs2, SymState.toState_pc]; simp only [usSymInvalidDone.res, E.eval]; decide
    have hregID : RegsPreserved [.x10] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemID : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilInvalidDone s1 _
    have hs2_2 : s2.getReg .x2 = US_SP_FRAME := by rw [hregID .x2 (by decide), hs1_2]
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      us_epilogue s2 hs2_pc hs2_2
    refine ⟨_, _, t,
      by simp only [usSymInvalidDone.res]; omega,
      by simp only [usSymInvalidDone.res]; omega,
      (hst1.trans hstID).trans hstEp,
      by rw [htpc, hmemID, hs1_sp0],
      by rw [hvalF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hregEp .x10 (by decide), hs2, SymState.toState_getReg]; simp [usSymInvalidDone.res, RegFile.get, E.eval],
      fun h => absurd h (by rw [hvalF]; decide),
      ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [ht1, hmemID, hs1_sp0]
      · by_cases hr2 : r = .x2
        · subst hr2; rw [ht2, hsp]
        · by_cases hr8 : r = .x8
          · subst hr8; rw [ht8, hmemID, hs1_sp8]
          · by_cases hr9 : r = .x9
            · subst hr9; rw [ht9, hmemID, hs1_sp16]
            · by_cases hr18 : r = .x18
              · subst hr18; rw [ht18, hmemID, hs1_sp24]
              · by_cases hr19 : r = .x19
                · subst hr19; rw [ht19, hmemID, hs1_sp32]
                · by_cases hr20 : r = .x20
                  · subst hr20; rw [ht20, hmemID, hs1_sp40]
                  · by_cases hr21 : r = .x21
                    · subst hr21; rw [ht21, hmemID, hs1_sp48]
                    · have hne : ∀ c ∈ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30], r ≠ c := by
                        intro c hc heq; subst heq
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        all_goals first | exact hr1 rfl | exact hr2 rfl | exact hr8 rfl | exact hr9 rfl |
                          exact hr18 rfl | exact hr19 rfl | exact hr20 rfl | exact hr21 rfl |
                          exact hr (by decide)
                      rw [hregEp r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hregID r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl),
                        hreg1 r (fun hm => hne r (reg_mem_of_subset rfl hm) rfl)]
    · intro a ha
      have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      rw [hmemEp, hmemID, hmem1 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> assumption)]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
