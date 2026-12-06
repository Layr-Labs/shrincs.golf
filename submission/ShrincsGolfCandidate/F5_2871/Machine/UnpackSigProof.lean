import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigTail
import ShrincsGolfCandidate.F5_2871.Machine.GcVerify

/-!
# F5_2871 `unpack_sig` Phase 3 & Full Specification (`UnpackSigProof.lean`, n2851 Radix-19: chain mid 4, Merkle mid 11,
  `MIDBUF` = `remMid 6 ++ midLo 952`, digits base 19)

Proves:
- Shared Merkle byte/bit offset functions (`merkleByteOff`, `merkleBitOff`, `merkleCarryP`)
- `us_chain_loop` (`VF_CODE_unpack_sig[137..155]`, 135 chain nodes)
- `us_merkle_dispatch` (`[158..174]`) and `us_merkle_loop` (`[158..224]`, 42 Merkle nodes,
  both uncarried and carried `auth[l][0]` branches)
- `unpackSig_spec`: full RV64IM refinement of `VF_CODE_unpack_sig` (`sp = DATA_BASE`),
  returning `a0 = 0 ↔ (decodeSig raw).validTail` and establishing `SigInMem t (decodeSig raw)`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.CtrMix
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
  if j = 41 then 16
  else 0

/-- `s5` after the dispatch: the rank layer `l` for the four a1 slots (`5, 15, 25, 34`), else `merkleCarryP`. -/
def merkleS5 (j : Nat) : Nat :=
  if j = 5 then 0 else if j = 15 then 1 else if j = 25 then 2 else if j = 34 then 3 else merkleCarryP j

/-- Low-byte width of node `j` in `merkleLo`: 12 for the a1 rank slots and the gate slot `41`. -/
def merkleLoBytes (j : Nat) : Nat :=
  if merkleCarryP j = 0 ∧ ¬ (j = 5 ∨ j = 15 ∨ j = 25 ∨ j = 34) then 14 else 12

/-- Mid-bit width of node `j` in `mMid` (n2851: `11` uncarried, `27 - 16 = 11` gate; none for the rank slots). -/
def merkleMidBits (j : Nat) : Nat :=
  if (j = 5 ∨ j = 15 ∨ j = 25 ∨ j = 34) then 0 else if merkleCarryP j = 0 then 11 else 27 - merkleCarryP j

def merkleByteOff (j : Nat) : Nat :=
  if j ≤ 5 then 2025 + 14 * j
  else if j ≤ 15 then 2107 + 14 * (j - 6)
  else if j ≤ 25 then 2245 + 14 * (j - 16)
  else if j ≤ 34 then 2383 + 14 * (j - 26)
  else if j ≤ 41 then 2507 + 14 * (j - 35)
  else 2603

/-- Bit offset of node `j`'s mid bits in `allMid` (`958` b; chain mids `[0, 540)` come first). -/
def merkleBitOff (j : Nat) : Nat :=
  if j ≤ 5 then 540 + 11 * j
  else if j ≤ 15 then 595 + 11 * (j - 6)
  else if j ≤ 25 then 694 + 11 * (j - 16)
  else if j ≤ 34 then 793 + 11 * (j - 26)
  else 881 + 11 * (j - 35)

theorem merkleByteOff_succ (j : Nat) (hj : j < 42) :
    merkleByteOff (j + 1) = merkleByteOff j + merkleLoBytes j := by
  interval_cases j <;> decide

theorem merkleBitOff_succ (j : Nat) (hj : j < 42) :
    merkleBitOff (j + 1) = merkleBitOff j + merkleMidBits j := by
  interval_cases j <;> decide

theorem merkleByteOff_le (j : Nat) (hj : j < 42) :
    merkleByteOff j + merkleLoBytes j ≤ 2603 := by
  interval_cases j <;> decide

theorem merkleBitOff_le (j : Nat) (hj : j < 42) :
    merkleBitOff j + merkleMidBits j ≤ 958 := by
  interval_cases j <;> decide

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

/-! ### n2851 tail / mid shapes (`tail @21776 · 1024`, `midLo @20824 · 952`, `remMid` = low 6 top bits) -/

/-- The tail's top part above the counters and the rank digits (`remMid 6 ++ salt 129` as a number). -/
def usTop (raw : Bytes SIG_BYTES) : Nat :=
  (raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD

/-- The full `958`-bit mid as the machine rebuilds it in `MIDBUF` (`remMid` written to byte `119`). -/
def usAllMid (raw : Bytes SIG_BYTES) : BitVec 958 :=
  BitVec.ofNat 6 (usTop raw % 2 ^ 6) ++ raw.extractLsb' 20824 952

private theorem topBits_remMid (x : Nat) : (BitVec.ofNat TOP_BITS x).extractLsb' 0 6 = BitVec.ofNat 6 (x % 2 ^ 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofNat, TOP_BITS,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide)), Nat.mod_mod]

private theorem decodeSig_eq_sigFromNodes (raw : Bytes SIG_BYTES) :
    let tailNat := (raw.extractLsb' 21776 1024).toNat
    let cm := tailNat / 19 ^ N_QUINTS % CTR_PROD
    let uNat := tailNat / 19 ^ N_QUINTS / CTR_PROD
    let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (uNat / RANK_PROD)
    let allMid : BitVec 958 := topBits.extractLsb' 0 6 ++ raw.extractLsb' 20824 952
    decodeSig raw = sigFromNodes
      (fun i => mkNodeC ((raw.extractLsb' 0 16200).extractLsb' (120 * i.val) 120)
                        ((allMid.extractLsb' 0 540).extractLsb' (4 * i.val) 4)
                        ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode (raw.extractLsb' 16200 4624) (allMid.extractLsb' 540 418) (rankUnpack (uNat % RANK_PROD))
        (fun j => ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
      (topBits.extractLsb' 6 129)
      (BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩)) (BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩))
      (BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩)) (BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩))
      (decide (tailNat < TAIL_LIMIT)) := rfl

/-- `decodeSig` with the machine's `MIDBUF` mid (`usAllMid`). -/
private theorem decodeSig_eq_sigFromNodes' (raw : Bytes SIG_BYTES) :
    let tailNat := (raw.extractLsb' 21776 1024).toNat
    let cm := tailNat / 19 ^ N_QUINTS % CTR_PROD
    let uNat := tailNat / 19 ^ N_QUINTS / CTR_PROD
    decodeSig raw = sigFromNodes
      (fun i => mkNodeC ((raw.extractLsb' 0 16200).extractLsb' (120 * i.val) 120)
                        (((usAllMid raw).extractLsb' 0 540).extractLsb' (4 * i.val) 4)
                        ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ i.val) % 19, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode (raw.extractLsb' 16200 4624) ((usAllMid raw).extractLsb' 540 418) (rankUnpack (uNat % RANK_PROD))
        (fun j => ⟨(tailNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩))
      ((BitVec.ofNat TOP_BITS (usTop raw)).extractLsb' 6 129)
      (BitVec.ofNat 23 (ctrUnpack cm ⟨0, by decide⟩)) (BitVec.ofNat 23 (ctrUnpack cm ⟨1, by decide⟩))
      (BitVec.ofNat 23 (ctrUnpack cm ⟨2, by decide⟩)) (BitVec.ofNat 22 (ctrUnpack cm ⟨3, by decide⟩))
      (decide (tailNat < TAIL_LIMIT)) := by
  intro tailNat cm uNat
  rw [decodeSig_eq_sigFromNodes raw, topBits_remMid]
  try rfl

/-- Salt words: the salt is bits `6..134` of `top` (`salt = top / 2^6`). -/
private theorem salt_words (S : Nat) (hS : S < 2 ^ 135) :
    saltLo ((BitVec.ofNat TOP_BITS S).extractLsb' 6 129) = BitVec.ofNat 64 ((S / 2 ^ 6 / 2 ^ (64 * 0)) % 2 ^ 64) ∧
    saltHi ((BitVec.ofNat TOP_BITS S).extractLsb' 6 129) = BitVec.ofNat 64 ((S / 2 ^ 6 / 2 ^ (64 * 1)) % 2 ^ 64) ∧
    BitVec.ofNat 64 (saltTop1 ((BitVec.ofNat TOP_BITS S).extractLsb' 6 129)) =
      BitVec.ofNat 64 ((S / 2 ^ 6 / 2 ^ (32 * 4)) % 2 ^ 32) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [saltLo, TOP_BITS, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [saltHi, TOP_BITS, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · congr 1
    simp only [saltTop1, TOP_BITS, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

/-- The decoded counter word (`zeroExtend 64`) is the mixed-radix digit the machine stores. -/
private theorem decodeSig_ctr64 (raw : Bytes SIG_BYTES) (l : Fin 4) :
    ((decodeSig raw).ht l).ctr.zeroExtend 64 =
      BitVec.ofNat 64 (ctrUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS) l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← decodeSig_ctr_toNat raw l]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem carried_shift_lo_eq (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 16)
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

private theorem carried_shift_hi_eq (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 16)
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
  by_cases hlt : b < P
  · have h59 : b < 59 := by omega
    have h64b : 64 + b < 123 := by omega
    have hpow : 2 ^ (64 + b) = 2 ^ (64 - P + b) * 2 ^ P := by rw [← pow_add]; congr 1; omega
    simp only [hlt, h59, h64b, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and,
      v0, BitVec.getLsbD_extractLsb', show 64 - P + b < 64 by omega, Nat.zero_add]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P),
      ← Nat.shiftRight_eq_div_pow, ← Nat.testBit, ← BitVec.getLsbD, BitVec.getLsbD_append]
    simp [show 64 - P + b < 96 by omega]
  · have hv0f : v0.getLsbD (64 - P + b) = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le v0.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    have hbp : b - P < 64 := by omega
    simp only [hlt, hv0f, hbp, decide_true, decide_false, Bool.not_false, Bool.false_or, Bool.true_and, hv1_bit (b - P) hbp]
    by_cases h59 : b < 59
    · have h64b : 64 + b < 123 := by omega
      have hpow : 2 ^ (64 + b) = 2 ^ (64 + (b - P)) * 2 ^ P := by rw [← pow_add]; congr 1; omega
      simp only [h59, h64b, decide_true, Bool.true_and]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P),
        ← Nat.shiftRight_eq_div_pow, ← Nat.testBit, ← BitVec.getLsbD]
    · simp only [h59, decide_false, Bool.false_and]
      have hhi : 27 - P + 96 ≤ 64 + (b - P) := by omega
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (mid ++ lo96).isLt (Nat.pow_le_pow_right (by decide) hhi))]; rfl

/-! ### a1 Rank Slots (`j = 5, 15, 25, 34`): Word Shapes -/

/-- a1 node-digit slot read by `us_rank` (`ld t1, 0(0x10e0 + 8·l)`), written by `mix_unpack`. -/
def rkDigitAddr (l : Nat) : Word := ADDR_DSCR + BitVec.ofNat 64 (8 * l)

/-- The carried-target radix `T_l` as `us_rank` loads it (`t2`; n2851 Radix-19). -/
def rkT (l : Nat) : Nat := if l < 2 then 46611 else if l = 2 then 40393 else 33093

private theorem rk_mul_eq (d T : Nat) : BitVec.ofNat 64 d * BitVec.ofNat 64 T = BitVec.ofNat 64 (T * d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod, Nat.mul_comm]

private theorem rk_or_eq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 27) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 32) = BitVec.ofNat 64 (a + 2 ^ 32 * b) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : 2 ^ 32 * b < 2 ^ 64 := by omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.shiftLeft_eq, Nat.mul_comm b, Nat.mod_eq_of_lt h4,
    Nat.mod_eq_of_lt (show a + 2 ^ 32 * b < 2 ^ 64 by omega), Nat.add_comm a, Nat.two_pow_add_eq_or_of_lt ha]
  exact Nat.or_comm _ _

/-- The stored high word of a rank node: `lo32 ||| (d · T) << 32` (`mul`, `slli 32`, `or`). -/
private theorem rk_word1 (lo d T : Nat) (hlo : lo < 2 ^ 32) (hdT : T * d < 2 ^ 27) (C : Word)
    (hC : C = BitVec.ofNat 64 T) :
    BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 d * C) <<< 32 = BitVec.ofNat 64 (lo + 2 ^ 32 * (T * d)) := by
  subst hC; rw [rk_mul_eq, rk_or_eq _ _ hlo hdT]

private theorem rankNode_words (l : Fin 4) (lo96 : BitVec 96) (d : Nat) (hd : htT l * d < 2 ^ 27) (q : Fin 19) :
    (mkRankNodeM l lo96 d q).1 = lo96.extractLsb' 0 64 ∧
    (mkRankNodeM l lo96 d q).2.1.zeroExtend 64 =
      BitVec.ofNat 64 ((lo96.extractLsb' 64 32).toNat + 2 ^ 32 * (htT l * d)) := by
  have hlo := lo96.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [mkRankNodeM, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    generalize htT l * d = X at hd ⊢
    have hV : lo96.toNat + 2 ^ 96 * X < 2 ^ 123 := by omega
    rw [Nat.mod_eq_of_lt hV]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [mkRankNodeM, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    generalize htT l * d = X at hd ⊢
    have hV : lo96.toNat + 2 ^ 96 * X < 2 ^ 123 := by omega
    rw [Nat.mod_eq_of_lt hV]
    omega

private theorem rk_lo_hi (raw : Bytes SIG_BYTES) (off : Nat) :
    raw.extractLsb' (8 * off) 64 = (raw.extractLsb' (8 * off) 96).extractLsb' 0 64 ∧
    raw.extractLsb' (8 * (off + 8)) 32 = (raw.extractLsb' (8 * off) 96).extractLsb' 64 32 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show b < 96 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 96 by omega,
      show 8 * off + (64 + b) = 8 * (off + 8) + b by omega]

private theorem decodeMerkleNode_rank5 (raw : Bytes SIG_BYTES) :
    sigMerkleNode (decodeSig raw) ⟨5, by decide⟩ =
      mkRankNodeM ⟨0, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 5) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨0, by decide⟩)
        ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 5)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, decodeMerkleNode_5, rankUnpack_mod,
    hnest _ 16200 4624 560 96 (by decide), show merkleByteOff 5 = 2095 by decide]

private theorem decodeMerkleNode_rank15 (raw : Bytes SIG_BYTES) :
    sigMerkleNode (decodeSig raw) ⟨15, by decide⟩ =
      mkRankNodeM ⟨1, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 15) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨1, by decide⟩)
        ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 15)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, decodeMerkleNode_15, rankUnpack_mod,
    hnest _ 16200 4624 1664 96 (by decide), show merkleByteOff 15 = 2233 by decide]

private theorem decodeMerkleNode_rank25 (raw : Bytes SIG_BYTES) :
    sigMerkleNode (decodeSig raw) ⟨25, by decide⟩ =
      mkRankNodeM ⟨2, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 25) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨2, by decide⟩)
        ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 25)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, decodeMerkleNode_25, rankUnpack_mod,
    hnest _ 16200 4624 2768 96 (by decide), show merkleByteOff 25 = 2371 by decide]

private theorem decodeMerkleNode_rank34 (raw : Bytes SIG_BYTES) :
    sigMerkleNode (decodeSig raw) ⟨34, by decide⟩ =
      mkRankNodeM ⟨3, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 34) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨3, by decide⟩)
        ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 34)) % 19, Nat.mod_lt _ (by decide)⟩ := by
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, decodeMerkleNode_34, rankUnpack_mod,
    hnest _ 16200 4624 3760 96 (by decide), show merkleByteOff 34 = 2495 by decide]

/-! ### Phase 3 Symbolic Blocks (`us_chain_loop`, `us_merkle_loop`, exits) -/

private def usBlkC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 137).take 2
private def usBlkC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 140).take 3
private def usBlkC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 144).take 3
private def usBlkC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 148).take 8
private def usBlkMInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 156).take 2

private def usBlkMChk5 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 158).take 3
private def usBlkMHit5 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 161).take 2
private def usBlkMChk15 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 163).take 2
private def usBlkMHit15 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 165).take 2
private def usBlkMChk25 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 167).take 2
private def usBlkMHit25 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 169).take 2
private def usBlkMChk34 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 171).take 2
private def usBlkMHit34 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 173).take 2

private def usBlkMU1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 175).take 2
private def usBlkMU2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 178).take 3
private def usBlkMU3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 182).take 3
private def usBlkMU4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 186).take 6

private def usBlkMC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 192).take 2
private def usBlkMC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 195).take 3
private def usBlkMC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 199).take 5
private def usBlkMC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 205).take 17

private def usBlkMNext : List (BitVec 32) := (VF_CODE_unpack_sig.drop 222).take 3
private def usBlkValidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 225).take 2
private def usBlkInvalidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 227).take 1

shrincs_block usSymC1 := symRun {} usBlkC1 0x1000#64 4
shrincs_block usSymC2 := symRun {} usBlkC2 0x1000#64 5
shrincs_block usSymC3 := symRun {} usBlkC3 0x1000#64 5
shrincs_block usSymC4 := symRun {} usBlkC4 0x1000#64 10
shrincs_block usSymMInit := symRun {} usBlkMInit 0x1000#64 4

shrincs_block usSymMChk5 := symRun {} usBlkMChk5 0x1000#64 5
shrincs_block usSymMHit5 := symRun {} usBlkMHit5 0x1000#64 4
shrincs_block usSymMChk15 := symRun {} usBlkMChk15 0x1000#64 4
shrincs_block usSymMHit15 := symRun {} usBlkMHit15 0x1000#64 4
shrincs_block usSymMChk25 := symRun {} usBlkMChk25 0x1000#64 4
shrincs_block usSymMHit25 := symRun {} usBlkMHit25 0x1000#64 4
shrincs_block usSymMChk34 := symRun {} usBlkMChk34 0x1000#64 4
shrincs_block usSymMHit34 := symRun {} usBlkMHit34 0x1000#64 4

shrincs_block usSymMU1 := symRun {} usBlkMU1 0x1000#64 4
shrincs_block usSymMU2 := symRun {} usBlkMU2 0x1000#64 5
shrincs_block usSymMU3 := symRun {} usBlkMU3 0x1000#64 5
shrincs_block usSymMU4 := symRun {} usBlkMU4 0x1000#64 8

shrincs_block usSymMC1 := symRun {} usBlkMC1 0x1000#64 4
shrincs_block usSymMC2 := symRun {} usBlkMC2 0x1000#64 5
shrincs_block usSymMC3 := symRun {} usBlkMC3 0x1000#64 7
shrincs_block usSymMC4 := symRun {} usBlkMC4 0x1000#64 20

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
private theorem usIndepMU1 : allPcIndep usBlkMU1 = true := by decide
private theorem usIndepMU2 : allPcIndep usBlkMU2 = true := by decide
private theorem usIndepMU3 : allPcIndep usBlkMU3 = true := by decide
private theorem usIndepMU4 : allPcIndep usBlkMU4 = true := by decide
private theorem usIndepMC1 : allPcIndep usBlkMC1 = true := by decide
private theorem usIndepMC2 : allPcIndep usBlkMC2 = true := by decide
private theorem usIndepMC3 : allPcIndep usBlkMC3 = true := by decide
private theorem usIndepMC4 : allPcIndep usBlkMC4 = true := by decide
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
private theorem usMemNilMU1 : usSymMU1.res.st.mem = [] := rfl
private theorem usMemNilMU3 : usSymMU3.res.st.mem = [] := rfl
private theorem usMemNilMC1 : usSymMC1.res.st.mem = [] := rfl
private theorem usMemNilMNext : usSymMNext.res.st.mem = [] := rfl
private theorem usMemNilValidDone : usSymValidDone.res.st.mem = [] := rfl
private theorem usMemNilInvalidDone : usSymInvalidDone.res.st.mem = [] := rfl

/-! ### `us_chain_loop` (`[137..155]`, 135 chain nodes) -/

private theorem us_chain_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 958)
    (hallMid : allMid = usAllMid raw) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1536) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 (4 * i) →
      ∃ t,
        Steps verifyImage s (155 * rem) (155 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 156) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2025) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = 540#64 ∧
        (∀ k : Fin N_CHAIN, i ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val)) = (sigChainNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 8)) = (sigChainNode (decodeSig raw) k).2.1.zeroExtend 64) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw hmid h8 h9 h18 h19 h20
    have hi_lt : i < N_CHAIN := by omega
    have hi136 : i < 135 := hi_lt
    -- [137..138] + `jal load_le_bytes(8)` [139]
    have hst1 := symRun_reloc usSymC1 usIndepC1 (usSub 137 2 usBlkC1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymC1.res, Oblig.all])
    set s1 := usSymC1.res.st.toState s (usSymC1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 137)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 139) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilC1 s _
    have hfJ1 : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 604)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 139 0xda5ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfJ1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 604))) with hs2
    have hs2_pc : s2.pc = 0x167c#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 140) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstL1, hs3_pc, hs3_10, hregL1, hmemL1⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 15 * i)) 8
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymC1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymC1.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 140) := by rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemL1, hs2, jal_getMem, hmem1]
    have hs3_lo : s3.getReg .x10 = raw.extractLsb' (120 * i) 64 := by
      rw [hs3_10]
      have hrb : readBuffer s2 (BitVec.ofNat 64 (80 + 15 * i)).toNat 8 = readBuffer s (80 + 15 * i) 8 := by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
      rw [hrb, readBuffer_slice_eq' s 80 (15 * i) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      have hex : raw.extractLsb' (8 * (15 * i)) (8 * 8) = raw.extractLsb' (120 * i) 64 := by
        exact congrArg (raw.extractLsb' · 64) (by omega)
      rw [hex]; apply BitVec.eq_of_toNat_eq; simp
    -- [140..142] + `jal load_le_bytes(7)` [143]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregL1 .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregL1 .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    have hobl2 : usSymC2.res.obligs s3 := by
      simp only [Result.obligs, usSymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc usSymC2 usIndepC2 (usSub 140 3 usBlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := usSymC2.res.st.toState s3 (usSymC2.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 143) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymC2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x10, .x11] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8)] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 8) (by simp)
      simp only [usSymC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs4_lo : s4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = raw.extractLsb' (120 * i) 64 := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymC2.res, memEval, Addr.eval, E.eval, hs3_9, BitVec.add_zero, ↓reduceIte, hs3_lo]
    have hfJ2 : fetch verifyImage s4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 620)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 143 0xd95ff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfJ2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 620))) with hs5
    have hs5_pc : s5.pc = 0x167c#64 := by change s4.pc + _ = _; rw [hs4_pc]; decide
    have hs5_ra : s5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hs5, jal_getReg_x1, hs4_pc]; decide
    obtain ⟨s6, hstL2, hs6_pc, hs6_10, hregL2, hmemL2⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s5 hs5_pc (BitVec.ofNat 64 (80 + 15 * i + 8)) 7
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [usSymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [usSymC2.res, RegFile.get, E.eval])
    rw [hs5_ra] at hs6_pc
    have hs6_pc' : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 144) := by rw [hs6_pc]; decide
    have hs6_hi56 : s6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hs6_10]
      have hrb : readBuffer s5 (BitVec.ofNat 64 (80 + 15 * i + 8)).toNat 7 = readBuffer s (80 + (15 * i + 8)) 7 := by
        rw [bv_ofNat_toNat_of_lt (by omega), show 80 + 15 * i + 8 = 80 + (15 * i + 8) by omega]
        apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s5.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) = s.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) := by
          have h1 : s5.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) = s4.getByte (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) := by
            unfold MachineState.getByte; rw [hs5, jal_getMem]
          rw [h1, hmem2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + (15 * i + 8) + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]
        rw [hb]
      rw [hrb, readBuffer_slice_eq' s 80 (15 * i + 8) 7 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      congr 1; exact congrArg (fun x => (raw.extractLsb' x 56).toNat) (by omega)
    -- [144..146] + `jal bit_get(6)` [147]
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (4 * i) := by
      rw [hregL2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregL1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    have hst3 := symRun_reloc usSymC3 usIndepC3 (usSub 144 3 usBlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, usSymC3.res, Oblig.all])
    set s7 := usSymC3.res.st.toState s6 (usSymC3.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 144)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 147) := by
      rw [hs7, SymState.toState_pc]; simp only [usSymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11, .x21] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilC3 s6 _
    have hfJ3 : fetch verifyImage s7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 720)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 147 0xd31ff0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfJ3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 720))) with hs8
    have hs8_pc : s8.pc = 0x1628#64 := by change s7.pc + _ = _; rw [hs7_pc]; decide
    have hs8_ra : s8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 148) := by rw [hs8, jal_getReg_x1, hs7_pc]; decide
    have hmid8 : MidBufHolds s8 (allMid.zeroExtend 1536) := fun k hk => by
      have h1 : s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem]
      rw [h1, hmem2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      have h2 : s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmem03]
      rw [h2]; exact hmid k hk
    obtain ⟨s9, hstBG, hs9_pc, hs9_10, hregBG, hmemBG⟩ :=
      bitGet_spec codeAt_VF_bit_get s8 hs8_pc (allMid.zeroExtend 1536) hmid8 (4 * i) 4
        (by omega) (by decide) (by decide)
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [usSymC3.res, RegFile.get, E.eval, hs6_20])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [usSymC3.res, RegFile.get, E.eval])
    rw [hs8_ra] at hs9_pc
    have hs9_pc' : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 148) := by rw [hs9_pc]; decide
    have hs9_mid : s9.getReg .x10 = (allMid.extractLsb' (4 * i) 4).zeroExtend 64 := by
      rw [hs9_10]; exact congrArg (BitVec.zeroExtend 64) (by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show 4 * i + b < 1536 by omega, show 4 * i + b < 958 by omega])
    -- [148..155]: combine hi, store `8(s1)`, bump pointers & branch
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
      simp only [usSymC3.res, RegFile.get, E.eval, hs6_hi56]
    have hobl4 : usSymC4.res.obligs s9 := by
      simp only [Result.obligs, usSymC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst4 := symRun_reloc usSymC4 usIndepC4 (usSub 148 8 usBlkC4 rfl (by decide)) s9 hs9_pc' hobl4
    set s10 := usSymC4.res.st.toState s9 (usSymC4.res.pc.eval s9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 148)) - 0x1000#64)) with hs10
    have hreg4 : RegsPreserved [.x8, .x9, .x10, .x18, .x20, .x21] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmem4 : MemEqOutside [(ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16)] s9 s10 := by
      rw [hs10]; apply SymState.memEqOutside s9 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * i + 8, ADDR_NARR.toNat + 32 * i + 16) (by simp)
      simp only [usSymC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs9_9] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem010 : MemEqOutside [(ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 16)] s s10 := fun a ha => by
      have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * i + 16) (by simp)
      rw [hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem,
        hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
    have hq_pres : ∀ k : Fin N_NODES,
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k =>
      hmem010 _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        have := k.isLt; unfold N_NODES at this
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hreg010 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29] s s10 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs8, jal_getReg_ne _ _ _ hr1,
        hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs5, jal_getReg_ne _ _ _ hr1,
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs10_node :
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i)) = (sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).1 ∧
        s10.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * i + 8)) = (sigChainNode (decodeSig raw) ⟨i, hi_lt⟩).2.1.zeroExtend 64 := by
      have hsc : sigChainNode (decodeSig raw) ⟨i, hi_lt⟩ =
          mkNodeC ((raw.extractLsb' 0 16200).extractLsb' (120 * i) 120)
                  ((allMid.extractLsb' 0 540).extractLsb' (4 * i) 4)
                  ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ i) % 19, Nat.mod_lt _ (by decide)⟩ := by
        rw [hallMid, decodeSig_eq_sigFromNodes' raw]
        exact sigChainNode_sigFromNodes _ _ _ _ _ _ _ _ ⟨i, hi_lt⟩
      rw [hsc]
      constructor
      · rw [hmem4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem, hs4_lo]
        unfold mkNodeC; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show b < 120 by omega, show 120 * i + b < 16200 by omega]
      · rw [hs10, SymState.toState_getMem]
        simp only [usSymC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9_9, hs9_21, hs9_mid,
          show (56#64 : Word).toNat % 64 = 56 from rfl]
        have ha : ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
        rw [ha, if_pos rfl, chain_hi_reconstruct]
        unfold mkNodeC; dsimp only
        have hmEq : allMid.extractLsb' (4 * i) 4 = (allMid.extractLsb' 0 540).extractLsb' (4 * i) 4 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 4 * i + b < 540 by omega]
        have hlEq : raw.extractLsb' (120 * i + 64) 56 = ((raw.extractLsb' 0 16200).extractLsb' (120 * i) 120).extractLsb' 64 56 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 120 by omega,
            show 120 * i + (64 + b) < 16200 by omega, show 120 * i + 64 + b = 120 * i + (64 + b) by omega]
        rw [hmEq, hlEq]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 N_CHAIN) = decide (i + 1 < N_CHAIN) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by decide)]
    have hst010 : Steps verifyImage s 155 155 s10 :=
      Steps.of_eq (((((((((hst1.trans hstJ1).trans hstL1).trans hst2).trans hstJ2).trans hstL2).trans hst3).trans hstJ3).trans hstBG).trans hst4)
        (by simp only [usSymC1.res, usSymC2.res, usSymC3.res, usSymC4.res])
        (by simp only [usSymC1.res, usSymC2.res, usSymC3.res, usSymC4.res])
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (80 + 15 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_8]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hs10_9 : s10.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_9]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
    have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_20]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    cases m with
    | zero =>
      have hi1 : i + 1 = N_CHAIN := by omega
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 156) := by
        rw [hs10, SymState.toState_pc]; simp only [usSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show ¬ (i + 1 < N_CHAIN) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s10, by simpa using hst010, hs10_pc,
        by rw [hs10_8, hi1]; rfl, by rw [hs10_9, hi1], by rw [hs10_20, hi1]; rfl, ?_, hq_pres, hreg010, ?_⟩
      · intro k hk
        have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by have := k.isLt; unfold N_CHAIN at this hi; dsimp; omega)
        subst hkeq; exact hs10_node
      · exact hmem010.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega)
    | succ m' =>
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) := by
        rw [hs10, SymState.toState_pc]; simp only [usSymC4.res, E.eval, BinOp.eval, CmpOp.eval,
          hs9_18, hs9_19, hcmp, show i + 1 < N_CHAIN by omega, decide_true, ↓reduceIte]
        decide
      have hraw10 : readBuffer s10 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [hmem010.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
      have hmid10 : MidBufHolds s10 (allMid.zeroExtend 1536) := fun k hk => by
        rw [hmem010.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hmid k hk
      obtain ⟨t, hstT, htpc, ht8, ht9, ht20, htnodes, htq, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s10 hs10_pc hraw10 hmid10 hs10_8 hs10_9
          (by rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_18, bv_ofNat_add])
          (by rw [hreg4 .x19 (by decide), hs9_19]) hs10_20
      refine ⟨t, Steps.of_eq (hst010.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ht20, ?_,
        fun k => (htq k).trans (hq_pres k), hreg010.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htnodes k hgt
        · have hkeq : k = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          constructor
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_node.1
          · rw [hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
            exact hs10_node.2
      · refine (hmem010.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * i, ADDR_NARR.toNat + 32 * N_CHAIN) (by simp); omega

/-! ### a1 `us_rank` (`VF_CODE_us_rank` at `0x14e8`, n2852): rank-carried nodes `j = 5, 15, 25, 34` -/

private def urkBlkA : List (BitVec 32) := (VF_CODE_us_rank.drop 0).take 2
private def urkBlkB : List (BitVec 32) := (VF_CODE_us_rank.drop 3).take 3
private def urkBlkC : List (BitVec 32) := (VF_CODE_us_rank.drop 7).take 9
private def urkBlkD : List (BitVec 32) := (VF_CODE_us_rank.drop 16).take 3
private def urkBlkE21 : List (BitVec 32) := (VF_CODE_us_rank.drop 21).take 6
private def urkBlkE19 : List (BitVec 32) := (VF_CODE_us_rank.drop 19).take 8

shrincs_block urkSymA := symRun {} urkBlkA 0x1000#64 4
shrincs_block urkSymB := symRun {} urkBlkB 0x1000#64 5
shrincs_block urkSymC := symRun {} urkBlkC 0x1000#64 11
shrincs_block urkSymD := symRun {} urkBlkD 0x1000#64 5
shrincs_block urkSymE21 := symRun {} urkBlkE21 0x1000#64 8
shrincs_block urkSymE19 := symRun {} urkBlkE19 0x1000#64 10

private theorem urkIndepA : allPcIndep urkBlkA = true := by decide
private theorem urkIndepB : allPcIndep urkBlkB = true := by decide
private theorem urkIndepC : allPcIndep urkBlkC = true := by decide
private theorem urkIndepD : allPcIndep urkBlkD = true := by decide
private theorem urkIndepE21 : allPcIndep urkBlkE21 = true := by decide
private theorem urkIndepE19 : allPcIndep urkBlkE19 = true := by decide
private theorem urkMemNilA : urkSymA.res.st.mem = [] := rfl
private theorem urkMemNilC : urkSymC.res.st.mem = [] := rfl
private theorem urkMemNilD : urkSymD.res.st.mem = [] := rfl

private theorem urkSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_us_rank.drop idx).take len = blk) (hb : idx + len ≤ 27) :
    CodeAt verifyImage (0x14e8#64 + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_us_rank idx len (by have : VF_CODE_us_rank.length = 27 := rfl; omega)

/-- `us_rk` (`0x14e8`, `s5 = l`): `lo64 = load8(s0)`, `0(s1) = lo64`; `hi32 = load4(s0 + 8)`;
    `8(s1) = hi32 ||| (d_l · T_l) << 32` with `d_l = ld (ADDR_DSCR + 8 l)`; `s0 += 12`; back to `[222]`. -/
private theorem us_rank_node (raw : Bytes SIG_BYTES) (l off idx d : Nat) (hl : l < 4)
    (hoff : off + 12 ≤ SIG_BYTES) (hidx : idx < N_NODES) (hdT : rkT l * d < 2 ^ 27)
    (s : MachineState) (hpc : s.pc = 0x14e8#64)
    (hraw : readBuffer s 80 SIG_BYTES = raw)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (80 + off))
    (h9 : s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * idx))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 l)
    (hd : s.getMem (rkDigitAddr l) = BitVec.ofNat 64 d) :
    ∃ st cyc t,
      st ≤ 121 ∧ cyc ≤ 124 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 222) ∧
      t.getReg .x8 = BitVec.ofNat 64 (80 + off + 12) ∧
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = raw.extractLsb' (8 * off) 64 ∧
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8)) =
        BitVec.ofNat 64 ((raw.extractLsb' (8 * (off + 8)) 32).toNat + 2 ^ 32 * (rkT l * d)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s t ∧
      MemEqOutside [(ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 16)] s t := by
  have hoff' : off + 12 ≤ 2850 := hoff
  have hidx' : idx < 177 := hidx
  have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  -- `[0..1]` + `jal load_le_bytes(8)` `[2]`
  have hpcA : s.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; decide
  have hstA := symRun_reloc urkSymA urkIndepA (urkSub 0 2 urkBlkA rfl (by decide)) s hpcA
    (by simp [Result.obligs, urkSymA.res, Oblig.all])
  set r1 := urkSymA.res.st.toState s (urkSymA.res.pc.eval s + ((0x14e8#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hr1
  have hr1_pc : r1.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 2) := by
    rw [hr1, SymState.toState_pc]; simp only [urkSymA.res, E.eval]; decide
  have hregA : RegsPreserved [.x10, .x11] s r1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, r1.getMem a = s.getMem a := SymState.memEq_of_nil urkMemNilA s _
  have hfJ1 : fetch verifyImage r1 = some (.base (.JAL .x1 (BitVec.ofNat 21 396))) := by
    rw [CodeAt.fetch_at codeAt_VF_us_rank 2 0x18c000ef#32 rfl r1 hr1_pc]; rfl
  have hstJ1 := Steps.of_jal_ra hfJ1
  set r2 := (r1.setReg .x1 (r1.pc + 4#64)).setPC (r1.pc + signExtend21 (BitVec.ofNat 21 396)) with hr2
  have hr2_pc : r2.pc = 0x167c#64 := by change r1.pc + _ = _; rw [hr1_pc]; decide
  have hr2_ra : r2.getReg .x1 = 0x14e8#64 + BitVec.ofNat 64 (4 * 3) := by rw [hr2, jal_getReg_x1, hr1_pc]; decide
  obtain ⟨r3, hstL1, hr3_pc, hr3_10, hregL1, hmemL1⟩ :=
    loadLeBytes_spec codeAt_VF_load_le_bytes r2 hr2_pc (BitVec.ofNat 64 (80 + off)) 8
      (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
      (by rw [hr2, jal_getReg_ne _ _ _ (by decide), hr1, SymState.toState_getReg]
          simp only [urkSymA.res, RegFile.get, E.eval, h8])
      (by rw [hr2, jal_getReg_ne _ _ _ (by decide), hr1, SymState.toState_getReg]
          simp only [urkSymA.res, RegFile.get, E.eval])
  rw [hr2_ra] at hr3_pc
  have hr3_pc' : r3.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 3) := by rw [hr3_pc]; decide
  have hmem03 : ∀ a, r3.getMem a = s.getMem a := fun a => by rw [hmemL1, hr2, jal_getMem, hmemA]
  have hr3_lo : r3.getReg .x10 = raw.extractLsb' (8 * off) 64 := by
    rw [hr3_10]
    have hrb : readBuffer r2 (BitVec.ofNat 64 (80 + off)).toNat 8 = readBuffer s (80 + off) 8 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hr2, jal_getMem, hmemA]
    rw [hrb, readBuffer_slice_eq' s 80 off 8 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
  have hr3_8 : r3.getReg .x8 = BitVec.ofNat 64 (80 + off) := by
    rw [hregL1 .x8 (by decide), hr2, jal_getReg_ne _ _ _ (by decide), hregA .x8 (by decide), h8]
  have hr3_9 : r3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by
    rw [hregL1 .x9 (by decide), hr2, jal_getReg_ne _ _ _ (by decide), hregA .x9 (by decide), h9]
  -- `[3..5]` (`sd a0, 0(s1)`) + `jal load_le_bytes(4)` `[6]`
  have hoblB : urkSymB.res.obligs r3 := by
    simp only [Result.obligs, urkSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr3_9, BitVec.add_zero]
    apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hstB := symRun_reloc urkSymB urkIndepB (urkSub 3 3 urkBlkB rfl (by decide)) r3 hr3_pc' hoblB
  set r4 := urkSymB.res.st.toState r3 (urkSymB.res.pc.eval r3 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hr4
  have hr4_pc : r4.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 6) := by
    rw [hr4, SymState.toState_pc]; simp only [urkSymB.res, E.eval]; decide
  have hregB : RegsPreserved [.x10, .x11] r3 r4 := SymState.regsPreserved (by decide) r3 _
  have hmemB : MemEqOutside [(ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 8)] r3 r4 := by
    rw [hr4]; apply SymState.memEqOutside r3 _
    intro kv hkv a ha
    have h0 := ha (ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 8) (by simp)
    simp only [urkSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hr3_9, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hr4_lo : r4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = raw.extractLsb' (8 * off) 64 := by
    rw [hr4, SymState.toState_getMem]; simp only [urkSymB.res, memEval, Addr.eval, E.eval, hr3_9, BitVec.add_zero, ↓reduceIte, hr3_lo]
  have hfJ2 : fetch verifyImage r4 = some (.base (.JAL .x1 (BitVec.ofNat 21 380))) := by
    rw [CodeAt.fetch_at codeAt_VF_us_rank 6 0x17c000ef#32 rfl r4 hr4_pc]; rfl
  have hstJ2 := Steps.of_jal_ra hfJ2
  set r5 := (r4.setReg .x1 (r4.pc + 4#64)).setPC (r4.pc + signExtend21 (BitVec.ofNat 21 380)) with hr5
  have hr5_pc : r5.pc = 0x167c#64 := by change r4.pc + _ = _; rw [hr4_pc]; decide
  have hr5_ra : r5.getReg .x1 = 0x14e8#64 + BitVec.ofNat 64 (4 * 7) := by rw [hr5, jal_getReg_x1, hr4_pc]; decide
  obtain ⟨r6, hstL2, hr6_pc, hr6_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec codeAt_VF_load_le_bytes r5 hr5_pc (BitVec.ofNat 64 (80 + off + 8)) 4
      (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
      (by rw [hr5, jal_getReg_ne _ _ _ (by decide), hr4, SymState.toState_getReg]
          simp only [urkSymB.res, RegFile.get, E.eval, BinOp.eval, hr3_8]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [hr5, jal_getReg_ne _ _ _ (by decide), hr4, SymState.toState_getReg]
          simp only [urkSymB.res, RegFile.get, E.eval])
  rw [hr5_ra] at hr6_pc
  have hr6_pc' : r6.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 7) := by rw [hr6_pc]; decide
  have hr6_v1lo : r6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (off + 8)) 32).toNat := by
    rw [hr6_10]
    have hrb : readBuffer r5 (BitVec.ofNat 64 (80 + off + 8)).toNat 4 = readBuffer s (80 + (off + 8)) 4 := by
      rw [bv_ofNat_toNat_of_lt (by omega), show 80 + off + 8 = 80 + (off + 8) by omega]
      apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hb : r5.getByte (BitVec.ofNat 64 (80 + (off + 8) + k)) = r4.getByte (BitVec.ofNat 64 (80 + (off + 8) + k)) := by
        unfold MachineState.getByte; rw [hr5, jal_getMem]
      rw [hb, hmemB.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
        (BitVec.ofNat 64 (80 + (off + 8) + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)]
      unfold MachineState.getByte; rw [hmem03]
    rw [hrb, readBuffer_slice_eq' s 80 (off + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
  have hr6_8 : r6.getReg .x8 = BitVec.ofNat 64 (80 + off) := by
    rw [hregL2 .x8 (by decide), hr5, jal_getReg_ne _ _ _ (by decide), hregB .x8 (by decide), hr3_8]
  have hr6_9 : r6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by
    rw [hregL2 .x9 (by decide), hr5, jal_getReg_ne _ _ _ (by decide), hregB .x9 (by decide), hr3_9]
  have hr6_21 : r6.getReg .x21 = BitVec.ofNat 64 l := by
    rw [hregL2 .x21 (by decide), hr5, jal_getReg_ne _ _ _ (by decide), hregB .x21 (by decide),
      hregL1 .x21 (by decide), hr2, jal_getReg_ne _ _ _ (by decide), hregA .x21 (by decide), h21]
  have hr6_d : r6.getMem (rkDigitAddr l) = BitVec.ofNat 64 d := by
    rw [hmemL2, hr5, jal_getMem, hmemB _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        rcases hl4 with rfl | rfl | rfl | rfl <;> (simp only [rkDigitAddr, ADDR_DSCR, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      hmem03, hd]
  -- `[7..15]`: `t0 = ADDR_DSCR + 8 s5`, `ld t1, 0(t0)` (digit), `t2 = 46611`, `bltu s5, 2`
  have hoblC : urkSymC.res.obligs r6 := by
    simp only [Result.obligs, urkSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hr6_21]
    rcases hl4 with rfl | rfl | rfl | rfl <;> decide
  have hstC := symRun_reloc urkSymC urkIndepC (urkSub 7 9 urkBlkC rfl (by decide)) r6 hr6_pc' hoblC
  set r7 := urkSymC.res.st.toState r6 (urkSymC.res.pc.eval r6 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hr7
  have hregC : RegsPreserved [.x5, .x6, .x7, .x28] r6 r7 := SymState.regsPreserved (by decide) r6 _
  have hmemC : ∀ a, r7.getMem a = r6.getMem a := SymState.memEq_of_nil urkMemNilC r6 _
  have hr7_6 : r7.getReg .x6 = BitVec.ofNat 64 d := by
    rw [hr7, SymState.toState_getReg]
    simp only [urkSymC.res, RegFile.get, E.eval, BinOp.eval, hr6_21]
    rw [← hr6_d]
    exact congrArg r6.getMem (by rcases hl4 with rfl | rfl | rfl | rfl <;> decide)
  have hr7_7 : r7.getReg .x7 = 46611#64 := by
    rw [hr7, SymState.toState_getReg]; simp only [urkSymC.res, RegFile.get, E.eval, BinOp.eval]
  have hr7_pc : r7.pc = if l < 2 then 0x14e8#64 + BitVec.ofNat 64 (4 * 21) else 0x14e8#64 + BitVec.ofNat 64 (4 * 16) := by
    rw [hr7, SymState.toState_pc]; simp only [urkSymC.res, E.eval, BinOp.eval, CmpOp.eval, hr6_21]
    rcases hl4 with rfl | rfl | rfl | rfl <;> decide
  have hr7_8 : r7.getReg .x8 = BitVec.ofNat 64 (80 + off) := by rw [hregC .x8 (by decide), hr6_8]
  have hr7_9 : r7.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by rw [hregC .x9 (by decide), hr6_9]
  have hr7_10 : r7.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (off + 8)) 32).toNat := by
    rw [hregC .x10 (by decide), hr6_v1lo]
  have hr7_21 : r7.getReg .x21 = BitVec.ofNat 64 l := by rw [hregC .x21 (by decide), hr6_21]
  have hr7_28 : r7.getReg .x28 = 2#64 := by
    rw [hr7, SymState.toState_getReg]; simp only [urkSymC.res, RegFile.get, E.eval, BinOp.eval]
  have hmem07 : MemEqOutside [(ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 8)] s r7 := fun a ha => by
    rw [hmemC, hmemL2, hr5, jal_getMem, hmemB a ha, hmem03]
  have hr7_lo : r7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = raw.extractLsb' (8 * off) 64 := by
    rw [hmemC, hmemL2, hr5, jal_getMem, hr4_lo]
  have hst07 := (((((hstA.trans hstJ1).trans hstL1).trans hstB).trans hstJ2).trans hstL2).trans hstC
  have hreg07 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s r7 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hr5, jal_getReg_ne _ _ _ hr1,
      hregB r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hr2, jal_getReg_ne _ _ _ hr1,
      hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have ha8 : ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * idx) + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
  by_cases hlt : l < 2
  · -- `l ∈ {0, 1}`: `bltu` taken → `[21..26]` with `t2 = 46611`
    rw [show rkT l = 46611 by unfold rkT; rw [if_pos hlt]] at hdT ⊢
    have hr7_pcE : r7.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 21) := by rw [hr7_pc, if_pos hlt]
    have hoblE : urkSymE21.res.obligs r7 := by
      simp only [Result.obligs, urkSymE21.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr7_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstE := symRun_reloc urkSymE21 urkIndepE21 (urkSub 21 6 urkBlkE21 rfl (by decide)) r7 hr7_pcE hoblE
    set rE := urkSymE21.res.st.toState r7 (urkSymE21.res.pc.eval r7 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hrE
    have hregE : RegsPreserved [.x6, .x8, .x10] r7 rE := SymState.regsPreserved (by decide) r7 _
    have hmemE : MemEqOutside [(ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16)] r7 rE := by
      rw [hrE]; apply SymState.memEqOutside r7 _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
      simp only [urkSymE21.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hr7_9] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    refine ⟨_, _, rE, by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymE21.res], by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymE21.res], hst07.trans hstE,
      by rw [hrE, SymState.toState_pc]; simp only [urkSymE21.res, E.eval]; all_goals decide,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrE, SymState.toState_getReg]; simp only [urkSymE21.res, RegFile.get, E.eval, BinOp.eval, hr7_8]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [hmemE _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega), hr7_lo]
    · rw [hrE, SymState.toState_getMem]
      simp only [urkSymE21.res, memEval, Addr.eval, E.eval, BinOp.eval, hr7_9, hr7_6, hr7_7, hr7_10,
        show (32#64 : Word).toNat % 64 = 32 from rfl]
      rw [ha8, if_pos rfl]
      exact rk_word1 _ _ _ (BitVec.isLt _) hdT _ (by decide)
    · intro r hr
      rw [hregE r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg07 r hr]
    · intro a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
      rw [hmemE a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmem07 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]
  · -- `l ∈ {2, 3}`: `[16..18]` (`t2 = 40393`, `beq s5, 2`)
    have hl23 : l = 2 ∨ l = 3 := by omega
    have hr7_pcD : r7.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 16) := by rw [hr7_pc, if_neg hlt]
    have hstD := symRun_reloc urkSymD urkIndepD (urkSub 16 3 urkBlkD rfl (by decide)) r7 hr7_pcD
      (by simp [Result.obligs, urkSymD.res, Oblig.all])
    set r8 := urkSymD.res.st.toState r7 (urkSymD.res.pc.eval r7 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hr8
    have hregD : RegsPreserved [.x7] r7 r8 := SymState.regsPreserved (by decide) r7 _
    have hmemD : ∀ a, r8.getMem a = r7.getMem a := SymState.memEq_of_nil urkMemNilD r7 _
    have hr8_pc : r8.pc = if l = 2 then 0x14e8#64 + BitVec.ofNat 64 (4 * 21) else 0x14e8#64 + BitVec.ofNat 64 (4 * 19) := by
      rw [hr8, SymState.toState_pc]; simp only [urkSymD.res, E.eval, BinOp.eval, CmpOp.eval, hr7_21, hr7_28]
      rcases hl23 with rfl | rfl <;> decide
    have hr8_6 : r8.getReg .x6 = BitVec.ofNat 64 d := by rw [hregD .x6 (by decide), hr7_6]
    have hr8_7 : r8.getReg .x7 = 40393#64 := by
      rw [hr8, SymState.toState_getReg]; simp only [urkSymD.res, RegFile.get, E.eval, BinOp.eval]
    have hr8_8 : r8.getReg .x8 = BitVec.ofNat 64 (80 + off) := by rw [hregD .x8 (by decide), hr7_8]
    have hr8_9 : r8.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * idx) := by rw [hregD .x9 (by decide), hr7_9]
    have hr8_10 : r8.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (off + 8)) 32).toNat := by
      rw [hregD .x10 (by decide), hr7_10]
    have hr8_lo : r8.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = raw.extractLsb' (8 * off) 64 := by rw [hmemD, hr7_lo]
    have hmem08 : MemEqOutside [(ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 8)] s r8 := fun a ha => by
      rw [hmemD, hmem07 a ha]
    have hreg08 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s r8 := fun r hr => by
      rw [hregD r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg07 r hr]
    have hst08 := hst07.trans hstD
    by_cases hl2 : l = 2
    · -- `l = 2`: `beq` taken → `[21..26]` with `t2 = 40393`
      subst hl2
      rw [show rkT 2 = 40393 by decide] at hdT ⊢
      have hr8_pcE : r8.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 21) := by rw [hr8_pc, if_pos rfl]
      have hoblE : urkSymE21.res.obligs r8 := by
        simp only [Result.obligs, urkSymE21.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr8_9]
        apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hstE := symRun_reloc urkSymE21 urkIndepE21 (urkSub 21 6 urkBlkE21 rfl (by decide)) r8 hr8_pcE hoblE
      set rE := urkSymE21.res.st.toState r8 (urkSymE21.res.pc.eval r8 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hrE
      have hregE : RegsPreserved [.x6, .x8, .x10] r8 rE := SymState.regsPreserved (by decide) r8 _
      have hmemE : MemEqOutside [(ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16)] r8 rE := by
        rw [hrE]; apply SymState.memEqOutside r8 _
        intro kv hkv a ha
        have h0 := ha (ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
        simp only [urkSymE21.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hr8_9] at heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
      refine ⟨_, _, rE, by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymD.res, urkSymE21.res], by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymD.res, urkSymE21.res], hst08.trans hstE,
        by rw [hrE, SymState.toState_pc]; simp only [urkSymE21.res, E.eval]; all_goals decide,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrE, SymState.toState_getReg]; simp only [urkSymE21.res, RegFile.get, E.eval, BinOp.eval, hr8_8]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hmemE _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega), hr8_lo]
      · rw [hrE, SymState.toState_getMem]
        simp only [urkSymE21.res, memEval, Addr.eval, E.eval, BinOp.eval, hr8_9, hr8_6, hr8_7, hr8_10,
          show (32#64 : Word).toNat % 64 = 32 from rfl]
        rw [ha8, if_pos rfl]
        exact rk_word1 _ _ _ (BitVec.isLt _) hdT _ (by decide)
      · intro r hr
        rw [hregE r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr]
      · intro a ha
        have h0 := ha (ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
        rw [hmemE a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmem08 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]
    · -- `l = 3`: `[19..26]` with `t2 = 33093`
      obtain rfl : l = 3 := by omega
      rw [show rkT 3 = 33093 by decide] at hdT ⊢
      have hr8_pcE : r8.pc = 0x14e8#64 + BitVec.ofNat 64 (4 * 19) := by rw [hr8_pc, if_neg (by decide)]
      have hoblE : urkSymE19.res.obligs r8 := by
        simp only [Result.obligs, urkSymE19.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr8_9]
        apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hstE := symRun_reloc urkSymE19 urkIndepE19 (urkSub 19 8 urkBlkE19 rfl (by decide)) r8 hr8_pcE hoblE
      set rE := urkSymE19.res.st.toState r8 (urkSymE19.res.pc.eval r8 + ((0x14e8#64 + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hrE
      have hregE : RegsPreserved [.x6, .x7, .x8, .x10] r8 rE := SymState.regsPreserved (by decide) r8 _
      have hmemE : MemEqOutside [(ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16)] r8 rE := by
        rw [hrE]; apply SymState.memEqOutside r8 _
        intro kv hkv a ha
        have h0 := ha (ADDR_NARR.toNat + 32 * idx + 8, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
        simp only [urkSymE19.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hr8_9] at heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
      refine ⟨_, _, rE, by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymD.res, urkSymE19.res], by simp [urkSymA.res, urkSymB.res, urkSymC.res, urkSymD.res, urkSymE19.res], hst08.trans hstE,
        by rw [hrE, SymState.toState_pc]; simp only [urkSymE19.res, E.eval]; all_goals decide,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrE, SymState.toState_getReg]; simp only [urkSymE19.res, RegFile.get, E.eval, BinOp.eval, hr8_8]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hmemE _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega), hr8_lo]
      · rw [hrE, SymState.toState_getMem]
        simp only [urkSymE19.res, memEval, Addr.eval, E.eval, BinOp.eval, hr8_9, hr8_6,  hr8_10,
          show (32#64 : Word).toNat % 64 = 32 from rfl]
        rw [ha8, if_pos rfl]
        exact rk_word1 _ _ _ (BitVec.isLt _) hdT _ (by decide)
      · intro r hr
        rw [hregE r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr]
      · intro a ha
        have h0 := ha (ADDR_NARR.toNat + 32 * idx, ADDR_NARR.toNat + 32 * idx + 16) (by simp)
        rw [hmemE a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmem08 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

/-! ### `us_merkle_dispatch` (`[158..174]`) and `us_merkle_loop` (`[158..224]`) -/

private theorem us_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 14 ∧
      Steps verifyImage s st st t ∧
      t.pc = (if j = 5 ∨ j = 15 ∨ j = 25 ∨ j = 34 then 0x14e8#64
              else if merkleCarryP j = 0 then VF_US_BASE + BitVec.ofNat 64 (4 * 175)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 192)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (merkleS5 j) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj42 : j < 42 := hj
  have hst5 := symRun_reloc usSymMChk5 usIndepMChk5 (usSub 158 3 usBlkMChk5 rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymMChk5.res, Oblig.all])
  set s1 := usSymMChk5.res.st.toState s (usSymMChk5.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 158)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMChk5 s _
  have hne5 : (BitVec.ofNat 64 j != 5#64) = decide (j ≠ 5) := by
    by_cases h : j = 5
    · subst h; decide
    · have hb : BitVec.ofNat 64 j ≠ 5#64 := fun heq => h (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
      simp [h, bne_iff_ne, hb]
  by_cases h5 : j = 5
  · subst h5
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 161) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMChk5.res, E.eval, CmpOp.eval, h18]; decide
    have hstH := symRun_reloc usSymMHit5 usIndepMHit5 (usSub 161 2 usBlkMHit5 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, usSymMHit5.res, Oblig.all])
    set s2 := usSymMHit5.res.st.toState s1 (usSymMHit5.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 161)) - 0x1000#64)) with hs2
    have hregH : RegsPreserved [.x21] s1 s2 := SymState.regsPreserved (by decide) s1 _
    refine ⟨_, s2, by simp [usSymMChk5.res, usSymMHit5.res], hst5.trans hstH, ?_, ?_,
      hreg1.trans hregH (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
      fun a => (SymState.memEq_of_nil usMemNilMHit5 s1 _ a).trans (hmem1 a)⟩
    · rw [hs2, SymState.toState_pc]; simp only [usSymMHit5.res, E.eval]; all_goals decide
    · rw [hs2, SymState.toState_getReg]; simp [usSymMHit5.res, RegFile.get, E.eval, merkleS5]
  · have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 163) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMChk5.res, E.eval, CmpOp.eval, h18, hne5, decide_eq_true h5, ↓reduceIte]; decide
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg1 .x18 (by decide), h18]
    have hst15 := symRun_reloc usSymMChk15 usIndepMChk15 (usSub 163 2 usBlkMChk15 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, usSymMChk15.res, Oblig.all])
    set s2 := usSymMChk15.res.st.toState s1 (usSymMChk15.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 163)) - 0x1000#64)) with hs2
    have hreg2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilMChk15 s1 _
    have hne15 : (BitVec.ofNat 64 j != 15#64) = decide (j ≠ 15) := by
      by_cases h : j = 15
      · subst h; decide
      · have hb : BitVec.ofNat 64 j ≠ 15#64 := fun heq => h (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
        simp [h, bne_iff_ne, hb]
    by_cases h15 : j = 15
    · subst h15
      have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 165) := by
        rw [hs2, SymState.toState_pc]; simp only [usSymMChk15.res, E.eval, CmpOp.eval, hs1_18]; decide
      have hstH := symRun_reloc usSymMHit15 usIndepMHit15 (usSub 165 2 usBlkMHit15 rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, usSymMHit15.res, Oblig.all])
      set s3 := usSymMHit15.res.st.toState s2 (usSymMHit15.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 165)) - 0x1000#64)) with hs3
      have hregH : RegsPreserved [.x21] s2 s3 := SymState.regsPreserved (by decide) s2 _
      refine ⟨_, s3, by simp [usSymMChk5.res, usSymMChk15.res, usSymMHit15.res], (hst5.trans hst15).trans hstH, ?_, ?_,
        (hreg1.trans hreg2 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hregH (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
        fun a => ((SymState.memEq_of_nil usMemNilMHit15 s2 _ a).trans (hmem2 a)).trans (hmem1 a)⟩
      · rw [hs3, SymState.toState_pc]; simp only [usSymMHit15.res, E.eval]; all_goals decide
      · rw [hs3, SymState.toState_getReg]; simp [usSymMHit15.res, RegFile.get, E.eval, merkleS5]
    · have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) := by
        rw [hs2, SymState.toState_pc]; simp only [usSymMChk15.res, E.eval, CmpOp.eval, hs1_18, hne15, decide_eq_true h15, ↓reduceIte]; decide
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg2 .x18 (by decide), hs1_18]
      have hst25 := symRun_reloc usSymMChk25 usIndepMChk25 (usSub 167 2 usBlkMChk25 rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, usSymMChk25.res, Oblig.all])
      set s3 := usSymMChk25.res.st.toState s2 (usSymMChk25.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 167)) - 0x1000#64)) with hs3
      have hreg3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMChk25 s2 _
      have hne25 : (BitVec.ofNat 64 j != 25#64) = decide (j ≠ 25) := by
        by_cases h : j = 25
        · subst h; decide
        · have hb : BitVec.ofNat 64 j ≠ 25#64 := fun heq => h (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
          simp [h, bne_iff_ne, hb]
      by_cases h25 : j = 25
      · subst h25
        have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 169) := by
          rw [hs3, SymState.toState_pc]; simp only [usSymMChk25.res, E.eval, CmpOp.eval, hs2_18]; decide
        have hstH := symRun_reloc usSymMHit25 usIndepMHit25 (usSub 169 2 usBlkMHit25 rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, usSymMHit25.res, Oblig.all])
        set s4 := usSymMHit25.res.st.toState s3 (usSymMHit25.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 169)) - 0x1000#64)) with hs4
        have hregH : RegsPreserved [.x21] s3 s4 := SymState.regsPreserved (by decide) s3 _
        refine ⟨_, s4, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMHit25.res],
          ((hst5.trans hst15).trans hst25).trans hstH, ?_, ?_,
          ((hreg1.trans hreg2 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg3 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hregH (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
          fun a => (((SymState.memEq_of_nil usMemNilMHit25 s3 _ a).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
        · rw [hs4, SymState.toState_pc]; simp only [usSymMHit25.res, E.eval]; all_goals decide
        · rw [hs4, SymState.toState_getReg]; simp [usSymMHit25.res, RegFile.get, E.eval, merkleS5]
      · have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 171) := by
          rw [hs3, SymState.toState_pc]; simp only [usSymMChk25.res, E.eval, CmpOp.eval, hs2_18, hne25, decide_eq_true h25, ↓reduceIte]; decide
        have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg3 .x18 (by decide), hs2_18]
        have hst34 := symRun_reloc usSymMChk34 usIndepMChk34 (usSub 171 2 usBlkMChk34 rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, usSymMChk34.res, Oblig.all])
        set s4 := usSymMChk34.res.st.toState s3 (usSymMChk34.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 171)) - 0x1000#64)) with hs4
        have hreg4 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMChk34 s3 _
        have hne34 : (BitVec.ofNat 64 j != 34#64) = decide (j ≠ 34) := by
          by_cases h : j = 34
          · subst h; decide
          · have hb : BitVec.ofNat 64 j ≠ 34#64 := fun heq => h (by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
            simp [h, bne_iff_ne, hb]
        by_cases h34 : j = 34
        · subst h34
          have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 173) := by
            rw [hs4, SymState.toState_pc]; simp only [usSymMChk34.res, E.eval, CmpOp.eval, hs3_18]; decide
          have hstH := symRun_reloc usSymMHit34 usIndepMHit34 (usSub 173 2 usBlkMHit34 rfl (by decide)) s4 hs4_pc
            (by simp [Result.obligs, usSymMHit34.res, Oblig.all])
          set s5 := usSymMHit34.res.st.toState s4 (usSymMHit34.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 173)) - 0x1000#64)) with hs5
          have hregH : RegsPreserved [.x21] s4 s5 := SymState.regsPreserved (by decide) s4 _
          refine ⟨_, s5, by simp [usSymMChk5.res, usSymMChk15.res, usSymMChk25.res, usSymMChk34.res, usSymMHit34.res],
            (((hst5.trans hst15).trans hst25).trans hst34).trans hstH, ?_, ?_,
            (((hreg1.trans hreg2 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg3 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg4 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hregH (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
            fun a => ((((SymState.memEq_of_nil usMemNilMHit34 s4 _ a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
          · rw [hs5, SymState.toState_pc]; simp only [usSymMHit34.res, E.eval]; all_goals decide
          · rw [hs5, SymState.toState_getReg]; simp [usSymMHit34.res, RegFile.get, E.eval, merkleS5]
        · -- gc-F5: `j ≠ 34` continues in the slot-41 stub at `0x22d0`
          have hs4_pc : s4.pc = 0x22d0#64 := by
            rw [hs4, SymState.toState_pc]; simp only [usSymMChk34.res, E.eval, CmpOp.eval, hs3_18, hne34, decide_eq_true h34, ↓reduceIte]; decide
          have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg4 .x18 (by decide), hs3_18]
          have hs4_21 : s4.getReg .x21 = 0#64 := by
            rw [hreg4 .x21 (by decide), hreg3 .x21 (by decide), hreg2 .x21 (by decide), hs1, SymState.toState_getReg]
            simp [usSymMChk5.res, RegFile.get, E.eval]
          obtain ⟨stG, s5, hstG_le, hstG, hs5_pc, hs5_21, hregG, hmemG⟩ :=
            GcVerify.gcCstub_spec j hj42 s4 hs4_pc hs4_18
          have hst4 : usSymMChk5.res.steps + usSymMChk15.res.steps + usSymMChk25.res.steps + usSymMChk34.res.steps = 9 := rfl
          have hcy4 : usSymMChk5.res.cycles + usSymMChk15.res.cycles + usSymMChk25.res.cycles + usSymMChk34.res.cycles = 9 := rfl
          have hstAll := (((hst5.trans hst15).trans hst25).trans hst34).trans hstG
          rw [hst4, hcy4] at hstAll
          refine ⟨_, s5, by omega, hstAll, ?_, ?_,
            (((hreg1.trans hreg2 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg3 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg4 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hregG (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
            fun a => ((((hmemG a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
          · rw [hs5_pc]
            by_cases h41 : j = 41
            · subst h41; decide
            · have hcp0 : merkleCarryP j = 0 := by unfold merkleCarryP; simp [h41]
              rw [if_neg h41, if_neg (show ¬ (j = 5 ∨ j = 15 ∨ j = 25 ∨ j = 34) by omega), hcp0, if_pos rfl]; decide
          · rw [hs5_21]
            by_cases h41 : j = 41
            · subst h41; rw [if_pos rfl]; decide
            · rw [if_neg h41, hs4_21]
              simp [merkleS5, merkleCarryP, h5, h15, h25, h34, h41]

private theorem decodeMerkleNode_uncarried (raw : Bytes SIG_BYTES) (allMid : BitVec 958)
    (hallMid : allMid = usAllMid raw)
    (j : Fin N_MERKLE) (hcp : merkleCarryP j.val = 0) (hrk : ¬ (j.val = 5 ∨ j.val = 15 ∨ j.val = 25 ∨ j.val = 34)) :
    (sigMerkleNode (decodeSig raw) j).1 = raw.extractLsb' (8 * merkleByteOff j.val) 64 ∧
    (sigMerkleNode (decodeSig raw) j).2.1 =
      allMid.extractLsb' (merkleBitOff j.val) 11 ++ raw.extractLsb' (8 * (merkleByteOff j.val + 8)) 48 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq : j.val ≠ 5 ∧ j.val ≠ 15 ∧ j.val ≠ 25 ∧ j.val ≠ 34 ∧ j.val ≠ 41 := by
    unfold merkleCarryP at hcp; split_ifs at hcp <;> omega
  have hsm : sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16200 4624) (allMid.extractLsb' 540 418) (rankUnpack (((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) % RANK_PROD)) (fun k => ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩) j := by
    rw [decodeSig_eq_sigFromNodes' raw, sigMerkleNode_sigFromNodes, hallMid]
  rw [hsm]; unfold decodeMerkleNode merkleByteOff merkleBitOff
  set bOff := if j.val ≤ 5 then 2025 + 14 * j.val else if j.val ≤ 15 then 2107 + 14 * (j.val - 6) else if j.val ≤ 25 then 2245 + 14 * (j.val - 16) else if j.val ≤ 34 then 2383 + 14 * (j.val - 26) else if j.val ≤ 41 then 2507 + 14 * (j.val - 35) else 2603
  set mOff := if j.val ≤ 5 then 540 + 11 * j.val else if j.val ≤ 15 then 595 + 11 * (j.val - 6) else if j.val ≤ 25 then 694 + 11 * (j.val - 16) else if j.val ≤ 34 then 793 + 11 * (j.val - 26) else 881 + 11 * (j.val - 35)
  have hmk : ∀ (loBase midBase : Nat),
      loBase + 112 ≤ 4624 → midBase + 11 ≤ 418 →
      16200 + loBase = 8 * bOff → 540 + midBase = mOff →
      (mkNodeM ((raw.extractLsb' 16200 4624).extractLsb' loBase 112)
               ((allMid.extractLsb' 540 418).extractLsb' midBase 11) ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩).1 =
        raw.extractLsb' (8 * bOff) 64 ∧
      (mkNodeM ((raw.extractLsb' 16200 4624).extractLsb' loBase 112)
               ((allMid.extractLsb' 540 418).extractLsb' midBase 11) ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩).2.1 =
        allMid.extractLsb' mOff 11 ++ raw.extractLsb' (8 * (bOff + 8)) 48 := by
    intro loBase midBase hlo hmid hloEq hmidEq
    unfold mkNodeM; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show b < 112 by omega, show loBase + b < 4624 by omega,
        show 16200 + (loBase + b) = 8 * bOff + b by omega]
    · have hmEq : (allMid.extractLsb' 540 418).extractLsb' midBase 11 = allMid.extractLsb' mOff 11 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show midBase + b < 418 by omega,
          show 540 + (midBase + b) = mOff + b by omega]
      have hlEq : ((raw.extractLsb' 16200 4624).extractLsb' loBase 112).extractLsb' 64 48 = raw.extractLsb' (8 * (bOff + 8)) 48 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 112 by omega, show loBase + (64 + b) < 4624 by omega,
          show 16200 + (loBase + (64 + b)) = 8 * (bOff + 8) + b by omega]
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
      rw [hnest _ 656 1008 _ 112 (by omega), hnest _ 55 99 _ 11 (by omega)]
      exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
    · by_cases h4 : j.val < 25
      · simp only [h0, hneq.1, h2, hneq.2.1, h4, ↓reduceDIte]
        rw [hnest _ 1760 1008 _ 112 (by omega), hnest _ 154 99 _ 11 (by omega)]
        exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
      · by_cases h6 : j.val < 34
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, ↓reduceDIte]
          rw [hnest _ 2864 896 _ 112 (by omega), hnest _ 253 88 _ 11 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, hneq.2.2.2.1, show j.val < 41 by omega, ↓reduceDIte]
          rw [hnest _ 3856 672 _ 112 (by omega), hnest _ 341 66 _ 11 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)

private theorem decodeMerkleNode_carried (raw : Bytes SIG_BYTES) (allMid : BitVec 958)
    (hallMid : allMid = usAllMid raw)
    (j : Fin N_MERKLE) (hcp : merkleCarryP j.val ≠ 0) :
    let P := merkleCarryP j.val
    let lo96 : BitVec 96 := raw.extractLsb' (8 * merkleByteOff j.val) 96
    let mid : BitVec (27 - P) := allMid.extractLsb' (merkleBitOff j.val) (27 - P)
    let q : Fin 19 := ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19, Nat.mod_lt _ (by decide)⟩
    sigMerkleNode (decodeSig raw) j = mkCarriedNodeM P lo96 mid q := by
  have hsm : sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16200 4624) (allMid.extractLsb' 540 418) (rankUnpack (((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) % RANK_PROD)) (fun k => ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + k.val)) % 19, Nat.mod_lt _ (by decide)⟩) j := by
    rw [decodeSig_eq_sigFromNodes' raw, sigMerkleNode_sigFromNodes, hallMid]
  have h41 : j.val = 41 := by
    unfold merkleCarryP at hcp; split_ifs at hcp with h <;> first | exact h | exact absurd rfl hcp
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [hsm]
  have hj : j = ⟨41, by decide⟩ := Fin.ext h41; subst hj
  unfold decodeMerkleNode merkleCarryP merkleByteOff merkleBitOff
  simp only [show ¬ (41 < 5) by decide, show ¬ (41 = 5) by decide, show ¬ (41 < 15) by decide,
    show ¬ (41 = 15) by decide, show ¬ (41 < 25) by decide, show ¬ (41 = 25) by decide,
    show ¬ (41 < 34) by decide, show ¬ (41 = 34) by decide, show ¬ (41 < 41) by decide,
    ↓reduceDIte, show (41 : Nat) = 41 from rfl, ↓reduceIte]
  rw [hnest _ 16200 4624 4528 96 (by decide), hnest _ 540 418 407 11 (by decide)]; rfl

private theorem us_merkle_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 958)
    (hallMid : allMid = usAllMid raw) :
    ∀ (rem j : Nat) (_hj : j + rem = N_MERKLE) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158) →
      s.getReg .x2 = US_SP_FRAME →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1536) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 N_MERKLE →
      s.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) →
      (∀ l : Fin 4, s.getMem (rkDigitAddr l.val) = BitVec.ofNat 64 (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) l)) →
      ∃ st cyc t,
        st ≤ 165 * rem ∧ cyc ≤ 165 * rem ∧
        Steps verifyImage s st cyc t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 225) ∧
        (∀ k : Fin N_MERKLE, j ≤ k.val →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val))) = (sigMerkleNode (decodeSig raw) k).1 ∧
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + k.val) + 8)) = (sigMerkleNode (decodeSig raw) k).2.1.zeroExtend 64) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro j hj _ s hpc h2 hraw hmid h8 h9 h18 h19 h20 hd
    have hj_lt : j < N_MERKLE := by omega
    have hj42 : j < 42 := hj_lt
    have hbo_le := merkleByteOff_le j hj42
    have hbit_le := merkleBitOff_le j hj42
    -- Dispatch `[158..174]`
    obtain ⟨stD, sD, hstD_le, hstD, hsD_pc, hsD_21, hregD, hmemD⟩ := us_merkle_dispatch j hj_lt s hpc h18
    -- One-body step reaching `us_m_next` `[222]`
    have hbody : ∃ stB cyB sB,
        stB ≤ 146 ∧ cyB ≤ 146 ∧
        Steps verifyImage sD stB cyB sB ∧
        sB.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 222) ∧
        sB.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff (j + 1)) ∧
        sB.getReg .x20 = BitVec.ofNat 64 (merkleBitOff (j + 1)) ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).1 ∧
        sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8)) = (sigMerkleNode (decodeSig raw) ⟨j, hj_lt⟩).2.1.zeroExtend 64 ∧
        (∀ k : Fin N_NODES,
          sB.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            sD.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16))) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x21, .x28, .x29, .x30, .x31] sD sB ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                      (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD sB := by
      have hsD_8 : sD.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by rw [hregD .x8 (by decide), h8]
      have hsD_9 : sD.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by rw [hregD .x9 (by decide), h9]
      have hsD_20 : sD.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by rw [hregD .x20 (by decide), h20]
      have hsD_2 : sD.getReg .x2 = US_SP_FRAME := by rw [hregD .x2 (by decide), h2]
      have hrawD : readBuffer sD 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hmemD]
      have hmidD : MidBufHolds sD (allMid.zeroExtend 1536) := fun k hk => by
        unfold MachineState.getByte; rw [hmemD]; exact hmid k hk
      by_cases hrk : j = 5 ∨ j = 15 ∨ j = 25 ∨ j = 34
      · -- a1 rank branch: `us_rk` (`0x14e8`), which returns to `[222]`
        have hdD : ∀ l : Fin 4, sD.getMem (rkDigitAddr l.val) = BitVec.ofNat 64 (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) l) := fun l => by
          rw [hmemD]; exact hd l
        rcases hrk with rfl | rfl | rfl | rfl
        · -- `j = 5` (layer 0): the dispatch set `s5 = 0` and jumped to `us_rk`
          have hsD_pc' : sD.pc = 0x14e8#64 := by rw [hsD_pc]; decide
          have hsD_21' : sD.getReg .x21 = BitVec.ofNat 64 0 := by rw [hsD_21]; decide
          have hdTl : htT ⟨0, by decide⟩ * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨0, by decide⟩) < 2 ^ 27 := rank_hd ⟨0, by decide⟩ (rankUnpack_lt _ _)
          have hdT : rkT 0 * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨0, by decide⟩) < 2 ^ 27 := by rw [show rkT 0 = htT ⟨0, by decide⟩ by decide]; exact hdTl
          obtain ⟨stK, cyK, sK, hstK_le, hcyK_le, hstK, hsK_pc, hsK_8, hsK_lo, hsK_hi, hregK, hmemK⟩ :=
            us_rank_node raw 0 (merkleByteOff 5) (N_CHAIN + 5) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨0, by decide⟩) (by decide) (by decide) (by decide) hdT
              sD hsD_pc' hrawD hsD_8 hsD_9 hsD_21' (hdD ⟨0, by decide⟩)
          rw [show rkT 0 = htT ⟨0, by decide⟩ by decide] at hsK_hi
          have hw := rankNode_words ⟨0, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 5) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨0, by decide⟩) hdTl ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 5)) % 19, Nat.mod_lt _ (by decide)⟩
          have hlh := rk_lo_hi raw (merkleByteOff 5)
          refine ⟨_, _, sK, le_trans hstK_le (by decide), le_trans hcyK_le (by decide), hstK, hsK_pc,
            by rw [hsK_8]; decide, by rw [hregK .x20 (by decide), hsD_20]; decide, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsK_lo, decodeMerkleNode_rank5 raw, hw.1]; exact hlh.1
          · rw [hsK_hi, decodeMerkleNode_rank5 raw, hw.2, ← hlh.2]
          · intro k
            rw [hmemK _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this
                simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]
          · intro r hr; exact hregK r (fun hm => hr (reg_mem_of_subset rfl hm))
          · intro a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 5), ADDR_NARR.toNat + 32 * (N_CHAIN + 5 + 1)) (by simp)
            rw [hmemK a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; exact h0.imp id (fun h => le_trans (by decide) h))]
        · -- `j = 15` (layer 1): the dispatch set `s5 = 1` and jumped to `us_rk`
          have hsD_pc' : sD.pc = 0x14e8#64 := by rw [hsD_pc]; decide
          have hsD_21' : sD.getReg .x21 = BitVec.ofNat 64 1 := by rw [hsD_21]; decide
          have hdTl : htT ⟨1, by decide⟩ * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨1, by decide⟩) < 2 ^ 27 := rank_hd ⟨1, by decide⟩ (rankUnpack_lt _ _)
          have hdT : rkT 1 * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨1, by decide⟩) < 2 ^ 27 := by rw [show rkT 1 = htT ⟨1, by decide⟩ by decide]; exact hdTl
          obtain ⟨stK, cyK, sK, hstK_le, hcyK_le, hstK, hsK_pc, hsK_8, hsK_lo, hsK_hi, hregK, hmemK⟩ :=
            us_rank_node raw 1 (merkleByteOff 15) (N_CHAIN + 15) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨1, by decide⟩) (by decide) (by decide) (by decide) hdT
              sD hsD_pc' hrawD hsD_8 hsD_9 hsD_21' (hdD ⟨1, by decide⟩)
          rw [show rkT 1 = htT ⟨1, by decide⟩ by decide] at hsK_hi
          have hw := rankNode_words ⟨1, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 15) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨1, by decide⟩) hdTl ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 15)) % 19, Nat.mod_lt _ (by decide)⟩
          have hlh := rk_lo_hi raw (merkleByteOff 15)
          refine ⟨_, _, sK, le_trans hstK_le (by decide), le_trans hcyK_le (by decide), hstK, hsK_pc,
            by rw [hsK_8]; decide, by rw [hregK .x20 (by decide), hsD_20]; decide, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsK_lo, decodeMerkleNode_rank15 raw, hw.1]; exact hlh.1
          · rw [hsK_hi, decodeMerkleNode_rank15 raw, hw.2, ← hlh.2]
          · intro k
            rw [hmemK _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this
                simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]
          · intro r hr; exact hregK r (fun hm => hr (reg_mem_of_subset rfl hm))
          · intro a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 15), ADDR_NARR.toNat + 32 * (N_CHAIN + 15 + 1)) (by simp)
            rw [hmemK a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; exact h0.imp id (fun h => le_trans (by decide) h))]
        · -- `j = 25` (layer 2): the dispatch set `s5 = 2` and jumped to `us_rk`
          have hsD_pc' : sD.pc = 0x14e8#64 := by rw [hsD_pc]; decide
          have hsD_21' : sD.getReg .x21 = BitVec.ofNat 64 2 := by rw [hsD_21]; decide
          have hdTl : htT ⟨2, by decide⟩ * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨2, by decide⟩) < 2 ^ 27 := rank_hd ⟨2, by decide⟩ (rankUnpack_lt _ _)
          have hdT : rkT 2 * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨2, by decide⟩) < 2 ^ 27 := by rw [show rkT 2 = htT ⟨2, by decide⟩ by decide]; exact hdTl
          obtain ⟨stK, cyK, sK, hstK_le, hcyK_le, hstK, hsK_pc, hsK_8, hsK_lo, hsK_hi, hregK, hmemK⟩ :=
            us_rank_node raw 2 (merkleByteOff 25) (N_CHAIN + 25) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨2, by decide⟩) (by decide) (by decide) (by decide) hdT
              sD hsD_pc' hrawD hsD_8 hsD_9 hsD_21' (hdD ⟨2, by decide⟩)
          rw [show rkT 2 = htT ⟨2, by decide⟩ by decide] at hsK_hi
          have hw := rankNode_words ⟨2, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 25) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨2, by decide⟩) hdTl ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 25)) % 19, Nat.mod_lt _ (by decide)⟩
          have hlh := rk_lo_hi raw (merkleByteOff 25)
          refine ⟨_, _, sK, le_trans hstK_le (by decide), le_trans hcyK_le (by decide), hstK, hsK_pc,
            by rw [hsK_8]; decide, by rw [hregK .x20 (by decide), hsD_20]; decide, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsK_lo, decodeMerkleNode_rank25 raw, hw.1]; exact hlh.1
          · rw [hsK_hi, decodeMerkleNode_rank25 raw, hw.2, ← hlh.2]
          · intro k
            rw [hmemK _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this
                simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]
          · intro r hr; exact hregK r (fun hm => hr (reg_mem_of_subset rfl hm))
          · intro a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 25), ADDR_NARR.toNat + 32 * (N_CHAIN + 25 + 1)) (by simp)
            rw [hmemK a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; exact h0.imp id (fun h => le_trans (by decide) h))]
        · -- `j = 34` (layer 3): the dispatch set `s5 = 3` and jumped to `us_rk`
          have hsD_pc' : sD.pc = 0x14e8#64 := by rw [hsD_pc]; decide
          have hsD_21' : sD.getReg .x21 = BitVec.ofNat 64 3 := by rw [hsD_21]; decide
          have hdTl : htT ⟨3, by decide⟩ * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨3, by decide⟩) < 2 ^ 27 := rank_hd ⟨3, by decide⟩ (rankUnpack_lt _ _)
          have hdT : rkT 3 * (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨3, by decide⟩) < 2 ^ 27 := by rw [show rkT 3 = htT ⟨3, by decide⟩ by decide]; exact hdTl
          obtain ⟨stK, cyK, sK, hstK_le, hcyK_le, hstK, hsK_pc, hsK_8, hsK_lo, hsK_hi, hregK, hmemK⟩ :=
            us_rank_node raw 3 (merkleByteOff 34) (N_CHAIN + 34) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨3, by decide⟩) (by decide) (by decide) (by decide) hdT
              sD hsD_pc' hrawD hsD_8 hsD_9 hsD_21' (hdD ⟨3, by decide⟩)
          rw [show rkT 3 = htT ⟨3, by decide⟩ by decide] at hsK_hi
          have hw := rankNode_words ⟨3, by decide⟩ (raw.extractLsb' (8 * merkleByteOff 34) 96) (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) ⟨3, by decide⟩) hdTl ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + 34)) % 19, Nat.mod_lt _ (by decide)⟩
          have hlh := rk_lo_hi raw (merkleByteOff 34)
          refine ⟨_, _, sK, le_trans hstK_le (by decide), le_trans hcyK_le (by decide), hstK, hsK_pc,
            by rw [hsK_8]; decide, by rw [hregK .x20 (by decide), hsD_20]; decide, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsK_lo, decodeMerkleNode_rank34 raw, hw.1]; exact hlh.1
          · rw [hsK_hi, decodeMerkleNode_rank34 raw, hw.2, ← hlh.2]
          · intro k
            rw [hmemK _ (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this
                simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)]
          · intro r hr; exact hregK r (fun hm => hr (reg_mem_of_subset rfl hm))
          · intro a ha
            have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + 34), ADDR_NARR.toNat + 32 * (N_CHAIN + 34 + 1)) (by simp)
            rw [hmemK a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; exact h0.imp id (fun h => le_trans (by decide) h))]
      by_cases hcp : merkleCarryP j = 0
      · -- Uncarried branch `[175..191]`
        have hlbU : merkleLoBytes j = 14 := by unfold merkleLoBytes; exact if_pos ⟨hcp, hrk⟩
        have hmbU : merkleMidBits j = 11 := by unfold merkleMidBits; rw [if_neg hrk, if_pos hcp]
        simp only [hrk, hcp, ↓reduceIte] at hsD_pc
        rw [hlbU] at hbo_le; rw [hmbU] at hbit_le
        have hstU1 := symRun_reloc usSymMU1 usIndepMU1 (usSub 175 2 usBlkMU1 rfl (by decide)) sD hsD_pc
          (by simp [Result.obligs, usSymMU1.res, Oblig.all])
        set u1 := usSymMU1.res.st.toState sD (usSymMU1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 175)) - 0x1000#64)) with hu1
        have hu1_pc : u1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 177) := by
          rw [hu1, SymState.toState_pc]; simp only [usSymMU1.res, E.eval]; decide
        have hregU1 : RegsPreserved [.x10, .x11] sD u1 := SymState.regsPreserved (by decide) sD _
        have hmemU1 : ∀ a, u1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMU1 sD _
        have hfJ1 : fetch verifyImage u1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 756)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 177 0xd0dff0ef#32 rfl u1 hu1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 756))) with hu2
        have hu2_pc : u2.pc = 0x167c#64 := by change u1.pc + _ = _; rw [hu1_pc]; decide
        have hu2_ra : u2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 178) := by rw [hu2, jal_getReg_x1, hu1_pc]; decide
        obtain ⟨u3, hstL1, hu3_pc, hu3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u2 hu2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [usSymMU1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hu2, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
                simp only [usSymMU1.res, RegFile.get, E.eval])
        rw [hu2_ra] at hu3_pc
        have hu3_pc' : u3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 178) := by rw [hu3_pc]; decide
        have hmem03 : ∀ a, u3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hu2, jal_getMem, hmemU1]
        have hu3_lo : u3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hu3_10]
          have hrb : readBuffer u2 (BitVec.ofNat 64 (80 + merkleByteOff j)).toNat 8 = readBuffer sD (80 + merkleByteOff j) 8 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hu2, jal_getMem, hmemU1]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
        have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
          rw [hregL1 .x8 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x8 (by decide), hsD_8]
        have hu3_9 : u3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregL1 .x9 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x9 (by decide), hsD_9]
        have hoblU2 : usSymMU2.res.obligs u3 := by
          simp only [Result.obligs, usSymMU2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_9, BitVec.add_zero]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU2 := symRun_reloc usSymMU2 usIndepMU2 (usSub 178 3 usBlkMU2 rfl (by decide)) u3 hu3_pc' hoblU2
        set u4 := usSymMU2.res.st.toState u3 (usSymMU2.res.pc.eval u3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 178)) - 0x1000#64)) with hu4
        have hu4_pc : u4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 181) := by
          rw [hu4, SymState.toState_pc]; simp only [usSymMU2.res, E.eval]; decide
        have hregU2 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemU2 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8)] u3 u4 := by
          rw [hu4]; apply SymState.memEqOutside u3 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8) (by simp)
          simp only [usSymMU2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu3_9, BitVec.add_zero] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hu4_lo : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j))) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hu4, SymState.toState_getMem]; simp only [usSymMU2.res, memEval, Addr.eval, E.eval, hu3_9, BitVec.add_zero, ↓reduceIte, hu3_lo]
        have hfJ2 : fetch verifyImage u4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 772)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 181 0xcfdff0ef#32 rfl u4 hu4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 772))) with hu5
        have hu5_pc : u5.pc = 0x167c#64 := by change u4.pc + _ = _; rw [hu4_pc]; decide
        have hu5_ra : u5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 182) := by rw [hu5, jal_getReg_x1, hu4_pc]; decide
        obtain ⟨u6, hstL2, hu6_pc, hu6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes u5 hu5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 6
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [usSymMU2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [hu5, jal_getReg_ne _ _ _ (by decide), hu4, SymState.toState_getReg]
                simp only [usSymMU2.res, RegFile.get, E.eval])
        rw [hu5_ra] at hu6_pc
        have hu6_pc' : u6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 182) := by rw [hu6_pc]; decide
        have hu6_hi48 : u6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 48).toNat := by
          rw [hu6_10]
          have hrb : readBuffer u5 (BitVec.ofNat 64 (80 + merkleByteOff j + 8)).toNat 6 = readBuffer sD (80 + (merkleByteOff j + 8)) 6 := by
            rw [bv_ofNat_toNat_of_lt (by omega), show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hb : u5.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) = u4.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) := by
              unfold MachineState.getByte; rw [hu5, jal_getMem]
            rw [hb, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
              (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j + 8) 6 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
          rw [hregL2 .x20 (by decide), hu5, jal_getReg_ne _ _ _ (by decide), hregU2 .x20 (by decide),
            hregL1 .x20 (by decide), hu2, jal_getReg_ne _ _ _ (by decide), hregU1 .x20 (by decide), hsD_20]
        have hstU3 := symRun_reloc usSymMU3 usIndepMU3 (usSub 182 3 usBlkMU3 rfl (by decide)) u6 hu6_pc'
          (by simp [Result.obligs, usSymMU3.res, Oblig.all])
        set u7 := usSymMU3.res.st.toState u6 (usSymMU3.res.pc.eval u6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 182)) - 0x1000#64)) with hu7
        have hu7_pc : u7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 185) := by
          rw [hu7, SymState.toState_pc]; simp only [usSymMU3.res, E.eval]; decide
        have hregU3 : RegsPreserved [.x10, .x11, .x21] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemU3 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usMemNilMU3 u6 _
        have hfJ3 : fetch verifyImage u7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 872)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 185 0xc99ff0ef#32 rfl u7 hu7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set u8 := (u7.setReg .x1 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 872))) with hu8
        have hu8_pc : u8.pc = 0x1628#64 := by change u7.pc + _ = _; rw [hu7_pc]; decide
        have hu8_ra : u8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 186) := by rw [hu8, jal_getReg_x1, hu7_pc]; decide
        have hmid8 : MidBufHolds u8 (allMid.zeroExtend 1536) := fun k hk => by
          have h1 : u8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = u4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem]
          rw [h1, hmemU2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
        obtain ⟨u9, hstBG, hu9_pc, hu9_10, hregBG, hmemBG⟩ :=
          bitGet_spec codeAt_VF_bit_get u8 hu8_pc (allMid.zeroExtend 1536) hmid8 (merkleBitOff j) 11
            (by omega) (by decide) (by decide)
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [usSymMU3.res, RegFile.get, E.eval, hu6_20])
            (by rw [hu8, jal_getReg_ne _ _ _ (by decide), hu7, SymState.toState_getReg]
                simp only [usSymMU3.res, RegFile.get, E.eval])
        rw [hu8_ra] at hu9_pc
        have hu9_pc' : u9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 186) := by rw [hu9_pc]; decide
        have hu9_mid : u9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) 11).zeroExtend 64 := by
          rw [hu9_10]; exact congrArg (BitVec.zeroExtend 64) (by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
              show merkleBitOff j + b < 1536 by omega, show merkleBitOff j + b < 958 by omega])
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
          simp only [usSymMU3.res, RegFile.get, E.eval, hu6_hi48]
        have hoblU4 : usSymMU4.res.obligs u9 := by
          simp only [Result.obligs, usSymMU4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstU4 := symRun_reloc usSymMU4 usIndepMU4 (usSub 186 6 usBlkMU4 rfl (by decide)) u9 hu9_pc' hoblU4
        set u10 := usSymMU4.res.st.toState u9 (usSymMU4.res.pc.eval u9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 186)) - 0x1000#64)) with hu10
        have hregU4 : RegsPreserved [.x8, .x10, .x20, .x21] u9 u10 := SymState.regsPreserved (by decide) u9 _
        have hmemU4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16)] u9 u10 := by
          rw [hu10]; apply SymState.memEqOutside u9 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 8, ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 16) (by simp)
          simp only [usSymMU4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hu9_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                     (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD u10 := fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          rw [hmemU4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
        have hdm := decodeMerkleNode_uncarried raw allMid hallMid ⟨j, hj_lt⟩ hcp hrk
        refine ⟨_, _, u10, by simp [usSymMU1.res, usSymMU2.res, usSymMU3.res, usSymMU4.res],
          by simp [usSymMU1.res, usSymMU2.res, usSymMU3.res, usSymMU4.res],
          ((((((((hstU1.trans hstJ1).trans hstL1).trans hstU2).trans hstJ2).trans hstL2).trans hstU3).trans hstJ3).trans hstBG).trans hstU4,
          by rw [hu10, SymState.toState_pc]; simp only [usSymMU4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_8]
          rw [merkleByteOff_succ j hj42, hlbU]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hu10, SymState.toState_getReg]; simp only [usSymMU4.res, RegFile.get, E.eval, BinOp.eval, hu9_20]
          rw [merkleBitOff_succ j hj42, hmbU]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem, hu4_lo, hdm.1]
        · rw [hu10, SymState.toState_getMem]
          simp only [usSymMU4.res, memEval, Addr.eval, E.eval, BinOp.eval, hu9_9, hu9_21, hu9_mid,
            show (48#64 : Word).toNat % 64 = 48 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, if_pos rfl, merkle_hi_reconstruct, hdm.2]
        · intro k
          rw [hmemU4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemBG, hu8, jal_getMem, hmemU3, hmemL2, hu5, jal_getMem,
            hmemU2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmem03]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregU4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu8, jal_getReg_ne _ _ _ hr1,
            hregU3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu5, jal_getReg_ne _ _ _ hr1,
            hregU2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hu2, jal_getReg_ne _ _ _ hr1,
            hregU1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · -- Carried branch `[192..221]`
        have hlbC : merkleLoBytes j = 12 := by unfold merkleLoBytes; exact if_neg (fun h => hcp h.1)
        have hmbC : merkleMidBits j = 27 - merkleCarryP j := by unfold merkleMidBits; rw [if_neg hrk, if_neg hcp]
        have hS5 : merkleS5 j = merkleCarryP j := by
          unfold merkleS5; split_ifs <;> first | rfl | omega
        rw [hS5] at hsD_21
        simp only [hrk, hcp, ↓reduceIte] at hsD_pc
        rw [hlbC] at hbo_le; rw [hmbC] at hbit_le
        set P := merkleCarryP j
        have hP_rng : 11 ≤ P ∧ P ≤ 16 := by dsimp only [P] at *; unfold merkleCarryP at *; split_ifs at hcp ⊢ <;> omega
        have hstC1 := symRun_reloc usSymMC1 usIndepMC1 (usSub 192 2 usBlkMC1 rfl (by decide)) sD hsD_pc
          (by simp [Result.obligs, usSymMC1.res, Oblig.all])
        set c1 := usSymMC1.res.st.toState sD (usSymMC1.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 192)) - 0x1000#64)) with hc1
        have hc1_pc : c1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 194) := by
          rw [hc1, SymState.toState_pc]; simp only [usSymMC1.res, E.eval]; decide
        have hregC1 : RegsPreserved [.x10, .x11] sD c1 := SymState.regsPreserved (by decide) sD _
        have hmemC1 : ∀ a, c1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMC1 sD _
        have hfJ1 : fetch verifyImage c1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 824)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 194 0xcc9ff0ef#32 rfl c1 hc1_pc]; rfl
        have hstJ1 := Steps.of_jal_ra hfJ1
        set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 824))) with hc2
        have hc2_pc : c2.pc = 0x167c#64 := by change c1.pc + _ = _; rw [hc1_pc]; decide
        have hc2_ra : c2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 195) := by rw [hc2, jal_getReg_x1, hc1_pc]; decide
        obtain ⟨c3, hstL1, hc3_pc, hc3_10, hregL1, hmemL1⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c2 hc2_pc (BitVec.ofNat 64 (80 + merkleByteOff j)) 8
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [usSymMC1.res, RegFile.get, E.eval, hsD_8])
            (by rw [hc2, jal_getReg_ne _ _ _ (by decide), hc1, SymState.toState_getReg]
                simp only [usSymMC1.res, RegFile.get, E.eval])
        rw [hc2_ra] at hc3_pc
        have hc3_pc' : c3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 195) := by rw [hc3_pc]; decide
        have hmem03 : ∀ a, c3.getMem a = sD.getMem a := fun a => by rw [hmemL1, hc2, jal_getMem, hmemC1]
        have hc3_v0 : c3.getReg .x10 = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hc3_10]
          have hrb : readBuffer c2 (BitVec.ofNat 64 (80 + merkleByteOff j)).toNat 8 = readBuffer sD (80 + merkleByteOff j) 8 := by
            rw [bv_ofNat_toNat_of_lt (by omega)]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k _ => ?_; unfold MachineState.getByte; rw [hc2, jal_getMem, hmemC1]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j) 8 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
          apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (BitVec.isLt _)]
        have hc3_2 : c3.getReg .x2 = US_SP_FRAME := by
          rw [hregL1 .x2 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x2 (by decide), hsD_2]
        have hc3_8 : c3.getReg .x8 = BitVec.ofNat 64 (80 + merkleByteOff j) := by
          rw [hregL1 .x8 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x8 (by decide), hsD_8]
        have hoblC2 : usSymMC2.res.obligs c3 := by
          simp only [Result.obligs, usSymMC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc3_2]; decide
        have hstC2 := symRun_reloc usSymMC2 usIndepMC2 (usSub 195 3 usBlkMC2 rfl (by decide)) c3 hc3_pc' hoblC2
        set c4 := usSymMC2.res.st.toState c3 (usSymMC2.res.pc.eval c3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 195)) - 0x1000#64)) with hc4
        have hc4_pc : c4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 198) := by
          rw [hc4, SymState.toState_pc]; simp only [usSymMC2.res, E.eval]; decide
        have hregC2 : RegsPreserved [.x10, .x11] c3 c4 := SymState.regsPreserved (by decide) c3 _
        have hmemC2 : MemEqOutside [(US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] c3 c4 := by
          rw [hc4]; apply SymState.memEqOutside c3 _
          intro kv hkv a ha
          have h0 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [usSymMC2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc3_2] at heq
          subst heq; revert h0; decide
        have hc4_v0 : c4.getMem (US_SP_FRAME + 56#64) = raw.extractLsb' (8 * merkleByteOff j) 64 := by
          rw [hc4, SymState.toState_getMem]; simp only [usSymMC2.res, memEval, Addr.eval, E.eval, hc3_2, ↓reduceIte, hc3_v0]
        have hfJ2 : fetch verifyImage c4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 840)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 198 0xcb9ff0ef#32 rfl c4 hc4_pc]; rfl
        have hstJ2 := Steps.of_jal_ra hfJ2
        set c5 := (c4.setReg .x1 (c4.pc + 4#64)).setPC (c4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 840))) with hc5
        have hc5_pc : c5.pc = 0x167c#64 := by change c4.pc + _ = _; rw [hc4_pc]; decide
        have hc5_ra : c5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 199) := by rw [hc5, jal_getReg_x1, hc4_pc]; decide
        obtain ⟨c6, hstL2, hc6_pc, hc6_10, hregL2, hmemL2⟩ :=
          loadLeBytes_spec codeAt_VF_load_le_bytes c5 hc5_pc (BitVec.ofNat 64 (80 + merkleByteOff j + 8)) 4
            (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [usSymMC2.res, RegFile.get, E.eval, BinOp.eval, hc3_8]
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [hc5, jal_getReg_ne _ _ _ (by decide), hc4, SymState.toState_getReg]
                simp only [usSymMC2.res, RegFile.get, E.eval])
        rw [hc5_ra] at hc6_pc
        have hc6_pc' : c6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 199) := by rw [hc6_pc]; decide
        have hc6_v1lo : c6.getReg .x10 = BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
          rw [hc6_10]
          have hrb : readBuffer c5 (BitVec.ofNat 64 (80 + merkleByteOff j + 8)).toNat 4 = readBuffer sD (80 + (merkleByteOff j + 8)) 4 := by
            rw [bv_ofNat_toNat_of_lt (by omega), show 80 + merkleByteOff j + 8 = 80 + (merkleByteOff j + 8) by omega]
            apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have hb : c5.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) = c4.getByte (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) := by
              unfold MachineState.getByte; rw [hc5, jal_getMem]
            rw [hb, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
              (BitVec.ofNat 64 (80 + (merkleByteOff j + 8) + k)) (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [US_SP_FRAME, BitVec.toNat_ofNat]; omega)]
            unfold MachineState.getByte; rw [hmem03]
          rw [hrb, readBuffer_slice_eq' sD 80 (merkleByteOff j + 8) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hrawD]
        -- [199..203] + `jal bit_get(27 - P)` [204]
        have hc6_9 : c6.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
          rw [hregL2 .x9 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x9 (by decide),
            hregL1 .x9 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x9 (by decide), hsD_9]
        have hc6_20 : c6.getReg .x20 = BitVec.ofNat 64 (merkleBitOff j) := by
          rw [hregL2 .x20 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x20 (by decide),
            hregL1 .x20 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x20 (by decide), hsD_20]
        have hc6_21 : c6.getReg .x21 = BitVec.ofNat 64 P := by
          rw [hregL2 .x21 (by decide), hc5, jal_getReg_ne _ _ _ (by decide), hregC2 .x21 (by decide),
            hregL1 .x21 (by decide), hc2, jal_getReg_ne _ _ _ (by decide), hregC1 .x21 (by decide), hsD_21]
        have hoblC3 : usSymMC3.res.obligs c6 := by
          simp only [Result.obligs, usSymMC3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc6_9]
          apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hstC3 := symRun_reloc usSymMC3 usIndepMC3 (usSub 199 5 usBlkMC3 rfl (by decide)) c6 hc6_pc' hoblC3
        set c7 := usSymMC3.res.st.toState c6 (usSymMC3.res.pc.eval c6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 199)) - 0x1000#64)) with hc7
        have hc7_pc : c7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 204) := by
          rw [hc7, SymState.toState_pc]; simp only [usSymMC3.res, E.eval]; decide
        have hregC3 : RegsPreserved [.x5, .x10, .x11, .x31] c6 c7 := SymState.regsPreserved (by decide) c6 _
        have hmemC3 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c6 c7 := by
          rw [hc7]; apply SymState.memEqOutside c6 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j) + 24, ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          simp only [usSymMC3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hc6_9] at heq
          have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
        have hc7_v1lo : c7.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
          rw [hc7, SymState.toState_getMem]; simp only [usSymMC3.res, memEval, Addr.eval, E.eval, hc6_9, ↓reduceIte, hc6_v1lo]
        have hfJ3 : fetch verifyImage c7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 948)))) := by
          rw [CodeAt.fetch_at codeAt_VF_unpack_sig 204 0xc4dff0ef#32 rfl c7 hc7_pc]; rfl
        have hstJ3 := Steps.of_jal_ra hfJ3
        set c8 := (c7.setReg .x1 (c7.pc + 4#64)).setPC (c7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 948))) with hc8
        have hc8_pc : c8.pc = 0x1628#64 := by change c7.pc + _ = _; rw [hc7_pc]; decide
        have hc8_ra : c8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 205) := by rw [hc8, jal_getReg_x1, hc7_pc]; decide
        have hmid8 : MidBufHolds c8 (allMid.zeroExtend 1536) := fun k hk => by
          have h1 : c8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c7.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hc8, jal_getMem]
          rw [h1, hmemC3.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h2 : c6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = c4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
            unfold MachineState.getByte; rw [hmemL2, hc5, jal_getMem]
          rw [h2, hmemC2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
            (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              simp only [ADDR_MIDBUF, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          unfold MachineState.getByte; rw [hmem03]; exact hmidD k hk
        obtain ⟨c9, hstBG, hc9_pc, hc9_10, hregBG, hmemBG⟩ :=
          bitGet_spec codeAt_VF_bit_get c8 hc8_pc (allMid.zeroExtend 1536) hmid8 (merkleBitOff j) (27 - P)
            (by omega) (by omega) (by omega)
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [usSymMC3.res, RegFile.get, E.eval, hc6_20])
            (by rw [hc8, jal_getReg_ne _ _ _ (by decide), hc7, SymState.toState_getReg]
                simp only [usSymMC3.res, RegFile.get, E.eval, BinOp.eval, hc6_21]
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega),
                  bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
        rw [hc8_ra] at hc9_pc
        have hc9_pc' : c9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 205) := by rw [hc9_pc]; decide
        have hc9_mid : c9.getReg .x10 = (allMid.extractLsb' (merkleBitOff j) (27 - P)).zeroExtend 64 := by
          rw [hc9_10]; exact congrArg (BitVec.zeroExtend 64) (by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
              show merkleBitOff j + b < 1536 by omega, show merkleBitOff j + b < 958 by omega])
        -- `[205..221]`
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
            hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [US_SP_FRAME, ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemL2, hc5, jal_getMem, hc4_v0]
        have hc9_v1lo : c9.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 24#64) =
            BitVec.ofNat 64 (raw.extractLsb' (8 * (merkleByteOff j + 8)) 32).toNat := by
          rw [hmemBG, hc8, jal_getMem, hc7_v1lo]
        have hoblC4 : usSymMC4.res.obligs c9 := by
          simp only [Result.obligs, usSymMC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc9_2, hc9_9, BitVec.add_zero]
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            first
            | decide
            | (apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_CHAIN, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        have hstC4 := symRun_reloc usSymMC4 usIndepMC4 (usSub 205 17 usBlkMC4 rfl (by decide)) c9 hc9_pc' hoblC4
        set c10 := usSymMC4.res.st.toState c9 (usSymMC4.res.pc.eval c9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 205)) - 0x1000#64)) with hc10
        have hregC4 : RegsPreserved [.x5, .x6, .x7, .x8, .x10, .x20, .x28, .x29, .x30, .x31] c9 c10 :=
          SymState.regsPreserved (by decide) c9 _
        have hmemC4 : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1))] c9 c10 := by
          rw [hc10]; apply SymState.memEqOutside c9 _
          intro kv hkv a ha
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          simp only [usSymMC4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, hc9_9, BitVec.add_zero] at heq
             have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
        have hmemAll : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                     (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] sD c10 := fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          rw [hmemC4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemBG, hc8, jal_getMem,
            hmemC3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemL2, hc5, jal_getMem,
            hmemC2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem03]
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
        refine ⟨_, _, c10, by simp [usSymMC1.res, usSymMC2.res, usSymMC3.res, usSymMC4.res],
          by simp [usSymMC1.res, usSymMC2.res, usSymMC3.res, usSymMC4.res],
          ((((((((hstC1.trans hstJ1).trans hstL1).trans hstC2).trans hstJ2).trans hstL2).trans hstC3).trans hstJ3).trans hstBG).trans hstC4,
          by rw [hc10, SymState.toState_pc]; simp only [usSymMC4.res, E.eval]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_, hmemAll⟩
        · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_8]
          rw [merkleByteOff_succ j hj42, hlbC]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        · rw [hc10, SymState.toState_getReg]; simp only [usSymMC4.res, RegFile.get, E.eval, BinOp.eval, hc9_20, hc9_21]
          rw [merkleBitOff_succ j hj42, hmbC]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]; omega
        · rw [hc10, SymState.toState_getMem]
          simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, BitVec.add_zero]
          have hne8 : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
          rw [if_neg hne8, if_pos trivial, hPmod, hv0_eq, hdm]
          exact carried_shift_lo_eq P (by omega) hP_rng.2 lo96 mid _
        · rw [hc10, SymState.toState_getMem]
          simp only [usSymMC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hc9_2, hc9_9, hc9_21, hc9_v0, hc9_v1lo, hc9_mid,
            show (32#64 : Word).toNat % 64 = 32 from rfl]
          have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j) + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + 8#64 := by
            apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega
          rw [ha, if_pos rfl, hPmod, h64Pmod, hv0_eq, hv1lo_eq, hdm]
          exact carried_shift_hi_eq P (by omega) hP_rng.2 lo96 mid _
        · intro k
          have hqne : ∀ off : Nat, (off = 0 ∨ off = 8 ∨ off = 24) →
              ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) + BitVec.ofNat 64 off := fun off hoff heq => by
            have hto := congrArg BitVec.toNat heq; have hk := k.isLt; unfold N_NODES at hk
            simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
          have hqne0 : ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
            have h0 := hqne 0 (by decide); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
          rw [hc10, SymState.toState_getMem]
          simp only [usSymMC4.res, memEval, Addr.eval, E.eval, hc9_9, BitVec.add_zero]
          rw [if_neg (hqne 8 (by decide)), if_neg hqne0, if_neg (hqne 24 (by decide)),
            hmemBG, hc8, jal_getMem,
            hmemC3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; have := k.isLt; unfold N_NODES at this; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega),
            hmemL2, hc5, jal_getMem,
            hmemC2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := k.isLt; unfold N_NODES at this; simp [US_SP_FRAME, ADDR_NARR, BitVec.toNat_add]; omega),
            hmem03]
        · intro r hr
          have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
          rw [hregC4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregBG r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc8, jal_getReg_ne _ _ _ hr1,
            hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc5, jal_getReg_ne _ _ _ hr1,
            hregC2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregL1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hc2, jal_getReg_ne _ _ _ hr1,
            hregC1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    -- `us_m_next` `[222..224]`
    obtain ⟨stB, cyB, sB, hstB_le, hcyB_le, hstB, hsB_pc, hsB_8, hsB_20, hsB_lo, hsB_hi, hsB_q, hregB, hmemB⟩ := hbody
    have hstN := symRun_reloc usSymMNext usIndepMNext (usSub 222 3 usBlkMNext rfl (by decide)) sB hsB_pc
      (by simp [Result.obligs, usSymMNext.res, Oblig.all])
    set sN := usSymMNext.res.st.toState sB (usSymMNext.res.pc.eval sB + ((VF_US_BASE + BitVec.ofNat 64 (4 * 222)) - 0x1000#64)) with hsN
    have hregN : RegsPreserved [.x9, .x18] sB sN := SymState.regsPreserved (by decide) sB _
    have hmemN : ∀ a, sN.getMem a = sB.getMem a := SymState.memEq_of_nil usMemNilMNext sB _
    have hsB_9 : sB.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + j)) := by
      rw [hregB .x9 (by decide), hregD .x9 (by decide), h9]
    have hsB_18 : sB.getReg .x18 = BitVec.ofNat 64 j := by
      rw [hregB .x18 (by decide), hregD .x18 (by decide), h18]
    have hsB_19 : sB.getReg .x19 = BitVec.ofNat 64 N_MERKLE := by
      rw [hregB .x19 (by decide), hregD .x19 (by decide), h19]
    have hreg0N : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x20, .x21, .x28, .x29, .x30, .x31] s sN :=
      ((hregD.trans hregB (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)).trans hregN
        (fun _ h => h) (fun _ hm => reg_mem_of_subset rfl hm))
    have hmem0N : MemEqOutside [(ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * (N_CHAIN + j + 1)),
                                (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s sN := fun a ha => by
      rw [hmemN, hmemB a ha, hmemD]
    have hq0N : ∀ k : Fin N_NODES,
        sN.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) := fun k => by
      rw [hmemN, hsB_q k, hmemD]
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 N_MERKLE) = decide (j + 1 < N_MERKLE) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst0N : Steps verifyImage s (stD + stB + usSymMNext.res.steps) (stD + cyB + usSymMNext.res.cycles) sN :=
      (hstD.trans hstB).trans hstN
    have hst0N_eq : usSymMNext.res.steps = 3 ∧ usSymMNext.res.cycles = 3 := ⟨rfl, rfl⟩
    cases m with
    | zero =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 225) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show ¬ (j + 1 < N_MERKLE) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨stD + stB + 3, stD + cyB + 3, sN, by omega, by omega, Steps.of_eq hst0N (by omega) (by omega), hsN_pc, ?_, hq0N, hreg0N, ?_⟩
      · intro k hk
        have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by have := k.isLt; unfold N_MERKLE at this hj; dsimp; omega)
        subst hkeq; rw [hmemN, hmemN]; exact ⟨hsB_lo, hsB_hi⟩
      · exact hmem0N.mono (fun a ha rng hrng => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega))
    | succ m' =>
      have hsN_pc : sN.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158) := by
        rw [hsN, SymState.toState_pc]; simp only [usSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hsB_18, hsB_19, hcmp, show j + 1 < N_MERKLE by omega, decide_true, ↓reduceIte]
        decide
      have hrawN : readBuffer sN 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
      have hmidN : MidBufHolds sN (allMid.zeroExtend 1536) := fun k hk => by
        rw [hmem0N.getByte (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega
            · decide)
          (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> (left; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact hmid k hk
      have hdN : ∀ l : Fin 4, sN.getMem (rkDigitAddr l.val) = BitVec.ofNat 64 (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) l) := fun l => by
        rw [hmem0N _ (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          have := l.isLt
          rcases hrng with rfl | rfl <;> (left; simp only [rkDigitAddr, ADDR_DSCR, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact hd l
      obtain ⟨stT, cyT, t, hstT_le, hcyT_le, hstT, htpc, htnodes, htq, hregT, hmemT⟩ :=
        ih (j + 1) (by omega) (by omega) sN hsN_pc (by rw [hreg0N .x2 (by decide), h2]) hrawN hmidN
          (by rw [hregN .x8 (by decide), hsB_8])
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, N_CHAIN, BitVec.toNat_add]; omega)
          (by rw [hsN, SymState.toState_getReg]; simp only [usSymMNext.res, RegFile.get, E.eval, BinOp.eval, hsB_18, bv_ofNat_add])
          (by rw [hregN .x19 (by decide), hsB_19]) (by rw [hregN .x20 (by decide), hsB_20]) hdN
      refine ⟨stD + stB + 3 + stT, stD + cyB + 3 + cyT, t, by omega, by omega,
        Steps.of_eq (hst0N.trans hstT) (by omega) (by omega), htpc, ?_,
        fun k => (htq k).trans (hq0N k), hreg0N.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : j + 1 ≤ k.val
        · exact htnodes k hgt
        · have hkeq : k = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          constructor
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_lo]
          · rw [hmemT _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add]; omega)), hmemN, hsB_hi]
      · refine (hmem0N.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (unfold N_NODES N_CHAIN N_MERKLE at *; omega)
        · intro a ha rng hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (N_CHAIN + j), ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have h1 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

private theorem sigMerkleNode_decodeSig_q (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE) :
    (sigMerkleNode (decodeSig raw) j).2.2 =
      ⟨((raw.extractLsb' 21776 1024).toNat % 19 ^ N_QUINTS / 19 ^ (N_CHAIN + j.val)) % 19,
        Nat.mod_lt _ (by decide)⟩ := by
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes]
  unfold decodeMerkleNode
  by_cases hq0 : j.val < 5
  · rw [dif_pos hq0]; rfl
  rw [dif_neg hq0]
  by_cases hq1 : j.val = 5
  · rw [dif_pos hq1]; rfl
  rw [dif_neg hq1]
  by_cases hq2 : j.val < 15
  · rw [dif_pos hq2]; rfl
  rw [dif_neg hq2]
  by_cases hq3 : j.val = 15
  · rw [dif_pos hq3]; rfl
  rw [dif_neg hq3]
  by_cases hq4 : j.val < 25
  · rw [dif_pos hq4]; rfl
  rw [dif_neg hq4]
  by_cases hq5 : j.val = 25
  · rw [dif_pos hq5]; rfl
  rw [dif_neg hq5]
  by_cases hq6 : j.val < 34
  · rw [dif_pos hq6]; rfl
  rw [dif_neg hq6]
  by_cases hq7 : j.val = 34
  · rw [dif_pos hq7]; rfl
  rw [dif_neg hq7]
  by_cases hq8 : j.val < 41
  · rw [dif_pos hq8]; rfl
  rw [dif_neg hq8]
  rfl

/-! ### Full `unpack_sig` Specification (`unpackSig_spec`) -/

def unpackSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Full RV64IM refinement of `unpack_sig` (`VF_CODE_unpack_sig` at `0x16ac#64`, `sp = DATA_BASE`). -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) (hro : RodataAt s) :
    ∃ st cyc t,
      st ≤ 42200 ∧ cyc ≤ 50200 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeSig raw).validTail then 0#64 else 1#64) ∧
      ((decodeSig raw).validTail = true → SigInMem t (decodeSig raw)) ∧
      RegsPreserved unpackSigClob s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_DSCR.toNat + 32),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192),
                    (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := (raw.extractLsb' 21776 1024).toNat
  have hval_eq : (decodeSig raw).validTail = decide (tailNat < TAIL_LIMIT) := rfl
  obtain ⟨st1, cyc1, s1, hst1_le, hcyc1_le, hst1, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32, hs1_sp40, hs1_sp48,
    hs1_pc, hs1_valid, hreg1, hmem1⟩ := us_phase1_tail s hpc hsp raw hraw hro
  by_cases hval : tailNat < TAIL_LIMIT
  · -- Valid tail path
    have hvalT : (decodeSig raw).validTail = true := by rw [hval_eq]; exact decide_eq_true hval
    have hs1_pc' : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 112) := by
      rw [hs1_pc]; exact if_pos hval
    obtain ⟨hs1_ctrs, hs1_rk, hs1_salt0, hs1_salt1, hs1_salt2, hs1_21, hs1_q⟩ := hs1_valid hval
    have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [hmem1.getByte (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          rcases hrng with rfl | rfl | rfl | rfl <;> (left; simp only [ADDR_TAIL, ADDR_NARR, US_SP_FRAME, ADDR_SALT, ADDR_DSCR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega))]
    -- Phase 2 `[112..136]` (mid only)
    obtain ⟨st2, cyc2, s2, hst2_le, hcyc2_le, hst2, hs2_pc, hs2_mid, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hreg2, hmem2⟩ :=
      us_phase2_mid s1 hs1_pc' raw hraw1 hs1_21
    set allMid : BitVec 958 := usAllMid raw
    have hraw2 : readBuffer s2 80 SIG_BYTES = raw := by
      rw [← hraw1]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [hmem2.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          left; simp only [ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
    -- Chain loop `[137..155]`
    obtain ⟨s3, hst3, hs3_pc, hs3_8, hs3_9, hs3_20, hs3_cnodes, hs3_q, hreg3, hmem3⟩ :=
      us_chain_loop raw allMid rfl N_CHAIN 0 (by decide) (by decide) s2 hs2_pc hraw2 hs2_mid
        hs2_8 (by simpa using hs2_9) hs2_18 hs2_19 hs2_20
    -- Merkle init `[156..157]`
    have hstMI := symRun_reloc usSymMInit usIndepMInit (usSub 156 2 usBlkMInit rfl (by decide)) s3 hs3_pc
      (by simp [Result.obligs, usSymMInit.res, Oblig.all])
    set s4 := usSymMInit.res.st.toState s3 (usSymMInit.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 156)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymMInit.res, E.eval]; decide
    have hregMI : RegsPreserved [.x18, .x19] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMInit s3 _
    have hs4_2 : s4.getReg .x2 = US_SP_FRAME := by
      rw [hregMI .x2 (by decide), hreg3 .x2 (by decide), hreg2 .x2 (by decide), hs1_2]
    have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
      rw [← hraw2]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have h1 : s4.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [hmemMI]
      rw [h1, hmem3.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [ADDR_NARR, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
    have hmid4 : MidBufHolds s4 (allMid.zeroExtend 1536) := fun k hk => by
      have h1 : s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s3.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemMI]
      rw [h1, hmem3.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs2_mid k hk
    have hd4 : ∀ l : Fin 4, s4.getMem (rkDigitAddr l.val) = BitVec.ofNat 64 (rankUnpack ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD) l) := fun l => by
      have hl := l.isLt
      rw [hmemMI, hmem3 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [rkDigitAddr, ADDR_DSCR, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hmem2 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [rkDigitAddr, ADDR_DSCR, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs1_rk l
    -- Merkle loop `[158..224]`
    obtain ⟨st5, cyc5, s5, hst5_le, hcyc5_le, hst5, hs5_pc, hs5_mnodes, hs5_q, hreg5, hmem5⟩ :=
      us_merkle_loop raw allMid rfl N_MERKLE 0 (by decide) (by decide) s4 hs4_pc hs4_2 hraw4 hmid4
        (by rw [hregMI .x8 (by decide), hs3_8]; rfl)
        (by rw [hregMI .x9 (by decide), hs3_9])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval, N_MERKLE])
        (by rw [hregMI .x20 (by decide), hs3_20]; rfl) hd4
    -- Valid exit `[225..226]` + epilogue `[228..236]`
    have hstVD := symRun_reloc usSymValidDone usIndepValidDone (usSub 225 2 usBlkValidDone rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymValidDone.res, Oblig.all])
    set s6 := usSymValidDone.res.st.toState s5 (usSymValidDone.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 225)) - 0x1000#64)) with hs6
    have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 228) := by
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
          simp only [List.mem_singleton] at hrng; subst hrng; right; simp [US_SP_FRAME, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    have hmem1t_sc : ∀ a : Word, a.toNat < ADDR_DSCR.toNat + 32 → t.getMem a = s1.getMem a := fun a ha => by
      rw [hmemEp, hmemVD,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (left; simp only [ADDR_DSCR, ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_ofNat] at ha ⊢; omega)),
        hmemMI,
        hmem3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_DSCR, ADDR_NARR, BitVec.toNat_ofNat] at ha ⊢; omega),
        hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_DSCR, ADDR_MIDBUF, BitVec.toNat_ofNat] at ha ⊢; omega)]
    refine ⟨_, _, t,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hst5_le ⊢; omega,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hcyc5_le ⊢; omega,
      (((((hst1.trans hst2).trans hst3).trans hstMI).trans hst5).trans hstVD).trans hstEp,
      by have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [htpc, ← hmemEp, h0, hs1_sp0],
      by rw [hvalT, if_pos rfl, hregEp .x10 (by decide), hs6, SymState.toState_getReg]; simp [usSymValidDone.res, RegFile.get, E.eval],
      ?_, ?_, ?_⟩
    · intro _
      have hS : tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD < 2 ^ 135 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        apply Nat.div_lt_of_lt_mul
        have h := hval; unfold TAIL_LIMIT TOP_BITS at h
        calc tailNat < 19 ^ N_QUINTS * (CTR_PROD * (RANK_PROD * 2 ^ 135)) := h
          _ = 19 ^ N_QUINTS * CTR_PROD * RANK_PROD * 2 ^ 135 := by ring
      obtain ⟨hsw0, hsw1, hsw2⟩ := salt_words _ hS
      refine ⟨?_, ?_,
        by rw [hmem1t_sc ADDR_SALT (by decide), hs1_salt0, decodeSig_salt raw]; exact hsw0.symm,
        by rw [hmem1t_sc (ADDR_SALT + 8#64) (by decide), hs1_salt1, decodeSig_salt raw]; exact hsw1.symm,
        by rw [hmem1t_sc (ADDR_SALT + 16#64) (by decide), hs1_salt2, decodeSig_salt raw]; exact hsw2.symm,
        fun l => by
          rw [hmem1t_sc _ (by have := l.isLt; simp [ADDR_CTRS, ADDR_DSCR, BitVec.toNat_add]; omega), hs1_ctrs l, decodeSig_ctr64 raw l]⟩
      · intro i
        have hi := i.isLt; unfold N_CHAIN at hi
        have hcn := hs3_cnodes i (Nat.zero_le _)
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEp, hmemVD, hmem5 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI, hcn.1]
        · rw [hmemEp, hmemVD, hmem5 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, N_CHAIN, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI, hcn.2]
        · rw [hmemEp, hmemVD, hs5_q ⟨i.val, by unfold N_NODES; omega⟩, hmemMI,
            hs3_q ⟨i.val, by unfold N_NODES; omega⟩,
            hmem2 _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hs1_q ⟨i.val, by unfold N_NODES; omega⟩]
          unfold quint64; rw [decodeSig_eq_sigFromNodes raw, sigChainNode_sigFromNodes]; rfl
      · intro j
        have hj := j.isLt; unfold N_MERKLE at hj
        have hmn := hs5_mnodes j (Nat.zero_le _)
        refine ⟨by rw [hmemEp, hmemVD, hmn.1], by rw [hmemEp, hmemVD, hmn.2], ?_⟩
        rw [hmemEp, hmemVD, hs5_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩, hmemMI,
          hs3_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩,
          hmem2 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right; simp only [ADDR_MIDBUF, ADDR_NARR, N_CHAIN, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hs1_q ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩]
        rw [sigMerkleNode_decodeSig_q raw j]; rfl
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [ht1, ← hmemEp, h0, hs1_sp0]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      by_cases h8 : r = .x8
      · subst h8; rw [ht8, ← hmemEp, hmem1t_sp 8 (by decide), hs1_sp8]
      by_cases h9 : r = .x9
      · subst h9; rw [ht9, ← hmemEp, hmem1t_sp 16 (by decide), hs1_sp16]
      by_cases h18 : r = .x18
      · subst h18; rw [ht18, ← hmemEp, hmem1t_sp 24 (by decide), hs1_sp24]
      by_cases h19 : r = .x19
      · subst h19; rw [ht19, ← hmemEp, hmem1t_sp 32 (by decide), hs1_sp32]
      by_cases h20 : r = .x20
      · subst h20; rw [ht20, ← hmemEp, hmem1t_sp 40 (by decide), hs1_sp40]
      by_cases h21 : r = .x21
      · subst h21; rw [ht21, ← hmemEp, hmem1t_sp 48 (by decide), hs1_sp48]
      have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] := by
        intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h8 rfl
        · exact h9 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h18 rfl
        · exact h19 rfl
        · exact h20 rfl
        · exact h21 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
      rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregVD r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg5 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregMI r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg3 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg2 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]
    · intro a ha
      have h0 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
      have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
      have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      rw [hmemEp, hmemVD,
        hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h3.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)
          · exact h4.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _)) (fun h => h)),
        hmemMI,
        hmem3 a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          exact h3.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
        hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
        hmem1 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;>
            [exact h2; exact h3; exact h4; exact h0])]
  · -- Invalid tail path (`[227]` + epilogue)
    have hvalF : (decodeSig raw).validTail = false := by rw [hval_eq]; exact decide_eq_false hval
    have hs1_pc' : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by
      rw [hs1_pc]; exact if_neg hval
    have hstID := symRun_reloc usSymInvalidDone usIndepInvalidDone (usSub 227 1 usBlkInvalidDone rfl (by decide)) s1 hs1_pc'
      (by simp [Result.obligs, usSymInvalidDone.res, Oblig.all])
    set s2 := usSymInvalidDone.res.st.toState s1 (usSymInvalidDone.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 227)) - 0x1000#64)) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 228) := by
      rw [hs2, SymState.toState_pc]; simp only [usSymInvalidDone.res, E.eval]; decide
    have hregID : RegsPreserved [.x10] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemID : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilInvalidDone s1 _
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      us_epilogue s2 hs2_pc (by rw [hregID .x2 (by decide), hs1_2])
    refine ⟨_, _, t,
      by simp only [usSymInvalidDone.res]; omega,
      by simp only [usSymInvalidDone.res]; omega,
      (hst1.trans hstID).trans hstEp,
      by rw [htpc, hmemID, hs1_sp0],
      by rw [hvalF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hregEp .x10 (by decide), hs2, SymState.toState_getReg]; simp [usSymInvalidDone.res, RegFile.get, E.eval],
      (fun h => by rw [hvalF] at h; cases h), ?_, ?_⟩
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; rw [ht1, hmemID, hs1_sp0]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      by_cases h8 : r = .x8
      · subst h8; rw [ht8, hmemID, hs1_sp8]
      by_cases h9 : r = .x9
      · subst h9; rw [ht9, hmemID, hs1_sp16]
      by_cases h18 : r = .x18
      · subst h18; rw [ht18, hmemID, hs1_sp24]
      by_cases h19 : r = .x19
      · subst h19; rw [ht19, hmemID, hs1_sp32]
      by_cases h20 : r = .x20
      · subst h20; rw [ht20, hmemID, hs1_sp40]
      by_cases h21 : r = .x21
      · subst h21; rw [ht21, hmemID, hs1_sp48]
      have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30] := by
        intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h8 rfl
        · exact h9 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact h18 rfl
        · exact h19 rfl
        · exact h20 rfl
        · exact h21 rfl
        · exact hr (by decide)
        · exact hr (by decide)
        · exact hr (by decide)
      rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregID r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]
    · intro a ha
      have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
      have h4 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
      have h5 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
      rw [hmemEp, hmemID, hmem1 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl <;>
          [exact h2; exact h3; exact h4; exact h5])]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
