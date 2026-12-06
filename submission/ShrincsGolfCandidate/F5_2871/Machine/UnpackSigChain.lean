import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigTail
import ShrincsGolfCandidate.F5_2871.TailRadix
import ShrincsGolfCandidate.F5_2871.JointCover
import ShrincsGolfCandidate.F5_2871.JointCode
import ShrincsGolfCandidate.F5d.DenseAt

/-!
# F5_2871 `unpack_sig` Phase 3, part 1 (`UnpackSigChain.lean`)

Merkle offset schedule, symbolic blocks of `VF_CODE_unpack_sig[140..229]`, `us_chain_loop` (136 chain nodes),
`us_merkle_dispatch` and the per-node decode lemmas. Split from `UnpackSigProof.lean` to keep each Lean process small.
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

/-! ### Shared Merkle Offset Schedule (`j ∈ 0..41`) -/

def merkleCarryP (j : Nat) : Nat :=
  if j = 4 then 15
  else if j = 14 then 15
  else if j = 24 then 15
  else if j = 33 then 15
  else if j = 40 then 16
  else 0

def merkleByteOff (j : Nat) : Nat :=
  if j ≤ 4 then 2040 + 14 * j
  else if j ≤ 14 then 2108 + 14 * (j - 5)
  else if j ≤ 24 then 2246 + 14 * (j - 15)
  else if j ≤ 33 then 2384 + 14 * (j - 25)
  else if j ≤ 40 then 2508 + 14 * (j - 34)
  else 2604

/-- S 2843: the four label slots send no middle bits; the gate slot `40` sends 10. -/
def merkleBitOff (j : Nat) : Nat :=
  if j ≤ 4 then 408 + 10 * j
  else if j ≤ 14 then 448 + 10 * (j - 5)
  else if j ≤ 24 then 538 + 10 * (j - 15)
  else if j ≤ 33 then 628 + 10 * (j - 25)
  else if j ≤ 40 then 708 + 10 * (j - 34)
  else 778

/-- Middle bits read for Merkle node `j`. -/
def merkleMidW (j : Nat) : Nat := if merkleCarryP j = 0 then 10 else if j = 40 then 10 else 0

/-- `s5` after the Merkle dispatch: the layer `l` for the label slots, `16` for the gate slot, else `0`. -/
def merkleS5 (j : Nat) : Nat :=
  if j = 4 then 0 else if j = 14 then 1 else if j = 24 then 2 else if j = 33 then 3 else if j = 40 then 16 else 0

/-- Layer of a label slot. -/
def labOf (j : Nat) : Fin 4 :=
  if j = 4 then ⟨0, by decide⟩ else if j = 14 then ⟨1, by decide⟩ else if j = 24 then ⟨2, by decide⟩ else ⟨3, by decide⟩

/-- The tail's middle number (above the 177 quints). -/
def usMid (raw : Bytes SIG_BYTES) : Nat := (raw.extractLsb' 21600 1144).toNat / 35 ^ N_QUINTS

/-- The 179 top bits (remMid, salt, low counter bits). -/
def usTop (raw : Bytes SIG_BYTES) : BitVec TOP_BITS :=
  BitVec.ofNat TOP_BITS (usMid raw / LABEL_D01 / LABEL_D23 / JOINT_NA)

/-- `remMid ++ midLo` (778 bits). -/
def usAllMid (raw : Bytes SIG_BYTES) : BitVec 778 := (usTop raw).extractLsb' 0 10 ++ raw.extractLsb' 20832 768

/-- The four label digits. -/
def usQd (raw : Bytes SIG_BYTES) : Fin 4 → Nat :=
  tailLabelDigits (usMid raw % LABEL_D01) (usMid raw / LABEL_D01 % LABEL_D23)

theorem merkleByteOff_succ (j : Nat) (hj : j < 41) :
    merkleByteOff (j + 1) = merkleByteOff j + (if merkleCarryP j = 0 then 14 else 12) := by
  interval_cases j <;> decide

theorem merkleBitOff_succ (j : Nat) (hj : j < 41) :
    merkleBitOff (j + 1) = merkleBitOff j + merkleMidW j := by
  interval_cases j <;> decide

theorem merkleByteOff_le (j : Nat) (hj : j < 41) :
    merkleByteOff j + (if merkleCarryP j = 0 then 14 else 12) ≤ 2604 := by
  interval_cases j <;> decide

theorem merkleBitOff_le (j : Nat) (hj : j < 41) :
    merkleBitOff j + merkleMidW j ≤ 778 := by
  interval_cases j <;> decide

/-! ### Bit-Level Reconstruction Helpers -/

theorem readBuffer_slice_eq' (s : MachineState) (base off len total : Nat)
    (h : off + len ≤ total) :
    readBuffer s (base + off) len = (readBuffer s base total).extractLsb' (8 * off) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (base + off) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s base total (8 * off + bit) (by omega)]
  have hd : (8 * off + bit) / 8 = off + bit / 8 := by omega
  have hm : (8 * off + bit) % 8 = bit % 8 := by omega
  rw [hd, hm, Nat.add_assoc]

theorem chain_hi_reconstruct (lo56 : BitVec 56) (mid3 : BitVec 3) :
    BitVec.ofNat 64 lo56.toNat ||| ((mid3.zeroExtend 64) <<< 56) =
      (mid3 ++ lo56).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h56 : b < 56
  · have h59 : b < 59 := by omega
    simp only [h56, h59, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and, ↓reduceIte]
    rfl
  · have hf : lo56.toNat.testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le lo56.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    by_cases h59 : b < 59
    · simp only [h56, h59, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        ↓reduceIte, show b - 56 < 64 by omega, hf]
    · have hmf : mid3.getLsbD (b - 56) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le mid3.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h56, h59, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
        show b - 56 < 64 by omega, decide_true, ↓reduceIte, hf, hmf]

theorem merkle_hi_reconstruct (lo48 : BitVec 48) (mid10 : BitVec 10) :
    BitVec.ofNat 64 lo48.toNat ||| ((mid10.zeroExtend 64) <<< 48) =
      (mid10 ++ lo48).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  by_cases h48 : b < 48
  · have h58 : b < 58 := by omega
    simp only [h48, h58, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and, ↓reduceIte]
    rfl
  · have hf : lo48.toNat.testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le lo48.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    by_cases h58 : b < 58
    · simp only [h48, h58, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
        ↓reduceIte, show b - 48 < 64 by omega, hf]
    · have hmf : mid10.getLsbD (b - 48) = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le mid10.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      simp only [h48, h58, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
        show b - 48 < 64 by omega, decide_true, ↓reduceIte, hf, hmf]

theorem decodeSig_eq_sigFromNodes (raw : Bytes SIG_BYTES) :
    let tailNat := (raw.extractLsb' 21600 1144).toNat
    let k := JointCode.jointUnrank (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA)
    decodeSig raw = sigFromNodes
      (fun i => mkNodeC ((raw.extractLsb' 0 16320).extractLsb' (120 * i.val) 120)
                        (((usAllMid raw).extractLsb' 0 408).extractLsb' (3 * i.val) 3)
                        ⟨(tailNat % 35 ^ N_QUINTS / 35 ^ i.val) % 35, Nat.mod_lt _ (by decide)⟩)
      (decodeMerkleNode (raw.extractLsb' 16320 4512) ((usAllMid raw).extractLsb' 408 370) (usQd raw)
        (fun j => ⟨(tailNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩))
      ((usTop raw).extractLsb' 10 97)
      (BitVec.ofNat 23 (k.1 * 2 ^ 18 + ((usTop raw).extractLsb' 107 18).toNat))
      (BitVec.ofNat 23 (k.2.1 * 2 ^ 18 + ((usTop raw).extractLsb' 125 18).toNat))
      (BitVec.ofNat 23 (k.2.2.1 * 2 ^ 18 + ((usTop raw).extractLsb' 143 18).toNat))
      (BitVec.ofNat 22 (k.2.2.2 * 2 ^ 18 + ((usTop raw).extractLsb' 161 18).toNat))
      (decide (tailNat < TAIL_LIMIT)) := rfl

theorem carried_shift_lo_eq (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 26)
    (lo96 : BitVec 96) (mid : BitVec (26 - P)) (q : Fin 35) :
    (lo96.extractLsb' 0 64) <<< P = (mkCarriedNodeM P lo96 mid q).1 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkCarriedNodeM
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hb, decide_true, Bool.true_and, Nat.zero_add, show b < 122 by omega]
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

theorem carried_shift_hi_eq (P : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 26)
    (lo96 : BitVec 96) (mid : BitVec (26 - P)) (q : Fin 35) :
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
  · have h58 : b < 58 := by omega
    have h64b : 64 + b < 122 := by omega
    have hpow : 2 ^ (64 + b) = 2 ^ (64 - P + b) * 2 ^ P := by rw [← pow_add]; congr 1; omega
    simp only [hlt, h58, h64b, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.true_and,
      v0, BitVec.getLsbD_extractLsb', show 64 - P + b < 64 by omega, Nat.zero_add]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P),
      ← Nat.shiftRight_eq_div_pow, ← Nat.testBit, ← BitVec.getLsbD, BitVec.getLsbD_append]
    simp [show 64 - P + b < 96 by omega]
  · have hv0f : v0.getLsbD (64 - P + b) = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le v0.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    have hbp : b - P < 64 := by omega
    simp only [hlt, hv0f, hbp, decide_true, decide_false, Bool.not_false, Bool.false_or, Bool.true_and, hv1_bit (b - P) hbp]
    by_cases h58 : b < 58
    · have h64b : 64 + b < 122 := by omega
      have hpow : 2 ^ (64 + b) = 2 ^ (64 + (b - P)) * 2 ^ P := by rw [← pow_add]; congr 1; omega
      simp only [h58, h64b, decide_true, Bool.true_and]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ P),
        ← Nat.shiftRight_eq_div_pow, ← Nat.testBit, ← BitVec.getLsbD]
    · simp only [h58, decide_false, Bool.false_and]
      have hhi : 26 - P + 96 ≤ 64 + (b - P) := by omega
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (mid ++ lo96).isLt (Nat.pow_le_pow_right (by decide) hhi))]; rfl

/-! ### Phase 3 Symbolic Blocks (`us_chain_loop`, `us_merkle_loop`, exits) -/

def usBlkC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 140).take 2
def usBlkC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 143).take 3
def usBlkC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 147).take 3
def usBlkC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 151).take 8
def usBlkMInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 159).take 2

def usBlkMChk4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 161).take 3
def usBlkMChk14 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 164).take 3
def usBlkMChk24 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 167).take 3
def usBlkMChk33 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 170).take 3
def usBlkMChk40 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 173).take 3
def usBlkMNoCarry : List (BitVec 32) := (VF_CODE_unpack_sig.drop 176).take 1

def usBlkMU1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 177).take 2
def usBlkMU2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 180).take 3
def usBlkMU3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 184).take 3
def usBlkMU4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 188).take 6

def usBlkMC1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 194).take 2
def usBlkMC2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 197).take 3
def usBlkMC3 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 201).take 5
def usBlkMC4 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 207).take 17

def usBlkMNext : List (BitVec 32) := (VF_CODE_unpack_sig.drop 224).take 3
def usBlkValidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 227).take 2
def usBlkInvalidDone : List (BitVec 32) := (VF_CODE_unpack_sig.drop 229).take 1

shrincs_block usSymC1 := symRun {} usBlkC1 0x1000#64 4
shrincs_block usSymC2 := symRun {} usBlkC2 0x1000#64 5
shrincs_block usSymC3 := symRun {} usBlkC3 0x1000#64 5
shrincs_block usSymC4 := symRun {} usBlkC4 0x1000#64 10
shrincs_block usSymMInit := symRun {} usBlkMInit 0x1000#64 4

shrincs_block usSymMChk4 := symRun {} usBlkMChk4 0x1000#64 5
shrincs_block usSymMChk14 := symRun {} usBlkMChk14 0x1000#64 5
shrincs_block usSymMChk24 := symRun {} usBlkMChk24 0x1000#64 5
shrincs_block usSymMChk33 := symRun {} usBlkMChk33 0x1000#64 5
shrincs_block usSymMChk40 := symRun {} usBlkMChk40 0x1000#64 5
shrincs_block usSymMNoCarry := symRun {} usBlkMNoCarry 0x1000#64 3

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

theorem usIndepC1 : allPcIndep usBlkC1 = true := by decide
theorem usIndepC2 : allPcIndep usBlkC2 = true := by decide
theorem usIndepC3 : allPcIndep usBlkC3 = true := by decide
theorem usIndepC4 : allPcIndep usBlkC4 = true := by decide
theorem usIndepMInit : allPcIndep usBlkMInit = true := by decide
theorem usIndepMChk4 : allPcIndep usBlkMChk4 = true := by decide
theorem usIndepMChk14 : allPcIndep usBlkMChk14 = true := by decide
theorem usIndepMChk24 : allPcIndep usBlkMChk24 = true := by decide
theorem usIndepMChk33 : allPcIndep usBlkMChk33 = true := by decide
theorem usIndepMChk40 : allPcIndep usBlkMChk40 = true := by decide
theorem usIndepMNoCarry : allPcIndep usBlkMNoCarry = true := by decide
theorem usIndepMU1 : allPcIndep usBlkMU1 = true := by decide
theorem usIndepMU2 : allPcIndep usBlkMU2 = true := by decide
theorem usIndepMU3 : allPcIndep usBlkMU3 = true := by decide
theorem usIndepMU4 : allPcIndep usBlkMU4 = true := by decide
theorem usIndepMC1 : allPcIndep usBlkMC1 = true := by decide
theorem usIndepMC2 : allPcIndep usBlkMC2 = true := by decide
theorem usIndepMC3 : allPcIndep usBlkMC3 = true := by decide
theorem usIndepMC4 : allPcIndep usBlkMC4 = true := by decide
theorem usIndepMNext : allPcIndep usBlkMNext = true := by decide
theorem usIndepValidDone : allPcIndep usBlkValidDone = true := by decide
theorem usIndepInvalidDone : allPcIndep usBlkInvalidDone = true := by decide

theorem usMemNilC1 : usSymC1.res.st.mem = [] := rfl
theorem usMemNilC3 : usSymC3.res.st.mem = [] := rfl
theorem usMemNilMInit : usSymMInit.res.st.mem = [] := rfl
theorem usMemNilMChk4 : usSymMChk4.res.st.mem = [] := rfl
theorem usMemNilMChk14 : usSymMChk14.res.st.mem = [] := rfl
theorem usMemNilMChk24 : usSymMChk24.res.st.mem = [] := rfl
theorem usMemNilMChk33 : usSymMChk33.res.st.mem = [] := rfl
theorem usMemNilMChk40 : usSymMChk40.res.st.mem = [] := rfl
theorem usMemNilMNoCarry : usSymMNoCarry.res.st.mem = [] := rfl
theorem usMemNilMU1 : usSymMU1.res.st.mem = [] := rfl
theorem usMemNilMU3 : usSymMU3.res.st.mem = [] := rfl
theorem usMemNilMC1 : usSymMC1.res.st.mem = [] := rfl
theorem usMemNilMNext : usSymMNext.res.st.mem = [] := rfl
theorem usMemNilValidDone : usSymValidDone.res.st.mem = [] := rfl
theorem usMemNilInvalidDone : usSymInvalidDone.res.st.mem = [] := rfl

/-! ### `us43_carried` blocks (`VF_CODE_s43[106..132]` at `0x256c`) -/

def usBlkMJ : List (BitVec 32) := (VF_CODE_unpack_sig.drop 194).take 1
def usBlkMC1b : List (BitVec 32) := (VF_CODE_unpack_sig.drop 195).take 1
def ucBlkG0 : List (BitVec 32) := (VF_CODE_s43.drop 106).take 2
def ucBlkG1 : List (BitVec 32) := (VF_CODE_s43.drop 108).take 2
def ucBlkL1 : List (BitVec 32) := (VF_CODE_s43.drop 110).take 2
def ucBlkL2 : List (BitVec 32) := (VF_CODE_s43.drop 113).take 3
def ucBlkL3a : List (BitVec 32) := (VF_CODE_s43.drop 117).take 9
def ucBlkL3b : List (BitVec 32) := (VF_CODE_s43.drop 126).take 7

shrincs_block usSymMJ := symRun {} usBlkMJ 0x1000#64 3
shrincs_block usSymMC1b := symRun {} usBlkMC1b 0x1000#64 3
shrincs_block ucSymG0 := symRun {} ucBlkG0 0x1000#64 4
shrincs_block ucSymG1 := symRun {} ucBlkG1 0x1000#64 4
shrincs_block ucSymL1 := symRun {} ucBlkL1 0x1000#64 4
shrincs_block ucSymL2 := symRun {} ucBlkL2 0x1000#64 5
shrincs_block ucSymL3a := symRun {} ucBlkL3a 0x1000#64 12
shrincs_block ucSymL3b := symRun {} ucBlkL3b 0x1000#64 10

theorem usIndepMJ : allPcIndep usBlkMJ = true := by decide
theorem usIndepMC1b : allPcIndep usBlkMC1b = true := by decide
theorem ucIndepG0 : allPcIndep ucBlkG0 = true := by decide
theorem ucIndepG1 : allPcIndep ucBlkG1 = true := by decide
theorem ucIndepL1 : allPcIndep ucBlkL1 = true := by decide
theorem ucIndepL2 : allPcIndep ucBlkL2 = true := by decide
theorem ucIndepL3a : allPcIndep ucBlkL3a = true := by decide
theorem ucIndepL3b : allPcIndep ucBlkL3b = true := by decide

theorem usMemNilMJ : usSymMJ.res.st.mem = [] := rfl
theorem usMemNilMC1b : usSymMC1b.res.st.mem = [] := rfl
theorem ucMemNilG0 : ucSymG0.res.st.mem = [] := rfl
theorem ucMemNilG1 : ucSymG1.res.st.mem = [] := rfl
theorem ucMemNilL1 : ucSymL1.res.st.mem = [] := rfl

theorem ucSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_s43.drop idx).take len = blk) (hb : idx + len ≤ 146) :
    CodeAt verifyImage (0x256c#64 + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_s43 idx len (by have : VF_CODE_s43.length = 146 := rfl; omega)

/-- Gate slot entry: `jal zero us43_carried`; `addi t0,16; bne s5,t0` (not taken); `addi a0,s0,0; jal zero [195]`;
`addi a1,zero,8`, reaching `[196]` (6 steps). -/
theorem us_gate_entry (sD : MachineState) (hpc : sD.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 194))
    (h21 : sD.getReg .x21 = BitVec.ofNat 64 16) :
    ∃ c1, Steps verifyImage sD 6 6 c1 ∧ c1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 196) ∧
      c1.getReg .x10 = sD.getReg .x8 ∧ c1.getReg .x11 = BitVec.ofNat 64 8 ∧
      RegsPreserved [.x5, .x10, .x11] sD c1 ∧ (∀ a, c1.getMem a = sD.getMem a) := by
  have hst1 := symRun_reloc usSymMJ usIndepMJ (usSub 194 1 usBlkMJ rfl (by decide)) sD hpc
    (by simp [Result.obligs, usSymMJ.res, Oblig.all])
  set s1 := usSymMJ.res.st.toState sD (usSymMJ.res.pc.eval sD + ((VF_US_BASE + BitVec.ofNat 64 (4 * 194)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 106) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymMJ.res, E.eval]; decide
  have hreg1 : RegsPreserved [] sD s1 := SymState.regsPreserved (by decide) sD _
  have hmem1 : ∀ a, s1.getMem a = sD.getMem a := SymState.memEq_of_nil usMemNilMJ sD _
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 16 := by rw [hreg1 .x21 (by decide), h21]
  have hst2 := symRun_reloc ucSymG0 ucIndepG0 (ucSub 106 2 ucBlkG0 rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, ucSymG0.res, Oblig.all])
  set s2 := ucSymG0.res.st.toState s1 (ucSymG0.res.pc.eval s1 + ((0x256c#64 + BitVec.ofNat 64 (4 * 106)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = 0x256c#64 + BitVec.ofNat 64 (4 * 108) := by
    rw [hs2, SymState.toState_pc]; simp only [ucSymG0.res, E.eval, CmpOp.eval, hs1_21]; decide
  have hreg2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil ucMemNilG0 s1 _
  have hst3 := symRun_reloc ucSymG1 ucIndepG1 (ucSub 108 2 ucBlkG1 rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, ucSymG1.res, Oblig.all])
  set s3 := ucSymG1.res.st.toState s2 (ucSymG1.res.pc.eval s2 + ((0x256c#64 + BitVec.ofNat 64 (4 * 108)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 195) := by
    rw [hs3, SymState.toState_pc]; simp only [ucSymG1.res, E.eval]; decide
  have hreg3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil ucMemNilG1 s2 _
  have hs3_10 : s3.getReg .x10 = sD.getReg .x8 := by
    rw [hs3, SymState.toState_getReg]; simp only [ucSymG1.res, RegFile.get, E.eval]
    rw [hreg2 .x8 (by decide), hreg1 .x8 (by decide)]
  have hst4 := symRun_reloc usSymMC1b usIndepMC1b (usSub 195 1 usBlkMC1b rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, usSymMC1b.res, Oblig.all])
  set s4 := usSymMC1b.res.st.toState s3 (usSymMC1b.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 195)) - 0x1000#64)) with hs4
  have hreg4 : RegsPreserved [.x11] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMC1b s3 _
  refine ⟨s4, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4, SymState.toState_pc]; simp only [usSymMC1b.res, E.eval]; decide
  · rw [hreg4 .x10 (by decide), hs3_10]
  · rw [hs4, SymState.toState_getReg]; simp only [usSymMC1b.res, RegFile.get, E.eval]
  · intro r hr
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    rw [hreg4 r (by simpa using h11), hreg3 r (by simpa using h10), hreg2 r (by simpa using h5), hreg1 r (by simp)]
  · intro a; rw [hmem4, hmem3, hmem2, hmem1]

/-! ### `us_chain_loop` (`[140..158]`, 136 chain nodes) -/

theorem us_chain_loop (raw : Bytes SIG_BYTES) (allMid : BitVec 778)
    (hallMid : allMid = usAllMid raw) :
    ∀ (rem i : Nat) (_hi : i + rem = N_CHAIN) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 140) →
      readBuffer s 80 SIG_BYTES = raw →
      MidBufHolds s (allMid.zeroExtend 1024) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = BitVec.ofNat 64 N_CHAIN →
      s.getReg .x20 = BitVec.ofNat 64 (3 * i) →
      ∃ t,
        Steps verifyImage s (155 * rem) (155 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 159) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2040) ∧
        t.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * N_CHAIN) ∧
        t.getReg .x20 = 408#64 ∧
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
    have hi136 : i < 136 := hi_lt
    -- [140..141] + `jal load_le_bytes(8)` [142]
    have hst1 := symRun_reloc usSymC1 usIndepC1 (usSub 140 2 usBlkC1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymC1.res, Oblig.all])
    set s1 := usSymC1.res.st.toState s (usSymC1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 142) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymC1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilC1 s _
    have hfJ1 : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 616)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 142 0xd99ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ1 := Steps.of_jal_ra hfJ1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 616))) with hs2
    have hs2_pc : s2.pc = 0x1690#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 143) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstL1, hs3_pc, hs3_10, hregL1, hmemL1⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 15 * i)) 8
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymC1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymC1.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 143) := by rw [hs3_pc]; decide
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
    -- [143..145] + `jal load_le_bytes(7)` [146]
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) := by
      rw [hregL1 .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := by
      rw [hregL1 .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x9 (by decide), h9]
    have hobl2 : usSymC2.res.obligs s3 := by
      simp only [Result.obligs, usSymC2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst2 := symRun_reloc usSymC2 usIndepC2 (usSub 143 3 usBlkC2 rfl (by decide)) s3 hs3_pc' hobl2
    set s4 := usSymC2.res.st.toState s3 (usSymC2.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 143)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 146) := by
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
    have hfJ2 : fetch verifyImage s4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 632)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 146 0xd89ff0ef#32 rfl s4 hs4_pc]; rfl
    have hstJ2 := Steps.of_jal_ra hfJ2
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 632))) with hs5
    have hs5_pc : s5.pc = 0x1690#64 := by change s4.pc + _ = _; rw [hs4_pc]; decide
    have hs5_ra : s5.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 147) := by rw [hs5, jal_getReg_x1, hs4_pc]; decide
    obtain ⟨s6, hstL2, hs6_pc, hs6_10, hregL2, hmemL2⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s5 hs5_pc (BitVec.ofNat 64 (80 + 15 * i + 8)) 7
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [MEMORY_BYTES]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [usSymC2.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4, SymState.toState_getReg]
            simp only [usSymC2.res, RegFile.get, E.eval])
    rw [hs5_ra] at hs6_pc
    have hs6_pc' : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 147) := by rw [hs6_pc]; decide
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
    -- [147..149] + `jal bit_get(3)` [150]
    have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (3 * i) := by
      rw [hregL2 .x20 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg2 .x20 (by decide),
        hregL1 .x20 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hreg1 .x20 (by decide), h20]
    have hst3 := symRun_reloc usSymC3 usIndepC3 (usSub 147 3 usBlkC3 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, usSymC3.res, Oblig.all])
    set s7 := usSymC3.res.st.toState s6 (usSymC3.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 147)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 150) := by
      rw [hs7, SymState.toState_pc]; simp only [usSymC3.res, E.eval]; decide
    have hreg3 : RegsPreserved [.x10, .x11, .x21] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem3 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilC3 s6 _
    have hfJ3 : fetch verifyImage s7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 732)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 150 0xd25ff0ef#32 rfl s7 hs7_pc]; rfl
    have hstJ3 := Steps.of_jal_ra hfJ3
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 732))) with hs8
    have hs8_pc : s8.pc = 0x163c#64 := by change s7.pc + _ = _; rw [hs7_pc]; decide
    have hs8_ra : s8.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 151) := by rw [hs8, jal_getReg_x1, hs7_pc]; decide
    have hmid8 : MidBufHolds s8 (allMid.zeroExtend 1024) := fun k hk => by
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
      bitGet_spec codeAt_VF_bit_get s8 hs8_pc (allMid.zeroExtend 1024) hmid8 (3 * i) 3
        (by omega) (by decide) (by decide)
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [usSymC3.res, RegFile.get, E.eval, hs6_20])
        (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
            simp only [usSymC3.res, RegFile.get, E.eval])
    rw [hs8_ra] at hs9_pc
    have hs9_pc' : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 151) := by rw [hs9_pc]; decide
    have hs9_mid : s9.getReg .x10 = (allMid.extractLsb' (3 * i) 3).zeroExtend 64 := by
      rw [hs9_10]; exact congrArg (BitVec.zeroExtend 64) (by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, show 3 * i + b < 1024 by omega, show 3 * i + b < 778 by omega])
    -- [151..158]: combine hi, store `8(s1)`, bump pointers & branch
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
    have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 (3 * i) := by
      rw [hregBG .x20 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg3 .x20 (by decide), hs6_20]
    have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (raw.extractLsb' (120 * i + 64) 56).toNat := by
      rw [hregBG .x21 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
      simp only [usSymC3.res, RegFile.get, E.eval, hs6_hi56]
    have hobl4 : usSymC4.res.obligs s9 := by
      simp only [Result.obligs, usSymC4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_9]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst4 := symRun_reloc usSymC4 usIndepC4 (usSub 151 8 usBlkC4 rfl (by decide)) s9 hs9_pc' hobl4
    set s10 := usSymC4.res.st.toState s9 (usSymC4.res.pc.eval s9 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 151)) - 0x1000#64)) with hs10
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
          mkNodeC ((raw.extractLsb' 0 16320).extractLsb' (120 * i) 120)
                  ((allMid.extractLsb' 0 408).extractLsb' (3 * i) 3)
                  ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ i) % 35, Nat.mod_lt _ (by decide)⟩ := by
        rw [hallMid]
        exact sigChainNode_sigFromNodes _ _ _ _ _ _ _ _ ⟨i, hi_lt⟩
      rw [hsc]
      constructor
      · rw [hmem4 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemBG, hs8, jal_getMem, hmem3, hmemL2, hs5, jal_getMem, hs4_lo]
        unfold mkNodeC; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show b < 120 by omega, show 120 * i + b < 16320 by omega]
      · rw [hs10, SymState.toState_getMem]
        simp only [usSymC4.res, memEval, Addr.eval, E.eval, BinOp.eval, hs9_9, hs9_21, hs9_mid,
          show (56#64 : Word).toNat % 64 = 56 from rfl]
        have ha : ADDR_NARR + BitVec.ofNat 64 (32 * i + 8) = ADDR_NARR + BitVec.ofNat 64 (32 * i) + 8#64 := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
        rw [ha, if_pos rfl, chain_hi_reconstruct]
        unfold mkNodeC; dsimp only
        have hmEq : allMid.extractLsb' (3 * i) 3 = (allMid.extractLsb' 0 408).extractLsb' (3 * i) 3 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 3 * i + b < 408 by omega]
        have hlEq : raw.extractLsb' (120 * i + 64) 56 = ((raw.extractLsb' 0 16320).extractLsb' (120 * i) 120).extractLsb' 64 56 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 120 by omega,
            show 120 * i + (64 + b) < 16320 by omega, show 120 * i + 64 + b = 120 * i + (64 + b) by omega]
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
    have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (3 * (i + 1)) := by
      rw [hs10, SymState.toState_getReg]; simp only [usSymC4.res, RegFile.get, E.eval, BinOp.eval, hs9_20]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    cases m with
    | zero =>
      have hi1 : i + 1 = N_CHAIN := by omega
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 159) := by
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
      have hs10_pc : s10.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 140) := by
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
      have hmid10 : MidBufHolds s10 (allMid.zeroExtend 1024) := fun k hk => by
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

/-! ### `us_merkle_dispatch` (`[161..176]`) and `us_merkle_loop` (`[161..226]`) -/

theorem bv_beq_ofNat_const (j c : Nat) (hj : j < 64) (hc : c < 64) :
    (BitVec.ofNat 64 j == BitVec.ofNat 64 c) = decide (j = c) := by
  by_cases h : j = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 c := fun heq => h (by
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
    simp [h, beq_iff_eq, hne]

theorem us_merkle_dispatch (j : Nat) (hj : j < N_MERKLE) (s : MachineState)
    (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 161))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 j) :
    ∃ st t,
      st ≤ 16 ∧
      Steps verifyImage s st st t ∧
      t.pc = (if merkleCarryP j = 0 then VF_US_BASE + BitVec.ofNat 64 (4 * 177)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 194)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (merkleS5 j) ∧
      RegsPreserved [.x5, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj41 : j < 41 := hj
  have hst4 := symRun_reloc usSymMChk4 usIndepMChk4 (usSub 161 3 usBlkMChk4 rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymMChk4.res, Oblig.all])
  set s1 := usSymMChk4.res.st.toState s (usSymMChk4.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 161)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMChk4 s _
  by_cases h4 : j = 4
  · subst h4
    refine ⟨_, s1, by simp [usSymMChk4.res], hst4, ?_, ?_, hreg1, hmem1⟩
    · rw [hs1, SymState.toState_pc]; simp only [usSymMChk4.res, E.eval, CmpOp.eval, h18, merkleCarryP]; decide
    · rw [hs1, SymState.toState_getReg]; simp [usSymMChk4.res, RegFile.get, E.eval, merkleS5]
  · have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 164) := by
      have heq := bv_beq_ofNat_const j 4 (by omega) (by decide)
      rw [hs1, SymState.toState_pc]; simp only [usSymMChk4.res, E.eval, CmpOp.eval, h18, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, heq, decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]; decide
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg1 .x18 (by decide), h18]
    have hst14 := symRun_reloc usSymMChk14 usIndepMChk14 (usSub 164 3 usBlkMChk14 rfl (by decide)) s1 hs1_pc
      (by simp [Result.obligs, usSymMChk14.res, Oblig.all])
    set s2 := usSymMChk14.res.st.toState s1 (usSymMChk14.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 164)) - 0x1000#64)) with hs2
    have hreg2 : RegsPreserved [.x5, .x21] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilMChk14 s1 _
    by_cases h14 : j = 14
    · subst h14
      refine ⟨_, s2, by simp [usSymMChk4.res, usSymMChk14.res], hst4.trans hst14, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem1 a)⟩
      · rw [hs2, SymState.toState_pc]; simp only [usSymMChk14.res, E.eval, CmpOp.eval, hs1_18, merkleCarryP]; decide
      · rw [hs2, SymState.toState_getReg]; simp [usSymMChk14.res, RegFile.get, E.eval, merkleS5]
    · have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) := by
        have heq := bv_beq_ofNat_const j 14 (by omega) (by decide)
        rw [hs2, SymState.toState_pc]; simp only [usSymMChk14.res, E.eval, CmpOp.eval, hs1_18, show (14#64 : Word) = BitVec.ofNat 64 14 from rfl, heq, decide_eq_false h14, Bool.false_eq_true, ↓reduceIte]; decide
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg2 .x18 (by decide), hs1_18]
      have hst24 := symRun_reloc usSymMChk24 usIndepMChk24 (usSub 167 3 usBlkMChk24 rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, usSymMChk24.res, Oblig.all])
      set s3 := usSymMChk24.res.st.toState s2 (usSymMChk24.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 167)) - 0x1000#64)) with hs3
      have hreg3 : RegsPreserved [.x5, .x21] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMChk24 s2 _
      by_cases h24 : j = 24
      · subst h24
        refine ⟨_, s3, by simp [usSymMChk4.res, usSymMChk14.res, usSymMChk24.res], (hst4.trans hst14).trans hst24, ?_, ?_,
          (hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h) (fun _ h => h),
          fun a => ((hmem3 a).trans (hmem2 a)).trans (hmem1 a)⟩
        · rw [hs3, SymState.toState_pc]; simp only [usSymMChk24.res, E.eval, CmpOp.eval, hs2_18, merkleCarryP]; decide
        · rw [hs3, SymState.toState_getReg]; simp [usSymMChk24.res, RegFile.get, E.eval, merkleS5]
      · have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 170) := by
          have heq := bv_beq_ofNat_const j 24 (by omega) (by decide)
          rw [hs3, SymState.toState_pc]; simp only [usSymMChk24.res, E.eval, CmpOp.eval, hs2_18, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, heq, decide_eq_false h24, Bool.false_eq_true, ↓reduceIte]; decide
        have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg3 .x18 (by decide), hs2_18]
        have hst33 := symRun_reloc usSymMChk33 usIndepMChk33 (usSub 170 3 usBlkMChk33 rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, usSymMChk33.res, Oblig.all])
        set s4 := usSymMChk33.res.st.toState s3 (usSymMChk33.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with hs4
        have hreg4 : RegsPreserved [.x5, .x21] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMChk33 s3 _
        by_cases h33 : j = 33
        · subst h33
          refine ⟨_, s4, by simp [usSymMChk4.res, usSymMChk14.res, usSymMChk24.res, usSymMChk33.res],
            ((hst4.trans hst14).trans hst24).trans hst33, ?_, ?_,
            ((hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (fun _ h => h),
            fun a => (((hmem4 a).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
          · rw [hs4, SymState.toState_pc]; simp only [usSymMChk33.res, E.eval, CmpOp.eval, hs3_18, merkleCarryP]; decide
          · rw [hs4, SymState.toState_getReg]; simp [usSymMChk33.res, RegFile.get, E.eval, merkleS5]
        · have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 173) := by
            have heq := bv_beq_ofNat_const j 33 (by omega) (by decide)
            rw [hs4, SymState.toState_pc]; simp only [usSymMChk33.res, E.eval, CmpOp.eval, hs3_18, show (33#64 : Word) = BitVec.ofNat 64 33 from rfl, heq, decide_eq_false h33, Bool.false_eq_true, ↓reduceIte]; decide
          have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 j := by rw [hreg4 .x18 (by decide), hs3_18]
          have hst40 := symRun_reloc usSymMChk40 usIndepMChk40 (usSub 173 3 usBlkMChk40 rfl (by decide)) s4 hs4_pc
            (by simp [Result.obligs, usSymMChk40.res, Oblig.all])
          set s5 := usSymMChk40.res.st.toState s4 (usSymMChk40.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 173)) - 0x1000#64)) with hs5
          have hreg5 : RegsPreserved [.x5, .x21] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMChk40 s4 _
          by_cases h40 : j = 40
          · subst h40
            refine ⟨_, s5, by simp [usSymMChk4.res, usSymMChk14.res, usSymMChk24.res, usSymMChk33.res, usSymMChk40.res],
              (((hst4.trans hst14).trans hst24).trans hst33).trans hst40, ?_, ?_,
              (((hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (fun _ h => h)).trans hreg5 (fun _ h => h) (fun _ h => h),
              fun a => ((((hmem5 a).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
            · rw [hs5, SymState.toState_pc]; simp only [usSymMChk40.res, E.eval, CmpOp.eval, hs4_18, merkleCarryP]; decide
            · rw [hs5, SymState.toState_getReg]; simp [usSymMChk40.res, RegFile.get, E.eval, merkleS5]
          · have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 176) := by
              have heq := bv_beq_ofNat_const j 40 (by omega) (by decide)
              rw [hs5, SymState.toState_pc]; simp only [usSymMChk40.res, E.eval, CmpOp.eval, hs4_18, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, heq, decide_eq_false h40, Bool.false_eq_true, ↓reduceIte]; decide
            have hstNC := symRun_reloc usSymMNoCarry usIndepMNoCarry (usSub 176 1 usBlkMNoCarry rfl (by decide)) s5 hs5_pc
              (by simp [Result.obligs, usSymMNoCarry.res, Oblig.all])
            set s6 := usSymMNoCarry.res.st.toState s5 (usSymMNoCarry.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 176)) - 0x1000#64)) with hs6
            have hreg6 : RegsPreserved [.x21] s5 s6 := SymState.regsPreserved (by decide) s5 _
            have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilMNoCarry s5 _
            have hcp0 : merkleCarryP j = 0 := by unfold merkleCarryP; simp [h4, h14, h24, h33, h40]
            refine ⟨_, s6, by simp [usSymMChk4.res, usSymMChk14.res, usSymMChk24.res, usSymMChk33.res, usSymMChk40.res, usSymMNoCarry.res],
              ((((hst4.trans hst14).trans hst24).trans hst33).trans hst40).trans hstNC, ?_, ?_,
              ((((hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (fun _ h => h)).trans hreg5 (fun _ h => h) (fun _ h => h)).trans hreg6 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr),
              fun a => (((((hmem6 a).trans (hmem5 a)).trans (hmem4 a)).trans (hmem3 a)).trans (hmem2 a)).trans (hmem1 a)⟩
            · rw [hcp0, if_pos rfl, hs6, SymState.toState_pc]; simp only [usSymMNoCarry.res, E.eval]; decide
            · have hs50 : merkleS5 j = 0 := by unfold merkleS5; simp [h4, h14, h24, h33, h40]
              rw [hs50, hs6, SymState.toState_getReg]; simp [usSymMNoCarry.res, RegFile.get, E.eval]

theorem decodeMerkleNode_uncarried (raw : Bytes SIG_BYTES) (allMid : BitVec 778)
    (hallMid : allMid = usAllMid raw)
    (j : Fin N_MERKLE) (hcp : merkleCarryP j.val = 0) :
    (sigMerkleNode (decodeSig raw) j).1 = raw.extractLsb' (8 * merkleByteOff j.val) 64 ∧
    (sigMerkleNode (decodeSig raw) j).2.1 =
      allMid.extractLsb' (merkleBitOff j.val) 10 ++ raw.extractLsb' (8 * (merkleByteOff j.val + 8)) 48 := by
  have hj := j.isLt; unfold N_MERKLE at hj
  have hneq : j.val ≠ 4 ∧ j.val ≠ 14 ∧ j.val ≠ 24 ∧ j.val ≠ 33 := by
    unfold merkleCarryP at hcp; split_ifs at hcp <;> omega
  have hne40 : j.val ≠ 40 := by
    unfold merkleCarryP at hcp; split_ifs at hcp <;> omega
  have hsm : sigMerkleNode (decodeSig raw) j =
      decodeMerkleNode (raw.extractLsb' 16320 4512) (allMid.extractLsb' 408 370) (usQd raw)
        (fun k => ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + k.val)) % 35, Nat.mod_lt _ (by decide)⟩) j := by
    rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, hallMid]
  rw [hsm]; unfold decodeMerkleNode merkleByteOff merkleBitOff
  set bOff := if j.val ≤ 4 then 2040 + 14 * j.val else if j.val ≤ 14 then 2108 + 14 * (j.val - 5) else if j.val ≤ 24 then 2246 + 14 * (j.val - 15) else if j.val ≤ 33 then 2384 + 14 * (j.val - 25) else if j.val ≤ 40 then 2508 + 14 * (j.val - 34) else 2604
  set mOff := if j.val ≤ 4 then 408 + 10 * j.val else if j.val ≤ 14 then 448 + 10 * (j.val - 5) else if j.val ≤ 24 then 538 + 10 * (j.val - 15) else if j.val ≤ 33 then 628 + 10 * (j.val - 25) else if j.val ≤ 40 then 708 + 10 * (j.val - 34) else 778
  have hmk : ∀ (loBase midBase : Nat),
      loBase + 112 ≤ 4512 → midBase + 10 ≤ 370 →
      16320 + loBase = 8 * bOff → 408 + midBase = mOff →
      (mkNodeM ((raw.extractLsb' 16320 4512).extractLsb' loBase 112)
               ((allMid.extractLsb' 408 370).extractLsb' midBase 10)
               ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩).1 =
        raw.extractLsb' (8 * bOff) 64 ∧
      (mkNodeM ((raw.extractLsb' 16320 4512).extractLsb' loBase 112)
               ((allMid.extractLsb' 408 370).extractLsb' midBase 10)
               ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩).2.1 =
        allMid.extractLsb' mOff 10 ++ raw.extractLsb' (8 * (bOff + 8)) 48 := by
    intro loBase midBase hlo hmid hloEq hmidEq
    unfold mkNodeM; dsimp only
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show b < 112 by omega, show loBase + b < 4512 by omega,
        show 16320 + (loBase + b) = 8 * bOff + b by omega]
    · have hmEq : (allMid.extractLsb' 408 370).extractLsb' midBase 10 = allMid.extractLsb' mOff 10 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show midBase + b < 370 by omega,
          show 408 + (midBase + b) = mOff + b by omega]
      have hlEq : ((raw.extractLsb' 16320 4512).extractLsb' loBase 112).extractLsb' 64 48 = raw.extractLsb' (8 * (bOff + 8)) 48 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 112 by omega, show loBase + (64 + b) < 4512 by omega,
          show 16320 + (loBase + (64 + b)) = 8 * (bOff + 8) + b by omega]
      rw [hmEq, hlEq]
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  by_cases h0 : j.val < 4
  · simp only [h0, ↓reduceDIte]
    rw [hnest _ 0 448 _ 112 (by omega), hnest _ 0 40 _ 10 (by omega), Nat.zero_add, Nat.zero_add]
    exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
  · by_cases h2 : j.val < 14
    · simp only [h0, hneq.1, h2, ↓reduceDIte]
      rw [hnest _ 544 1008 _ 112 (by omega), hnest _ 40 90 _ 10 (by omega)]
      exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
    · by_cases h4 : j.val < 24
      · simp only [h0, hneq.1, h2, hneq.2.1, h4, ↓reduceDIte]
        rw [hnest _ 1648 1008 _ 112 (by omega), hnest _ 130 90 _ 10 (by omega)]
        exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
      · by_cases h6 : j.val < 33
        · simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, ↓reduceDIte]
          rw [hnest _ 2752 896 _ 112 (by omega), hnest _ 220 80 _ 10 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)
        · have h8 : j.val < 40 := by omega
          simp only [h0, hneq.1, h2, hneq.2.1, h4, hneq.2.2.1, h6, hneq.2.2.2, h8, ↓reduceDIte]
          rw [hnest _ 3744 672 _ 112 (by omega), hnest _ 300 60 _ 10 (by omega)]
          exact hmk _ _ (by omega) (by omega) (by dsimp only [bOff]; split_ifs <;> omega) (by dsimp only [mOff]; split_ifs <;> omega)

theorem decodeMerkleNode_gate (raw : Bytes SIG_BYTES) (allMid : BitVec 778)
    (hallMid : allMid = usAllMid raw) (j : Fin N_MERKLE) (hj : j.val = 40) :
    sigMerkleNode (decodeSig raw) j =
      mkCarriedNodeM 16 (raw.extractLsb' (8 * merkleByteOff j.val) 96) (allMid.extractLsb' (merkleBitOff j.val) 10)
        ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩ := by
  have hj' : j = ⟨40, by decide⟩ := Fin.ext hj
  subst hj'
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes, hallMid]
  unfold decodeMerkleNode merkleByteOff merkleBitOff
  simp only [show ¬ (40 < 4) by decide, show ¬ (40 = 4) by decide, show ¬ (40 < 14) by decide,
    show ¬ (40 = 14) by decide, show ¬ (40 < 24) by decide, show ¬ (40 = 24) by decide,
    show ¬ (40 < 33) by decide, show ¬ (40 = 33) by decide, show ¬ (40 < 40) by decide,
    ↓reduceDIte, ↓reduceIte]
  rw [hnest _ 16320 4512 4416 96 (by decide), hnest _ 408 370 360 10 (by decide)]; rfl

theorem decodeMerkleNode_label (raw : Bytes SIG_BYTES) (j : Fin N_MERKLE)
    (hj : j.val = 4 ∨ j.val = 14 ∨ j.val = 24 ∨ j.val = 33) :
    sigMerkleNode (decodeSig raw) j =
      mkLabelNodeM (labOf j.val) (raw.extractLsb' (8 * merkleByteOff j.val) 96) (usQd raw (labOf j.val))
        ⟨((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS / 35 ^ (N_CHAIN + j.val)) % 35, Nat.mod_lt _ (by decide)⟩ := by
  have hnest : ∀ {n : Nat} (v : BitVec n) (a b c d : Nat),
      c + d ≤ b → (v.extractLsb' a b).extractLsb' c d = v.extractLsb' (a + c) d := fun v a b c d h => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show c + i < b by omega, Nat.add_assoc]
  rw [decodeSig_eq_sigFromNodes raw, sigMerkleNode_sigFromNodes]
  rcases hj with h4 | h14 | h24 | h33
  · have hj : j = ⟨4, by decide⟩ := Fin.ext h4; subst hj
    unfold decodeMerkleNode merkleByteOff labOf
    simp only [show ¬ (4 < 4) by decide, ↓reduceDIte, ↓reduceIte]
    rw [hnest _ 16320 4512 448 96 (by decide)]; rfl
  · have hj : j = ⟨14, by decide⟩ := Fin.ext h14; subst hj
    unfold decodeMerkleNode merkleByteOff labOf
    simp only [show ¬ (14 < 4) by decide, show ¬ (14 = 4) by decide, show ¬ (14 < 14) by decide,
      ↓reduceDIte, ↓reduceIte]
    rw [hnest _ 16320 4512 1552 96 (by decide)]; rfl
  · have hj : j = ⟨24, by decide⟩ := Fin.ext h24; subst hj
    unfold decodeMerkleNode merkleByteOff labOf
    simp only [show ¬ (24 < 4) by decide, show ¬ (24 = 4) by decide, show ¬ (24 < 14) by decide,
      show ¬ (24 = 14) by decide, show ¬ (24 < 24) by decide, ↓reduceDIte, ↓reduceIte]
    rw [hnest _ 16320 4512 2656 96 (by decide)]; rfl
  · have hj : j = ⟨33, by decide⟩ := Fin.ext h33; subst hj
    unfold decodeMerkleNode merkleByteOff labOf
    simp only [show ¬ (33 < 4) by decide, show ¬ (33 = 4) by decide, show ¬ (33 < 14) by decide,
      show ¬ (33 = 14) by decide, show ¬ (33 < 24) by decide, show ¬ (33 = 24) by decide,
      show ¬ (33 < 33) by decide, ↓reduceDIte, ↓reduceIte]
    rw [hnest _ 16320 4512 3648 96 (by decide)]; rfl

/-- The label-slot node words built by `us43_carried`: `w0 = lo64 << 26 + q T`, `w1 = lo64 >> 38 | hi32 << 26`. -/
theorem label_node_lo (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) :
    ((lo96.extractLsb' 0 64) <<< 26) + BitVec.ofNat 64 (qd * htT l) = (mkLabelNodeM l lo96 qd q).1 := by
  unfold mkLabelNodeM carrySplice; dsimp only
  rw [carried_shift_lo_eq 26 (by decide) (by decide) lo96 0#0 q]

theorem label_node_hi (l : Fin 4) (lo96 : BitVec 96) (qd : Nat) (q : Fin 35) :
    ((lo96.extractLsb' 0 64) >>> 38 ||| (BitVec.ofNat 64 (lo96.extractLsb' 64 32).toNat <<< 26)) =
      (mkLabelNodeM l lo96 qd q).2.1.zeroExtend 64 := by
  unfold mkLabelNodeM carrySplice; dsimp only
  have h := carried_shift_hi_eq 26 (by decide) (by decide) lo96 0#0 q
  simp only at h
  rw [← h]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
