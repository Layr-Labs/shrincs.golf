import ShrincsGolfCandidate.F5_2871.Machine.PackSigNodes
import ShrincsGolfCandidate.F5_2871.Machine.PackSigTail43

/-!
# F5_2871 `pack_sig` Phase 2 & Full Specification (`PackSigProof.lean`; S 2843)

Proves `SG_CODE_pack_sig[98..229]` and the full `packSig_spec` / `packSig_fail` theorems:
- `ps_mid_copy` (`[98..109]`): copies 96 bytes (`midLo`) from `ADDR_MIDBUF` to `LAYOUT_SIG + 2604`.
- `[110..116]`: loads `remMid` (10 bits) from `ADDR_MIDBUF[96..98]`; `[117]` calls `ps43_tail`
  (`PackSigTail43`), which writes the mid number `tailMidNat r01 r23 j top` into `ADDR_TAIL` (or fails to
  `0x1100` when the counters are not `JointOK`); `[118]` jumps to `[174]`.
- `ps_q3_pack` + `ps_q6_grp` (`[174..206]`): folds all 177 base-35 digits into `ADDR_TAIL` via
  `muladd_u32(35^3)` and 29 rounds of `muladd_u32(35^6)` (`TailLimbsHold t tailNat`).
- `ps_tail_store` (`[207..220]`) + epilogue (`[221..229]`): stores the 36 tail limbs as 144 bytes at
  `LAYOUT_SIG + 2700`: the 143 bytes of `tail1144` (signature bytes `2700..2842`) and one byte just past the
  signature (inside the `(80, 2952)` frame); restores callee-saved registers, and returns.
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

/-! ### The tail number (as `Wire.encodeSig` builds it) -/

def sigTop (s : Sig) : BitVec TOP_BITS :=
  ((((BitVec.ofNat 18 (s.ht ⟨3, by decide⟩).ctr.toNat ++ BitVec.ofNat 18 (s.ht ⟨2, by decide⟩).ctr.toNat) ++
    BitVec.ofNat 18 (s.ht ⟨1, by decide⟩).ctr.toNat) ++ BitVec.ofNat 18 (s.ht ⟨0, by decide⟩).ctr.toNat) ++ s.salt) ++
    (sigAllMid s).extractLsb' 768 10

def sigJ (s : Sig) : Nat :=
  JointCode.jointRank (JointCode.jointK (s.ht ⟨0, by decide⟩).ctr.toNat (s.ht ⟨1, by decide⟩).ctr.toNat
    (s.ht ⟨2, by decide⟩).ctr.toNat (s.ht ⟨3, by decide⟩).ctr.toNat)

def sigR01 (s : Sig) : Nat :=
  labelDigit ⟨0, by decide⟩ (sigMerkleNode s ⟨4, by decide⟩) + 1275 * labelDigit ⟨1, by decide⟩ (sigMerkleNode s ⟨14, by decide⟩)

def sigR23 (s : Sig) : Nat :=
  labelDigit ⟨2, by decide⟩ (sigMerkleNode s ⟨24, by decide⟩) + 1273 * labelDigit ⟨3, by decide⟩ (sigMerkleNode s ⟨33, by decide⟩)

def sigMidNat (s : Sig) : Nat := tailMidNat (sigR01 s) (sigR23 s) (sigJ s) (sigTop s).toNat

def sigTailNat (s : Sig) : Nat :=
  pack5Nat N_QUINTS (sigQuint s) + 35 ^ N_QUINTS * sigMidNat s

def sigTailPrefix (s : Sig) (k : Nat) : Nat :=
  sigMidNat s * 35 ^ (N_QUINTS - k) +
    ∑ m : Fin (N_QUINTS - k), (sigQuint s ⟨k + m.val, by omega⟩).val * 35 ^ m.val

theorem sigTailPrefix_zero (s : Sig) : sigTailPrefix s 0 = sigTailNat s := by
  unfold sigTailPrefix sigTailNat pack5Nat
  simp only [Nat.sub_zero, Nat.zero_add, Fin.eta]
  ring

private def sigQuintNat (s : Sig) (k : Nat) : Nat :=
  if h : k < N_QUINTS then (sigQuint s ⟨k, h⟩).val else 0

private theorem sigTailPrefix_step (s : Sig) (k len : Nat) (hkl : k + len ≤ N_QUINTS) :
    sigTailPrefix s (k + len) * 35 ^ len +
      (∑ m : Fin len, (sigQuint s ⟨k + m.val, by omega⟩).val * 35 ^ m.val) =
      sigTailPrefix s k := by
  unfold sigTailPrefix
  rw [Nat.add_mul, mul_assoc, ← pow_add, show N_QUINTS - (k + len) + len = N_QUINTS - k by omega,
    Finset.sum_mul, add_assoc]
  congr 1
  have hfn : ∀ (a n : Nat) (han : a + n ≤ N_QUINTS),
      (∑ m : Fin n, (sigQuint s ⟨a + m.val, by omega⟩).val * 35 ^ m.val) =
      ∑ x ∈ Finset.range n, sigQuintNat s (a + x) * 35 ^ x := fun a n han => by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sigQuintNat s (a + x) * 35 ^ x)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sigQuintNat, show a + m.val < N_QUINTS by omega, ↓reduceDIte]
  rw [hfn k (N_QUINTS - k) (by omega), hfn k len hkl]
  have h2 : (∑ m : Fin (N_QUINTS - (k + len)), (sigQuint s ⟨k + len + m.val, by omega⟩).val * 35 ^ m.val * 35 ^ len) =
      ∑ x ∈ Finset.range (N_QUINTS - (k + len)), sigQuintNat s (k + (len + x)) * 35 ^ (len + x) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sigQuintNat s (k + (len + x)) * 35 ^ (len + x))]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sigQuintNat, show k + len + m.val < N_QUINTS by omega, ↓reduceDIte,
      show k + (len + m.val) = k + len + m.val by omega, mul_assoc, ← pow_add, Nat.add_comm m.val len]
  rw [h2, show N_QUINTS - k = len + (N_QUINTS - (k + len)) by omega, Finset.sum_range_add, add_comm]

private theorem sigTailPrefix_174 (s : Sig) :
    sigMidNat s * 35 ^ 3 +
      (∑ m : Fin 3, (sigQuint s ⟨174 + m.val, by unfold N_QUINTS; omega⟩).val * 35 ^ m.val) =
      sigTailPrefix s 174 := rfl

private theorem encodeSig_mid_byte (s : Sig) (k : Nat) (hk : k < 96) :
    ((sigAllMid s).zeroExtend 1024).extractLsb' (8 * k) 8 =
      (encodeSig s).extractLsb' (8 * (2604 + k)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, show 8 * k + b < 1024 by omega]
  unfold encodeSig
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16320 from rfl,
    show ¬ (8 * (2604 + k) + b < 16320) by omega,
    show ¬ (8 * (2604 + k) + b - 16320 < 4512) by omega,
    show 8 * (2604 + k) + b - 16320 - 4512 < 768 by omega, ↓reduceIte,
    BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
  rw [show 8 * (2604 + k) + b - 16320 - 4512 = 8 * k + b by omega]
  unfold sigAllMid; rw [BitVec.getLsbD_append]

private theorem encodeSig_tail_byte (s : Sig) (i b : Nat) (hb : b < 4) (hib : 4 * i + b < 143) :
    (BitVec.ofNat 64 ((sigTailNat s / 2 ^ (32 * i)) % 2 ^ 32)).extractLsb' (8 * b) 8 =
      (encodeSig s).extractLsb' (8 * (2700 + 4 * i + b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
    show 8 * b + bit < 64 by omega]
  unfold encodeSig
  simp only [BitVec.getLsbD_append, show 120 * N_CHAIN = 16320 from rfl,
    show ¬ (8 * (2700 + 4 * i + b) + bit < 16320) by omega,
    show ¬ (8 * (2700 + 4 * i + b) + bit - 16320 < 4512) by omega,
    show ¬ (8 * (2700 + 4 * i + b) + bit - 16320 - 4512 < 768) by omega, ↓reduceIte,
    BitVec.getLsbD_ofNat, show 8 * (2700 + 4 * i + b) + bit - 16320 - 4512 - 768 < 1144 by omega,
    decide_true, Bool.true_and]
  have hbitEq : 8 * (2700 + 4 * i + b) + bit - 16320 - 4512 - 768 = 32 * i + (8 * b + bit) := by omega
  rw [hbitEq]
  change ((sigTailNat s / 2 ^ (32 * i)) % 2 ^ 32).testBit (8 * b + bit) = (sigTailNat s).testBit (32 * i + (8 * b + bit))
  rw [Nat.testBit_mod_two_pow, decide_eq_true (show 8 * b + bit < 32 by omega), Bool.true_and,
    Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

/-- Byte `k` of the 36 stored tail limbs (byte `k % 4` of limb `k / 4`), as `ps_tail_store` writes it at
`LAYOUT_SIG + 2700 + k`. -/
private def tailByte (s : Sig) (k : Nat) : BitVec 8 :=
  (BitVec.ofNat 64 ((sigTailNat s / 2 ^ (32 * (k / 4))) % 2 ^ 32)).extractLsb' (8 * (k % 4)) 8

/-- The first 143 stored tail bytes are the signature bytes `2700..2842`. -/
private theorem tailByte_eq (s : Sig) (k : Nat) (hk : k < 143) :
    tailByte s k = (encodeSig s).extractLsb' (8 * (2700 + k)) 8 := by
  unfold tailByte
  rw [encodeSig_tail_byte s (k / 4) (k % 4) (Nat.mod_lt _ (by decide)) (by omega),
    show 2700 + 4 * (k / 4) + k % 4 = 2700 + k by omega]

private theorem bv_getLsbD_ge {W : Nat} (x : BitVec W) (i : Nat) (hi : W ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))]
  rfl

private theorem remMid_bytes_eq (s : Sig) :
    let b0 : Word := (((sigAllMid s).zeroExtend 1024).extractLsb' (8 * 96) 8).zeroExtend 64
    let b1 : Word := (((sigAllMid s).zeroExtend 1024).extractLsb' (8 * 97) 8).zeroExtend 64
    let b2 : Word := (((sigAllMid s).zeroExtend 1024).extractLsb' (8 * 98) 8).zeroExtend 64
    (b0 ||| (b1 <<< 8)) ||| (b2 <<< 16) = ((sigAllMid s).extractLsb' 768 10).zeroExtend 64 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  by_cases h8 : b < 8
  · simp [h8, show b < 10 by omega, show b < 16 by omega, show 8 * 96 + b < 1024 by omega,
      show 8 * 96 + b = 768 + b by omega, show 768 + b < 1024 by omega]
  · by_cases h16 : b < 16
    · by_cases h10 : b < 10
      · simp [h8, h16, h10, show b - 8 < 64 by omega, show b - 8 < 8 by omega,
          show 8 * 97 + (b - 8) < 1024 by omega, show 8 * 97 + (b - 8) = 768 + b by omega,
          show 768 + b < 1024 by omega]
      · simp [h8, h16, h10, show b - 8 < 64 by omega, show b - 8 < 8 by omega,
          show 8 * 97 + (b - 8) < 1024 by omega, show 8 * 97 + (b - 8) = 768 + b by omega,
          bv_getLsbD_ge (sigAllMid s) (768 + b) (by omega)]
    · by_cases h24 : b < 24
      · simp [h8, h16, show ¬ (b < 10) by omega, show ¬ (b - 8 < 8) by omega, show b - 16 < 64 by omega,
          show b - 16 < 8 by omega, show 8 * 98 + (b - 16) < 1024 by omega,
          bv_getLsbD_ge (sigAllMid s) (8 * 98 + (b - 16)) (by omega)]
      · simp [h8, h16, h24, show ¬ (b < 10) by omega, show ¬ (b - 8 < 8) by omega, show ¬ (b - 16 < 8) by omega]

/-! ### Symbolic Blocks for `SG_CODE_pack_sig[98..229]` -/

private def psBlkMCopyInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 98).take 6
private def psBlkMCp1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 104).take 1
private def psBlkMCp2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 106).take 1
private def psBlkMCp3 : List (BitVec 32) := (SG_CODE_pack_sig.drop 108).take 2
private def psBlkRem1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 112).take 2
private def psBlkRem2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 115).take 2
private def psBlkJ118 : List (BitVec 32) := (SG_CODE_pack_sig.drop 118).take 1
private def psBlkQ3Init : List (BitVec 32) := (SG_CODE_pack_sig.drop 174).take 6
private def psBlkQPack : List (BitVec 32) := (SG_CODE_pack_sig.drop 180).take 5
private def psBlkQ3Call : List (BitVec 32) := (SG_CODE_pack_sig.drop 185).take 2
private def psBlkQ6Outer : List (BitVec 32) := (SG_CODE_pack_sig.drop 188).take 1
private def psBlkQ6Setup : List (BitVec 32) := (SG_CODE_pack_sig.drop 189).take 8
private def psBlkQ6Call : List (BitVec 32) := (SG_CODE_pack_sig.drop 202).take 2
private def psBlkQ6Step : List (BitVec 32) := (SG_CODE_pack_sig.drop 205).take 2
private def psBlkTSInit : List (BitVec 32) := (SG_CODE_pack_sig.drop 207).take 6
private def psBlkTS1 : List (BitVec 32) := (SG_CODE_pack_sig.drop 213).take 3
private def psBlkTS2 : List (BitVec 32) := (SG_CODE_pack_sig.drop 217).take 4
private def psBlkEp : List (BitVec 32) := (SG_CODE_pack_sig.drop 221).take 8

shrincs_block psSymMCopyInit := symRun {} psBlkMCopyInit 0x1000#64 8
shrincs_block psSymMCp1 := symRun {} psBlkMCp1 0x1000#64 3
shrincs_block psSymMCp2 := symRun {} psBlkMCp2 0x1000#64 3
shrincs_block psSymMCp3 := symRun {} psBlkMCp3 0x1000#64 5
shrincs_block psSymRem1 := symRun {} psBlkRem1 0x1000#64 4
shrincs_block psSymRem2 := symRun {} psBlkRem2 0x1000#64 4
shrincs_block psSymJ118 := symRun {} psBlkJ118 0x1000#64 3
shrincs_block psSymQ3Init := symRun {} psBlkQ3Init 0x1000#64 8
shrincs_block psSymQPack := symRun {} psBlkQPack 0x1000#64 8
shrincs_block psSymQ3Call := symRun {} psBlkQ3Call 0x1000#64 5
shrincs_block psSymQ6Outer := symRun {} psBlkQ6Outer 0x1000#64 3
shrincs_block psSymQ6Setup := symRun {} psBlkQ6Setup 0x1000#64 12
shrincs_block psSymQ6Call := symRun {} psBlkQ6Call 0x1000#64 5
shrincs_block psSymQ6Step := symRun {} psBlkQ6Step 0x1000#64 5
shrincs_block psSymTSInit := symRun {} psBlkTSInit 0x1000#64 8
shrincs_block psSymTS1 := symRun {} psBlkTS1 0x1000#64 6
shrincs_block psSymTS2 := symRun {} psBlkTS2 0x1000#64 6
shrincs_block psSymEp := symRun {} psBlkEp 0x1000#64 12

private theorem psIndepMCopyInit : allPcIndep psBlkMCopyInit = true := by decide
private theorem psIndepMCp1 : allPcIndep psBlkMCp1 = true := by decide
private theorem psIndepMCp2 : allPcIndep psBlkMCp2 = true := by decide
private theorem psIndepMCp3 : allPcIndep psBlkMCp3 = true := by decide
private theorem psIndepRem1 : allPcIndep psBlkRem1 = true := by decide
private theorem psIndepRem2 : allPcIndep psBlkRem2 = true := by decide
private theorem psIndepJ118 : allPcIndep psBlkJ118 = true := by decide
private theorem psIndepQ3Init : allPcIndep psBlkQ3Init = true := by decide
private theorem psIndepQPack : allPcIndep psBlkQPack = true := by decide
private theorem psIndepQ3Call : allPcIndep psBlkQ3Call = true := by decide
private theorem psIndepQ6Outer : allPcIndep psBlkQ6Outer = true := by decide
private theorem psIndepQ6Setup : allPcIndep psBlkQ6Setup = true := by decide
private theorem psIndepQ6Call : allPcIndep psBlkQ6Call = true := by decide
private theorem psIndepQ6Step : allPcIndep psBlkQ6Step = true := by decide
private theorem psIndepTSInit : allPcIndep psBlkTSInit = true := by decide
private theorem psIndepTS1 : allPcIndep psBlkTS1 = true := by decide
private theorem psIndepTS2 : allPcIndep psBlkTS2 = true := by decide
private theorem psIndepEp : allPcIndep psBlkEp = true := by decide

private theorem psMemNilMCopyInit : psSymMCopyInit.res.st.mem = [] := rfl
private theorem psMemNilMCp1 : psSymMCp1.res.st.mem = [] := rfl
private theorem psMemNilMCp2 : psSymMCp2.res.st.mem = [] := rfl
private theorem psMemNilMCp3 : psSymMCp3.res.st.mem = [] := rfl
private theorem psMemNilRem1 : psSymRem1.res.st.mem = [] := rfl
private theorem psMemNilRem2 : psSymRem2.res.st.mem = [] := rfl
private theorem psMemNilJ118 : psSymJ118.res.st.mem = [] := rfl
private theorem psMemNilQ3Init : psSymQ3Init.res.st.mem = [] := rfl
private theorem psMemNilQPack : psSymQPack.res.st.mem = [] := rfl
private theorem psMemNilQ3Call : psSymQ3Call.res.st.mem = [] := rfl
private theorem psMemNilQ6Outer : psSymQ6Outer.res.st.mem = [] := rfl
private theorem psMemNilQ6Setup : psSymQ6Setup.res.st.mem = [] := rfl
private theorem psMemNilQ6Call : psSymQ6Call.res.st.mem = [] := rfl
private theorem psMemNilQ6Step : psSymQ6Step.res.st.mem = [] := rfl
private theorem psMemNilTSInit : psSymTSInit.res.st.mem = [] := rfl
private theorem psMemNilTS1 : psSymTS1.res.st.mem = [] := rfl
private theorem psMemNilTS2 : psSymTS2.res.st.mem = [] := rfl
private theorem psMemNilEp : psSymEp.res.st.mem = [] := rfl

private theorem getReg_setByte_eq (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem getByte_setPC_eq (s : MachineState) (p a : Word) :
    (s.setPC p).getByte a = s.getByte a := rfl

private theorem getByte_of_getMem {s t : MachineState} (h : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    s.getByte a = t.getByte a := by unfold MachineState.getByte; rw [h]

/-! ### `ps_mid_copy` (`[104..109]`) -/

private theorem ps_mid_copy_loop (sig : Sig) :
    ∀ (rem i : Nat) (_hi : i + rem = 96) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 104) →
      MidBufHolds s ((sigAllMid sig).zeroExtend 1024) →
      s.getReg .x5 = ADDR_MIDBUF →
      s.getReg .x6 = BitVec.ofNat 64 (80 + 2604) →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = BitVec.ofNat 64 96 →
      ∃ t,
        Steps signImage s (6 * rem) (6 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 110) ∧
        (∀ k, i ≤ k → k < 96 → t.getByte (BitVec.ofNat 64 (80 + 2604 + k)) = (encodeSig sig).extractLsb' (8 * (2604 + k)) 8) ∧
        (∀ a : Word, (a.toNat < 2684 + i ∨ 2780 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hmid h5 h6 h7 h28
    have hi_lt : i < 96 := by omega
    have hst1 := symRun_reloc psSymMCp1 psIndepMCp1 (psSub 104 1 psBlkMCp1 rfl (by decide)) s hpc
      (by simp [Result.obligs, psSymMCp1.res, Oblig.all])
    set s1 := psSymMCp1.res.st.toState s (psSymMCp1.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 104)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 105) := by rw [hs1, SymState.toState_pc]; simp only [psSymMCp1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilMCp1 s _
    have hs1_29 : s1.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs1, SymState.toState_getReg]; simp [psSymMCp1.res, RegFile.get, E.eval, BinOp.eval, h5, h7]
    have hfL : fetch signImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 105 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hvL : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstL := Steps.of_lbu hfL hvL
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 106) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    have hst2 := symRun_reloc psSymMCp2 psIndepMCp2 (psSub 106 1 psBlkMCp2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, psSymMCp2.res, Oblig.all])
    set s3 := psSymMCp2.res.st.toState s2 (psSymMCp2.res.pc.eval s2 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 106)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 107) := by rw [hs3, SymState.toState_pc]; simp only [psSymMCp2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemNilMCp2 s2 _
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (80 + 2604) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x6 (by decide), h6]
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (80 + 2604 + i) := by
      rw [hs3, SymState.toState_getReg]; simp only [psSymMCp2.res, RegFile.get, E.eval, BinOp.eval, hs2_6, hs2_7]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hs3_30 : s3.getReg .x30 = (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = s.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hmem1, hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      rw [hb, hmid i (by omega)]
    have hfS : fetch signImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 107 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hvS : accessValid (s3.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
    have hstS := Steps.of_sb hfS hvS
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 108) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    have hst3 := symRun_reloc psSymMCp3 psIndepMCp3 (psSub 108 2 psBlkMCp3 rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, psSymMCp3.res, Oblig.all])
    set s5 := psSymMCp3.res.st.toState s4 (psSymMCp3.res.pc.eval s4 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 108)) - 0x1000#64)) with hs5
    have hreg3 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmem3 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil psMemNilMCp3 s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte_eq, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte_eq, hreg2 .x7 (by decide), hs2_7]
    have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 96 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte_eq, hreg2 .x28 (by decide), hs2,
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_b : s5.getByte (BitVec.ofNat 64 (80 + 2604 + i)) = (encodeSig sig).extractLsb' (8 * (2604 + i)) 8 := by
      rw [getByte_of_getMem hmem3, hs4, getByte_setPC_eq,
        hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      rw [← encodeSig_mid_byte sig i hi_lt]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a : Word, a ≠ BitVec.ofNat 64 (80 + 2604 + i) → s5.getByte a = s.getByte a := fun a hne => by
      rw [getByte_of_getMem hmem3, hs4, getByte_setPC_eq,
        hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(80, 2952)] s s5 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hmem3, hs4, MachineState.getMem_setPC]
      have hne : a ≠ alignToDword (s3.getReg .x29 + signExtend12 0#12) := fun heq => by
        rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at heq
        have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this; omega
      rw [getMem_setByte_ne _ _ _ _ hne, hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 96) = decide (i + 1 < 96) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    have hst05 : Steps signImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hst3)
        (by simp [psSymMCp1.res, psSymMCp2.res, psSymMCp3.res]) (by simp [psSymMCp1.res, psSymMCp2.res, psSymMCp3.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 110) := by
        rw [hs5, SymState.toState_pc]; simp only [psSymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 96) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro k hk1 hk2; have hkeq : k = i := by omega
        subst hkeq; exact hs5_b
      · intro a ha; apply hs5_bne; intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    | succ m' =>
      have hs5_pc : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 104) := by
        rw [hs5, SymState.toState_pc]; simp only [psSymMCp3.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 96 by omega, decide_true, ↓reduceIte]; decide
      have hmid5 : MidBufHolds s5 ((sigAllMid sig).zeroExtend 1024) := fun k hk => by
        rw [hs5_bne _ (fun heq => by have := congrArg BitVec.toNat heq; simp [ADDR_MIDBUF, BitVec.toNat_add] at this; omega)]
        exact hmid k hk
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s5 hs5_pc hmid5
          (by rw [hreg05 .x5 (by decide), h5]) (by rw [hreg05 .x6 (by decide), h6])
          (by rw [hs5, SymState.toState_getReg]; simp only [psSymMCp3.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
          (by rw [hreg05 .x28 (by decide), h28])
      refine ⟨t, Steps.of_eq (hst05.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg05.trans hregT (fun _ h => h) (fun _ h => h), hmem05.trans hmemT⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htb k hgt hk2
        · have hkeq : k = i := by omega
          subst hkeq; rw [htbout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hs5_b
      · intro a ha; rw [htbout a (by omega)]
        exact hs5_bne a (fun heq => by have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)

/-! ### Shared Base-35 Digit Packing Loop (`ps_q3_pack` & `ps_q6_pack`) -/

private theorem ps_qpack_loop {base : Word} (hcode : CodeAt signImage base psBlkQPack)
    (sig : Sig) (loIdx : Nat) :
    ∀ (cnt : Nat) (_hpos : 0 < cnt) (hhi : loIdx + cnt ≤ N_NODES) (acc : Nat)
      (hacc : acc * 35 ^ cnt + 35 ^ cnt < 2 ^ 64) (s : MachineState),
      s.pc = base →
      SigInMem s sig →
      s.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + cnt - 1)) →
      s.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * loIdx) →
      s.getReg .x7 = 35#64 →
      s.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ t,
        Steps signImage s (5 * cnt) (8 * cnt) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 5) ∧
        t.getReg .x11 = BitVec.ofNat 64 (acc * 35 ^ cnt + ∑ m : Fin cnt, (sigQuint sig ⟨loIdx + m.val, by unfold N_NODES N_QUINTS at *; omega⟩).val * 35 ^ m.val) ∧
        RegsPreserved [.x5, .x11, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro cnt
  induction cnt with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hhi acc hacc s hpc hsig h5 h6 h7 h11
    have hidx_lt : loIdx + m < N_NODES := by omega
    have hidx177 : loIdx + m < 177 := hidx_lt
    have hq_mem : s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 16#64) =
        BitVec.ofNat 64 (sigQuint sig ⟨loIdx + m, by unfold N_NODES N_QUINTS at *; omega⟩).val := by
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m) + 16) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]; omega
      rw [ha]; unfold sigQuint
      by_cases hc : loIdx + m < N_CHAIN
      · rw [dif_pos hc]; exact (hsig.1 ⟨loIdx + m, hc⟩).2.2
      · rw [dif_neg hc]
        have hm := (hsig.2.1 ⟨loIdx + m - N_CHAIN, by unfold N_NODES N_CHAIN N_MERKLE at *; omega⟩).2.2
        unfold quint64 at hm
        have hadd : N_CHAIN + (loIdx + m - N_CHAIN) = loIdx + m := by omega
        simpa [hadd] using hm
    have hobl : psSymQPack.res.obligs s := by
      simp only [Result.obligs, psSymQPack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, show loIdx + (m + 1) - 1 = loIdx + m by omega]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc psSymQPack psIndepQPack hcode s hpc hobl
    set s1 := psSymQPack.res.st.toState s (psSymQPack.res.pc.eval s + (base - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x11, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilQPack s _
    set qv := (sigQuint sig ⟨loIdx + m, by unfold N_NODES N_QUINTS at *; omega⟩).val
    have hqv_lt : qv < 35 := (sigQuint sig _).isLt
    have hacc1_lt : (acc * 35 + qv) * 35 ^ m + 35 ^ m < 2 ^ 64 := by
      have h1 : (acc * 35 + qv) * 35 ^ m + 35 ^ m ≤ (acc * 35 + 35) * 35 ^ m := by
        have : acc * 35 + qv + 1 ≤ acc * 35 + 35 := by omega
        have := Nat.mul_le_mul_right (35 ^ m) this
        linarith
      have h2 : (acc * 35 + 35) * 35 ^ m = acc * 35 ^ (m + 1) + 35 ^ (m + 1) := by rw [pow_succ']; ring
      omega
    have h35m_pos : 0 < 35 ^ m := by positivity
    have hacc_lt : acc < 2 ^ 64 := by
      have : acc ≤ acc * 35 ^ (m + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have ha35_lt : acc * 35 + qv < 2 ^ 64 := by
      have : acc * 35 + qv ≤ (acc * 35 + qv) * 35 ^ m := Nat.le_mul_of_pos_right _ h35m_pos
      omega
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (acc * 35 + qv) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQPack.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h5, h7, h11,
        show loIdx + (m + 1) - 1 = loIdx + m by omega, hq_mem]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h35lt : (35 : Nat) < 2 ^ 64 := by norm_num
      have hacc35_lt : acc * 35 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt h35lt, Nat.mod_eq_of_lt (by omega : qv < 2 ^ 64),
        Nat.mod_eq_of_lt hacc35_lt, Nat.mod_eq_of_lt ha35_lt]
    have hnext_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64).toNat =
        ADDR_NARR.toNat + 32 * (loIdx + m) - 32 := by
      have hsub : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64 =
          ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) - 32#64 := by
        rw [show (0xffffffffffffffe0#64 : Word) = -32#64 from rfl, BitVec.sub_eq_add_neg]
      rw [hsub]
      have h1 : ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) = BitVec.ofNat 64 (ADDR_NARR.toNat + 32 * (loIdx + m)) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_NARR, BitVec.toNat_add]
      rw [h1, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
        bv_ofNat_sub (by simp [ADDR_NARR]; omega) (by simp [ADDR_NARR]; omega),
        bv_ofNat_toNat_of_lt (by simp [ADDR_NARR]; omega)]
    have hcmp : (!((ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + m)) + 0xffffffffffffffe0#64).ult
        (ADDR_NARR + BitVec.ofNat 64 (32 * loIdx)))) = decide (0 < m) := by
      rw [bv_uge_eq, hnext_toNat]
      have hlo : (ADDR_NARR + BitVec.ofNat 64 (32 * loIdx)).toNat = ADDR_NARR.toNat + 32 * loIdx := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hlo]; by_cases hm0 : 0 < m <;> (simp [hm0]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs1, SymState.toState_pc]; simp only [psSymQPack.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show loIdx + (0 + 1) - 1 = loIdx + 0 by omega, hcmp, show ¬ (0 < 0) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq base _ _ rfl
      refine ⟨s1, Steps.of_eq hst (by simp [psSymQPack.res]) (by simp [psSymQPack.res]), hs1_pc, ?_, hreg1, hmem1⟩
      rw [hs1_11]; apply congrArg (BitVec.ofNat 64); simp [qv]
    | succ m' =>
      have hs1_pc : s1.pc = base := by
        rw [hs1, SymState.toState_pc]; simp only [psSymQPack.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, show loIdx + (m' + 1 + 1) - 1 = loIdx + (m' + 1) by omega, hcmp,
          show 0 < m' + 1 by omega, decide_true, ↓reduceIte]
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hs1_5 : s1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (loIdx + (m' + 1) - 1)) := by
        rw [hs1, SymState.toState_getReg]; simp only [psSymQPack.res, RegFile.get, E.eval, BinOp.eval,
          h5, show loIdx + (m' + 1 + 1) - 1 = loIdx + (m' + 1) by omega]
        apply BitVec.eq_of_toNat_eq; rw [hnext_toNat]; simp [ADDR_NARR, BitVec.toNat_add]; omega
      have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmem1 a) (fun _ h => by cases h)
      obtain ⟨t, hstT, htpc, ht11, hregT, hmemT⟩ :=
        ih (by omega) (by omega) (acc * 35 + qv) hacc1_lt s1 hs1_pc hsig1 hs1_5
          (by rw [hreg1 .x6 (by decide), h6]) (by rw [hreg1 .x7 (by decide), h7]) hs1_11
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [psSymQPack.res]; omega) (by simp [psSymQPack.res]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem1 a)⟩
      rw [ht11]; apply congrArg (BitVec.ofNat 64)
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, qv]
      rw [show 35 ^ (m' + 1 + 1) = 35 * 35 ^ (m' + 1) by rw [pow_succ']]
      ring

/-! ### `ps_q6_grp` (`[189..206]`) -/

private theorem bv_succ_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_ofNat_not_slt_zero (n : Nat) (hn : n < 2 ^ 63) :
    (!((BitVec.ofNat 64 n).slt 0#64)) = true := by
  have hslt : (BitVec.ofNat 64 n).slt 0#64 = false := by
    rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
      bv_ofNat_toNat_of_lt (by omega), if_pos (by omega), show (0#64 : Word).toInt = 0 from rfl]
    omega
  rw [hslt]; rfl

private theorem ps_q6_grp_loop (sig : Sig) :
    ∀ (rem : Nat) (_hpos : 0 < rem) (_hle : rem ≤ 29) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 189) →
      SigInMem s sig →
      TailLimbsHold s (sigTailPrefix sig (6 * rem)) →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      ∃ t,
        Steps signImage s (373 * rem) (502 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 207) ∧
        TailLimbsHold t (sigTailNat sig) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s t := by
  intro rem
  induction rem with
  | zero => intro h0; omega
  | succ g ih =>
    intro _ hle s hpc hsig htail h8
    have hg28 : g ≤ 28 := by omega
    -- `[189..196]` setup
    have hstS := symRun_reloc psSymQ6Setup psIndepQ6Setup (psSub 189 8 psBlkQ6Setup rfl (by decide)) s hpc
      (by simp [Result.obligs, psSymQ6Setup.res, Oblig.all])
    set s1 := psSymQ6Setup.res.st.toState s (psSymQ6Setup.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 189)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 197) := by rw [hs1, SymState.toState_pc]; simp only [psSymQ6Setup.res, E.eval]; decide
    have hregS : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmemS : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilQ6Setup s _
    have h6g_eq : (BitVec.ofNat 64 g * 6#64) <<< 5 = BitVec.ofNat 64 (32 * (6 * g)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (6 * g)) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQ6Setup.res, RegFile.get, E.eval, BinOp.eval, h8, show g + 1 - 1 = g by omega,
        show (5#64 : Word).toNat % 64 = 5 from rfl, h6g_eq]
      rw [BitVec.add_comm]
    have hs1_5 : s1.getReg .x5 = ADDR_NARR + BitVec.ofNat 64 (32 * (6 * g + 6 - 1)) := by
      rw [hs1, SymState.toState_getReg]
      simp only [psSymQ6Setup.res, RegFile.get, E.eval, BinOp.eval, h8, show g + 1 - 1 = g by omega,
        show (5#64 : Word).toNat % 64 = 5 from rfl, h6g_eq]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- `[197..201]` `ps_q6_pack`
    have h35_6 : (35 ^ 6 : Nat) = 1838265625 := by norm_num
    have hcodeP : CodeAt signImage (SG_PS_BASE + BitVec.ofNat 64 (4 * 197)) psBlkQPack :=
      psSub 197 5 psBlkQPack rfl (by decide)
    have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmemS a) (fun _ h => by cases h)
    obtain ⟨s2, hstP, hs2_pc, hs2_11, hregP, hmemP⟩ :=
      ps_qpack_loop hcodeP sig (6 * g) 6 (by decide) (by unfold N_NODES; omega) 0 (by rw [h35_6]; norm_num) s1 hs1_pc hsig1 hs1_5 hs1_6
        (by rw [hs1, SymState.toState_getReg]; simp [psSymQ6Setup.res, RegFile.get, E.eval])
        (by rw [hs1, SymState.toState_getReg]; simp [psSymQ6Setup.res, RegFile.get, E.eval])
    have hs2_pc' : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 202) := by
      rw [hs2_pc, BitVec.add_assoc]; decide
    -- `[202..203]` + JAL `muladd_u32(35^6)`
    have hstC := symRun_reloc psSymQ6Call psIndepQ6Call (psSub 202 2 psBlkQ6Call rfl (by decide)) s2 hs2_pc'
      (by simp [Result.obligs, psSymQ6Call.res, Oblig.all])
    set s3 := psSymQ6Call.res.st.toState s2 (psSymQ6Call.res.pc.eval s2 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 204) := by rw [hs3, SymState.toState_pc]; simp only [psSymQ6Call.res, E.eval]; decide
    have hregC : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemC : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemNilQ6Call s2 _
    have hfj : fetch signImage s3 = some (.base (.JAL .x1 (-992#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 204 0xc21ff0ef#32 rfl s3 hs3_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-992#21)) with hs4
    set grpSum : Nat := ∑ m : Fin 6, (sigQuint sig ⟨6 * g + m.val, by unfold N_QUINTS; omega⟩).val * 35 ^ m.val
    have hgrp_lt : grpSum < 35 ^ 6 := pack5Nat_lt 6 (fun m => sigQuint sig ⟨6 * g + m.val, by unfold N_QUINTS; omega⟩)
    have htail4 : TailLimbsHold s4 (sigTailPrefix sig (6 * (g + 1))) := fun k => by
      rw [hs4, jal_getMem, hmemC, hmemP, hmemS]; exact htail k
    obtain ⟨s5, hstMA, hs5_pc, hs5_tail, hregMA, hmemMA⟩ :=
      muladdU32_spec codeAt_SG_muladd_u32 s4 (by change s3.pc + _ = _; rw [hs3_pc]; decide)
        (sigTailPrefix sig (6 * (g + 1))) (35 ^ 6) grpSum (by rw [h35_6]; norm_num) (by rw [h35_6]; norm_num) hgrp_lt
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg, h35_6]; simp [psSymQ6Call.res, RegFile.get, E.eval])
        (by rw [hs4, jal_getReg_ne _ _ _ (by decide), hregC .x11 (by decide), hs2_11]; simp [grpSum])
        htail4
    have hs5_pc' : s5.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 205) := by rw [hs5_pc, hs4, jal_getReg_x1, hs3_pc]; decide
    have hs5_tail' : TailLimbsHold s5 (sigTailPrefix sig (6 * g)) := by
      have heq := sigTailPrefix_step sig (6 * g) 6 (by unfold N_QUINTS; omega)
      have h6eq : 6 * (g + 1) = 6 * g + 6 := by omega
      rw [h6eq] at hs5_tail
      rw [← heq]
      exact hs5_tail
    -- `[205..206]` decrement `s0` + `bge s0, zero`
    have hstD := symRun_reloc psSymQ6Step psIndepQ6Step (psSub 205 2 psBlkQ6Step rfl (by decide)) s5 hs5_pc'
      (by simp [Result.obligs, psSymQ6Step.res, Oblig.all])
    set s6 := psSymQ6Step.res.st.toState s5 (psSymQ6Step.res.pc.eval s5 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 205)) - 0x1000#64)) with hs6
    have hregD : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemD : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil psMemNilQ6Step s5 _
    have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s s5 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregMA r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, jal_getReg_ne _ _ _ hr1,
        hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregP r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregS r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hreg06 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29, .x30] s s6 :=
      hreg05.trans hregD (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem06 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s s6 := fun a ha => by
      rw [hmemD, hmemMA a ha, hs4, jal_getMem, hmemC, hmemP, hmemS]
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by rw [hreg05 .x8 (by decide), h8]; simp
    have hst06 : Steps signImage s 373 502 s6 :=
      Steps.of_eq (((((hstS.trans hstP).trans hstC).trans hstJ).trans hstMA).trans hstD)
        (by simp [psSymQ6Setup.res, psSymQ6Call.res, psSymQ6Step.res])
        (by simp [psSymQ6Setup.res, psSymQ6Call.res, psSymQ6Step.res])
    have hs6_tail : TailLimbsHold s6 (sigTailPrefix sig (6 * g)) := fun k => by rw [hmemD]; exact hs5_tail' k
    cases g with
    | zero =>
      have hs6_pc : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 207) := by
        rw [hs6, SymState.toState_pc]; simp only [psSymQ6Step.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8]; decide
      refine ⟨s6, Steps.of_eq hst06 (by omega) (by omega), hs6_pc, by rw [Nat.mul_zero, sigTailPrefix_zero] at hs6_tail; exact hs6_tail, hreg06, hmem06⟩
    | succ g' =>
      have hge : (!((BitVec.ofNat 64 (g' + 1) + 0xffffffffffffffff#64).slt 0#64)) = true := by
        rw [bv_succ_add_neg1]
        exact bv_ofNat_not_slt_zero g' (Nat.lt_trans (by omega : g' < 29) (by decide))
      have hs6_pc : s6.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 189) := by
        rw [hs6, SymState.toState_pc]; simp only [psSymQ6Step.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8, hge, ↓reduceIte]; decide
      have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 g' := by
        rw [hs6, SymState.toState_getReg]; simp only [psSymQ6Step.res, RegFile.get, E.eval, BinOp.eval, hs5_8]
        exact bv_succ_add_neg1 g'
      have hsig6 : SigInMem s6 sig := SigInMem.of_memEqOutside hsig hmem06 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
      obtain ⟨t, hstT, htpc, httail, hregT, hmemT⟩ :=
        ih (by omega) (by omega) s6 hs6_pc hsig6 hs6_tail (by rw [show g' + 1 - 1 = g' by omega]; exact hs6_8)
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, httail,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), hmem06.trans hmemT⟩

/-! ### `ps_tail_store` (`[213..220]`) -/

private theorem ps_tail_store_loop (sig : Sig) :
    ∀ (rem i : Nat) (_hi : i + rem = 36) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 213) →
      TailLimbsHold s (sigTailNat sig) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2700 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 36#64 →
      ∃ t,
        Steps signImage s (30 * rem) (30 * rem) t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 221) ∧
        (∀ k, 4 * i ≤ k → k < 144 → t.getByte (BitVec.ofNat 64 (80 + 2700 + k)) = tailByte sig k) ∧
        (∀ a : Word, (a.toNat < 2780 + 4 * i ∨ 2924 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18] s t ∧
        MemEqOutside [(80, 2952)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc htail h8 h9 h18 h19
    have hi_lt : i < 36 := by omega
    have hobl1 : psSymTS1.res.obligs s := by
      simp only [Result.obligs, psSymTS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst1 := symRun_reloc psSymTS1 psIndepTS1 (psSub 213 3 psBlkTS1 rfl (by decide)) s hpc hobl1
    set s1 := psSymTS1.res.st.toState s (psSymTS1.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 213)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 216) := by rw [hs1, SymState.toState_pc]; simp only [psSymTS1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilTS1 s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-892#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_pack_sig 216 0xc85ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-892#21)) with hs2
    obtain ⟨s3, hstS, hs3_pc, hs3_b, hs3_bout, hs3_mout, hregS⟩ :=
      storeLeBytes_spec codeAt_SG_store_le_bytes s2 (by change s1.pc + _ = _; rw [hs1_pc]; decide)
        (BitVec.ofNat 64 (80 + 2700 + 4 * i)) (BitVec.ofNat 64 ((sigTailNat sig / 2 ^ (32 * i)) % 2 ^ 32))
        4 (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval, Addr.eval, h9, htail ⟨i, hi_lt⟩])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [psSymTS1.res, RegFile.get, E.eval])
    have hs3_pc' : s3.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 217) := by rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; decide
    have hst2 := symRun_reloc psSymTS2 psIndepTS2 (psSub 217 4 psBlkTS2 rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, psSymTS2.res, Oblig.all])
    set s4 := psSymTS2.res.st.toState s3 (psSymTS2.res.pc.eval s3 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 217)) - 0x1000#64)) with hs4
    have hreg2 : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmem2 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemNilTS2 s3 _
    have hreg03 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s3 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
        hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x18] s s4 :=
      hreg03.trans hreg2 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem04 : MemEqOutside [(80, 2952)] s s4 := fun a ha => by
      have h0 := ha (80, 2952) (by simp)
      rw [hmem2, hs3_mout a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        hs2, jal_getMem, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 36#64 = decide (i + 1 < 36) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]
    have hst04 : Steps signImage s 30 30 s4 :=
      Steps.of_eq (((hst1.trans hstJ).trans hstS).trans hst2)
        (by simp [psSymTS1.res, psSymTS2.res]) (by simp [psSymTS1.res, psSymTS2.res])
    have hs4_b : ∀ b < 4, s4.getByte (BitVec.ofNat 64 (80 + 2700 + (4 * i + b))) = tailByte sig (4 * i + b) := fun b hb => by
      have h1 : s4.getByte (BitVec.ofNat 64 (80 + 2700 + (4 * i + b))) = s3.getByte (BitVec.ofNat 64 (80 + 2700 + (4 * i + b))) := by
        unfold MachineState.getByte; rw [hmem2]
      have haddr : BitVec.ofNat 64 (80 + 2700 + (4 * i + b)) = BitVec.ofNat 64 (80 + 2700 + 4 * i) + BitVec.ofNat 64 b := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [h1, haddr, hs3_b b hb]
      unfold tailByte
      rw [show (4 * i + b) / 4 = i by omega, show (4 * i + b) % 4 = b by omega]
    have hs4_bout : ∀ a : Word, (a.toNat < 2780 + 4 * i ∨ 2780 + 4 * (i + 1) ≤ a.toNat) → s4.getByte a = s.getByte a := fun a ha => by
      have h1 : s4.getByte a = s3.getByte a := by unfold MachineState.getByte; rw [hmem2]
      rw [h1, hs3_bout a (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      unfold MachineState.getByte; rw [hs2, jal_getMem, hmem1]
    cases m with
    | zero =>
      have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 221) := by
        rw [hs4, SymState.toState_pc]; simp only [psSymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show ¬ (i + 1 < 36) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s4, Steps.of_eq hst04 (by omega) (by omega), hs4_pc, ?_, ?_, hreg04, hmem04⟩
      · intro k hk1 hk2; set b := k - 4 * i
        have hb : b < 4 := by omega
        have hkeq : 4 * i + b = k := by omega
        rw [← hkeq]; exact hs4_b b hb
      · intro a ha; exact hs4_bout a (by omega)
    | succ m' =>
      have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 213) := by
        rw [hs4, SymState.toState_pc]; simp only [psSymTS2.res, E.eval, BinOp.eval, CmpOp.eval,
          hreg03 .x18 (by decide), hreg03 .x19 (by decide), h18, h19, hcmp,
          show i + 1 < 36 by omega, decide_true, ↓reduceIte]; decide
      have htail4 : TailLimbsHold s4 (sigTailNat sig) := fun k => by
        rw [hmem04 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
        exact htail k
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc htail4
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x8 (by decide), h8]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x9 (by decide), h9]
              apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [psSymTS2.res, RegFile.get, E.eval, BinOp.eval, hreg03 .x18 (by decide), h18, bv_ofNat_add])
          (by rw [hreg04 .x19 (by decide), h19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), hmem04.trans hmemT⟩
      · intro k hk1 hk2
        by_cases hgt : 4 * (i + 1) ≤ k
        · exact htb k hgt hk2
        · set b := k - 4 * i
          have hb : b < 4 := by omega
          have hkeq : 4 * i + b = k := by omega
          rw [htbout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), ← hkeq]
          exact hs4_b b hb
      · intro a ha; rw [htbout a (by omega)]; exact hs4_bout a (by omega)

/-! ### Full `pack_sig` Specification (`packSig_spec`) -/

def packSigClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

/-! ### Numeric bridges to `ps43_tail_spec` -/

private theorem zext_eq_ofNat {w : Nat} (x : BitVec w) (hw : w ≤ 64) : x.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw))]
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw))]

private theorem saltLo_eq (x : BitVec 97) : saltLo x = BitVec.ofNat 64 (x.toNat % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  unfold saltLo
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]

private theorem saltHi_eq (x : BitVec 97) : saltHi x = BitVec.ofNat 64 (x.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  unfold saltHi
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem app_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem sigTop_toNat (sig : Sig) :
    (sigTop sig).toNat = ((sigAllMid sig).extractLsb' 768 10).toNat + 2 ^ 10 * sig.salt.toNat +
      2 ^ 107 * ((sig.ht 0).ctr.toNat % 2 ^ 18) + 2 ^ 125 * ((sig.ht 1).ctr.toNat % 2 ^ 18) +
      2 ^ 143 * ((sig.ht 2).ctr.toNat % 2 ^ 18) + 2 ^ 161 * ((sig.ht 3).ctr.toNat % 2 ^ 18) := by
  unfold sigTop
  simp only [app_toNat, BitVec.toNat_ofNat]
  have h1 : (sig.ht ⟨0, by decide⟩) = sig.ht 0 := rfl
  have h2 : (sig.ht ⟨1, by decide⟩) = sig.ht 1 := rfl
  have h3 : (sig.ht ⟨2, by decide⟩) = sig.ht 2 := rfl
  have h4 : (sig.ht ⟨3, by decide⟩) = sig.ht 3 := rfl
  rw [h1, h2, h3, h4]
  ring

private theorem psQ_lt (sig : Sig) :
    psQ sig 0 < 1275 ∧ psQ sig 1 < 1371 ∧ psQ sig 2 < 1273 ∧ psQ sig 3 < 1553 :=
  ⟨labelDigit_lt 0 (psLabNode sig 0), labelDigit_lt 1 (psLabNode sig 1), labelDigit_lt 2 (psLabNode sig 2),
    labelDigit_lt 3 (psLabNode sig 3)⟩

private theorem sigR01_eq (sig : Sig) : sigR01 sig = psQ sig 0 + 1275 * psQ sig 1 := rfl
private theorem sigR23_eq (sig : Sig) : sigR23 sig = psQ sig 2 + 1273 * psQ sig 3 := rfl

private theorem ctr_caps (sig : Sig) (hcap : ∀ l : Fin 4, (sig.ht l).ctr.toNat < htCtrCap l) :
    ∀ l : Fin 4, (sig.ht l).ctr.toNat < (if l.val = 3 then 2 ^ 22 else 2 ^ 23) := by
  intro l; have h := hcap l; fin_cases l <;> simpa [htCtrCap] using h

/-! ### `[0..116]`: phase 1, mid copy, `remMid` -/

private theorem ps_prefix (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig) (hro : RodataAt s) (hjt : F5d.JointAt s) :
    ∃ st cyc t,
      st ≤ 23600 ∧ cyc ≤ 23600 ∧ Steps signImage s st cyc t ∧
      t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 117) ∧
      t.getReg .x2 = PS_SP_FRAME ∧
      t.getReg .x5 = ((sigAllMid sig).extractLsb' 768 10).zeroExtend 64 ∧
      t.getMem PS_SP_FRAME = s.getReg .x1 ∧
      t.getMem (PS_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (PS_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (PS_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (PS_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (PS_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (PS_SP_FRAME + 48#64) = s.getReg .x21 ∧
      SigInMem t sig ∧
      (∀ k < 2700, t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8) ∧
      QTHolds t sig N_MERKLE ∧ F5d.JointAt t ∧
      RegsPreserved psPhase1Clob s t ∧
      MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128), (0x10e0, 0x1100),
        (PS_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  -- Phase 1 `[0..97]`
  obtain ⟨st1, cy1, s1, hst1_le, hcy1_le, hst1, hs1_pc, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32,
    hs1_sp40, hs1_sp48, hsig1, hmid1, hbytes1, hqt1, _hro1, hreg1, hmem1⟩ := ps_phase1_nodes sig s hpc hsp hsig hro
  -- `ps_mid_copy` `[98..109]`
  have hstMCI := symRun_reloc psSymMCopyInit psIndepMCopyInit (psSub 98 6 psBlkMCopyInit rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, psSymMCopyInit.res, Oblig.all])
  set s2 := psSymMCopyInit.res.st.toState s1 (psSymMCopyInit.res.pc.eval s1 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 98)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 104) := by rw [hs2, SymState.toState_pc]; simp only [psSymMCopyInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemMCI : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemNilMCopyInit s1 _
  obtain ⟨s3, hstMC, hs3_pc, hs3_midb, hs3_bout, hregMC, hmemMC⟩ :=
    ps_mid_copy_loop sig 96 0 (by decide) (by decide) s2 hs2_pc
      (fun k hk => by unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk)
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
      (by rw [hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval])
  have hs3_5 : s3.getReg .x5 = ADDR_MIDBUF := by
    rw [hregMC .x5 (by decide), hs2, SymState.toState_getReg]; simp [psSymMCopyInit.res, RegFile.get, E.eval, ADDR_MIDBUF]
  have hmid3 : MidBufHolds s3 ((sigAllMid sig).zeroExtend 1024) := fun k hk => by
    rw [hs3_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    unfold MachineState.getByte; rw [hmemMCI]; exact hmid1 k hk
  -- `[110..116]` 3-byte `remMid` load: `LBU x6, 96(x5); LBU x7, 97(x5); slli+or; LBU x7, 98(x5); slli+or`
  have hfRem0 : fetch signImage s3 = some (.base (.LBU .x6 .x5 96#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 110 0x0602c303#32 rfl s3 hs3_pc]; rfl
  have hvRem0 : accessValid (s3.getReg .x5 + signExtend12 96#12) 1 = true := by
    rw [hs3_5, show signExtend12 96#12 = 96#64 from rfl]; decide
  have hstRem0 := Steps.of_lbu hfRem0 hvRem0
  set s3a := (s3.setReg .x6 ((s3.getByte (s3.getReg .x5 + signExtend12 96#12)).zeroExtend 64)).setPC (s3.pc + 4#64) with hs3a
  have hs3a_pc : s3a.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 111) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
  have hs3a_5 : s3a.getReg .x5 = ADDR_MIDBUF := by rw [hs3a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_5]
  have hs3a_6 : s3a.getReg .x6 = (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 96) 8).zeroExtend 64 := by
    rw [hs3a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3_5,
      show signExtend12 96#12 = BitVec.ofNat 64 96 from rfl, hmid3 96 (by decide)]
  have hmem3a : ∀ a, s3a.getMem a = s3.getMem a := fun _ => rfl
  have hfRem1 : fetch signImage s3a = some (.base (.LBU .x7 .x5 97#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 111 0x0612c383#32 rfl s3a hs3a_pc]; rfl
  have hvRem1 : accessValid (s3a.getReg .x5 + signExtend12 97#12) 1 = true := by
    rw [hs3a_5, show signExtend12 97#12 = 97#64 from rfl]; decide
  have hstRem1 := Steps.of_lbu hfRem1 hvRem1
  set s3b := (s3a.setReg .x7 ((s3a.getByte (s3a.getReg .x5 + signExtend12 97#12)).zeroExtend 64)).setPC (s3a.pc + 4#64) with hs3b
  have hs3b_pc : s3b.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 112) := by change s3a.pc + 4#64 = _; rw [hs3a_pc]; decide
  have hs3b_5 : s3b.getReg .x5 = ADDR_MIDBUF := by rw [hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3a_5]
  have hs3b_6 : s3b.getReg .x6 = (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 96) 8).zeroExtend 64 := by
    rw [hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3a_6]
  have hs3b_7 : s3b.getReg .x7 = (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 97) 8).zeroExtend 64 := by
    rw [hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3a_5,
      show signExtend12 97#12 = BitVec.ofNat 64 97 from rfl, getByte_of_getMem hmem3a, hmid3 97 (by decide)]
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := fun _ => rfl
  have hstR1 := symRun_reloc psSymRem1 psIndepRem1 (psSub 112 2 psBlkRem1 rfl (by decide)) s3b hs3b_pc
    (by simp [Result.obligs, psSymRem1.res, Oblig.all])
  set s3c := psSymRem1.res.st.toState s3b (psSymRem1.res.pc.eval s3b + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 112)) - 0x1000#64)) with hs3c
  have hs3c_pc : s3c.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 114) := by rw [hs3c, SymState.toState_pc]; simp only [psSymRem1.res, E.eval]; decide
  have hregR1 : RegsPreserved [.x6, .x7] s3b s3c := SymState.regsPreserved (by decide) s3b _
  have hmemR1 : ∀ a, s3c.getMem a = s3b.getMem a := SymState.memEq_of_nil psMemNilRem1 s3b _
  have hs3c_5 : s3c.getReg .x5 = ADDR_MIDBUF := by rw [hregR1 .x5 (by decide), hs3b_5]
  have hs3c_6 : s3c.getReg .x6 =
      (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 96) 8).zeroExtend 64 |||
        ((((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 97) 8).zeroExtend 64 <<< 8) := by
    rw [hs3c, SymState.toState_getReg]
    simp only [psSymRem1.res, RegFile.get, E.eval, BinOp.eval, hs3b_6, hs3b_7, show (8#64 : Word).toNat % 64 = 8 from rfl]
  have hfRem2 : fetch signImage s3c = some (.base (.LBU .x7 .x5 98#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 114 0x0622c383#32 rfl s3c hs3c_pc]; rfl
  have hvRem2 : accessValid (s3c.getReg .x5 + signExtend12 98#12) 1 = true := by
    rw [hs3c_5, show signExtend12 98#12 = 98#64 from rfl]; decide
  have hstRem2 := Steps.of_lbu hfRem2 hvRem2
  set s3d := (s3c.setReg .x7 ((s3c.getByte (s3c.getReg .x5 + signExtend12 98#12)).zeroExtend 64)).setPC (s3c.pc + 4#64) with hs3d
  have hs3d_pc : s3d.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 115) := by change s3c.pc + 4#64 = _; rw [hs3c_pc]; decide
  have hs3d_6 : s3d.getReg .x6 = s3c.getReg .x6 := by rw [hs3d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hs3d_7 : s3d.getReg .x7 = (((sigAllMid sig).zeroExtend 1024).extractLsb' (8 * 98) 8).zeroExtend 64 := by
    rw [hs3d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3c_5,
      show signExtend12 98#12 = BitVec.ofNat 64 98 from rfl,
      getByte_of_getMem (fun a => (hmemR1 a).trans (hmem3b a)), hmid3 98 (by decide)]
  have hstR2 := symRun_reloc psSymRem2 psIndepRem2 (psSub 115 2 psBlkRem2 rfl (by decide)) s3d hs3d_pc
    (by simp [Result.obligs, psSymRem2.res, Oblig.all])
  set s4 := psSymRem2.res.st.toState s3d (psSymRem2.res.pc.eval s3d + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 115)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 117) := by rw [hs4, SymState.toState_pc]; simp only [psSymRem2.res, E.eval]; decide
  have hregR2 : RegsPreserved [.x5, .x7] s3d s4 := SymState.regsPreserved (by decide) s3d _
  have hmemR2 : ∀ a, s4.getMem a = s3d.getMem a := SymState.memEq_of_nil psMemNilRem2 s3d _
  have hmem34 : ∀ a, s4.getMem a = s3.getMem a := fun a => by
    rw [hmemR2, hs3d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemR1, hmem3b]
  have hreg34 : RegsPreserved [.x5, .x6, .x7] s3 s4 := fun r hr => by
    have hr6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    have hr7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    rw [hregR2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs3d, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr7.symm, hregR1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs3b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr7.symm,
      hs3a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr6.symm]
  have hs4_5 : s4.getReg .x5 = ((sigAllMid sig).extractLsb' 768 10).zeroExtend 64 := by
    rw [hs4, SymState.toState_getReg]
    simp only [psSymRem2.res, RegFile.get, E.eval, BinOp.eval, hs3d_6, hs3c_6, hs3d_7, show (16#64 : Word).toNat % 64 = 16 from rfl]
    exact remMid_bytes_eq sig
  have hstRem : Steps signImage s3 7 7 s4 :=
    Steps.of_eq ((((hstRem0.trans hstRem1).trans hstR1).trans hstRem2).trans hstR2)
      (by simp [psSymRem1.res, psSymRem2.res]) (by simp [psSymRem1.res, psSymRem2.res])
  -- frames
  have hmem14 : MemEqOutside [(80, 2952)] s1 s4 := fun a ha => by
    rw [hmem34, hmemMC a ha, hmemMCI]
  have hreg14 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s1 s4 := fun r hr => by
    rw [hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hsp14 : ∀ off : Nat, off ≤ 48 → s4.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem14 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right; simp [PS_SP_FRAME, BitVec.toNat_add]; omega)
  refine ⟨_, _, s4, ?_, ?_, ((hst1.trans hstMCI).trans hstMC).trans hstRem, hs4_pc,
    by rw [hreg14 .x2 (by decide), hs1_2], hs4_5,
    by have h := hsp14 0 (by decide); simp only [BitVec.add_zero] at h; rw [h, hs1_sp0],
    by rw [hsp14 8 (by decide), hs1_sp8], by rw [hsp14 16 (by decide), hs1_sp16],
    by rw [hsp14 24 (by decide), hs1_sp24], by rw [hsp14 32 (by decide), hs1_sp32],
    by rw [hsp14 40 (by decide), hs1_sp40], by rw [hsp14 48 (by decide), hs1_sp48],
    SigInMem.of_memEqOutside hsig1 hmem14 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [psSymMCopyInit.res] at hst1_le ⊢; omega
  · simp only [psSymMCopyInit.res] at hcy1_le ⊢; omega
  · intro k hk
    have h43 : s4.getByte (BitVec.ofNat 64 (80 + k)) = s3.getByte (BitVec.ofNat 64 (80 + k)) := getByte_of_getMem hmem34 _
    rw [h43]
    by_cases h2604 : k < 2604
    · rw [hs3_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      rw [getByte_of_getMem hmemMCI, hbytes1 k h2604]
    · have hkeq : 80 + k = 80 + 2604 + (k - 2604) := by omega
      rw [hkeq, hs3_midb (k - 2604) (Nat.zero_le _) (by omega), show 2604 + (k - 2604) = k by omega]
  · intro l hl
    rw [hmem14 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right
      have := l.isLt; simp [ADDR_QT, BitVec.toNat_add]; omega)]
    exact hqt1 l hl
  · exact JointAt.of_memEq (JointAt.of_memEq hjt hmem1 (by intro rng hrng; simp at hrng; rcases hrng with rfl | rfl | rfl | rfl <;> decide))
      hmem14 (by intro rng hrng; simp at hrng; subst hrng; decide)
  · intro r hr
    rw [hreg14 r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
      hreg1 r hr]
  · intro a ha
    rw [hmem14 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha (80, 2952) (by simp)), hmem1 a ha]

/-! ### `[117]` call `ps43_tail` -/

set_option maxHeartbeats 1000000 in
/-- From word `117` to the return of `ps43_tail` (success) or to `sg_fail` (failure). -/
private theorem ps_call_tail (sig : Sig) (s4 : MachineState) (hs4_pc : s4.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 117))
    (hs4_2 : s4.getReg .x2 = PS_SP_FRAME) (hs4_5 : s4.getReg .x5 = ((sigAllMid sig).extractLsb' 768 10).zeroExtend 64)
    (hsig : SigInMem s4 sig) (hqt : QTHolds s4 sig N_MERKLE) (hjt : F5d.JointAt s4)
    (hcap : ∀ l : Fin 4, (sig.ht l).ctr.toNat < htCtrCap l) :
    (JointOK (sig.ht 0).ctr.toNat (sig.ht 1).ctr.toNat (sig.ht 2).ctr.toNat (sig.ht 3).ctr.toNat = true →
      ∃ st cyc t, st ≤ 1401 ∧ cyc ≤ 1801 ∧ Steps signImage s4 st cyc t ∧
        t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 118) ∧
        TailLimbsHold t (sigMidNat sig) ∧ t.getReg .x2 = PS_SP_FRAME ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s4 t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat)] s4 t) ∧
    (JointOK (sig.ht 0).ctr.toNat (sig.ht 1).ctr.toNat (sig.ht 2).ctr.toNat (sig.ht 3).ctr.toNat = false →
      ∃ st cyc t, st ≤ 41 ∧ cyc ≤ 41 ∧ Steps signImage s4 st cyc t ∧ t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64)) := by
  have hfj : fetch signImage s4 = some (.base (.JAL .x1 5148#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 117 0x41c010ef#32 rfl s4 hs4_pc]; rfl
  have hstJ := Steps.of_jal_ra hfj
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 5148#21) with hs5
  have hs5_pc : s5.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 34) := by change s4.pc + _ = _; rw [hs4_pc]; decide
  have hs5_1 : s5.getReg .x1 = SG_PS_BASE + BitVec.ofNat 64 (4 * 118) := by
    rw [hs5, jal_getReg_x1, hs4_pc]; decide
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := fun a => jal_getMem _ _ _ a
  have hspec := ps43_tail_spec s5 hs5_pc (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4_2])
    ((sigAllMid sig).extractLsb' 768 10).toNat ((sigAllMid sig).extractLsb' 768 10).isLt
    (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4_5]; exact zext_eq_ofNat _ (by decide))
    sig.salt.toNat sig.salt.isLt (by rw [hmem5, hsig.2.2.1, saltLo_eq])
    (by rw [hmem5, hsig.2.2.2.1, saltHi_eq])
    (fun l => (sig.ht l).ctr.toNat) (ctr_caps sig hcap)
    (fun l => by rw [hmem5, hsig.2.2.2.2.2 l]; exact zext_eq_ofNat _ (by fin_cases l <;> decide))
    (fun l => psQ sig l) (psQ_lt sig)
    (fun l => by rw [hmem5]; exact hqt l (psLabSlot_lt l))
    (JointAt.of_getMem_eq hjt fun a _ _ => hmem5 a)
  obtain ⟨hok_spec, hfail_spec⟩ := hspec
  refine ⟨fun hok => ?_, fun hnok => ?_⟩
  · obtain ⟨st, cyc, t, hst_le, hcy_le, hst, ht_pc, ht_tail, ht_1, ht_2, ht_reg, ht_mem⟩ := hok_spec hok
    have hc0 : (sig.ht 0).ctr.toNat < 2 ^ 23 := hcap 0
    have hc1 : (sig.ht 1).ctr.toNat < 2 ^ 23 := hcap 1
    have hc2 : (sig.ht 2).ctr.toNat < 2 ^ 23 := hcap 2
    have hc3 : (sig.ht 3).ctr.toNat < 2 ^ 22 := hcap 3
    have hj : sigJ sig = PackSigJoint.jsWord ((sig.ht 0).ctr.toNat / 2 ^ 18) ((sig.ht 1).ctr.toNat / 2 ^ 18)
        ((sig.ht 2).ctr.toNat / 2 ^ 18) % 65536 + (sig.ht 3).ctr.toNat / 2 ^ 18 :=
      PackSigJoint.jointRank_eq_js _ _ _ _ hc0 hc1 hc2 hc3 hok
    have hmid : sigMidNat sig = (((((sigAllMid sig).extractLsb' 768 10).toNat + 2 ^ 10 * sig.salt.toNat +
        2 ^ 107 * ((sig.ht 0).ctr.toNat % 2 ^ 18) + 2 ^ 125 * ((sig.ht 1).ctr.toNat % 2 ^ 18) +
        2 ^ 143 * ((sig.ht 2).ctr.toNat % 2 ^ 18) + 2 ^ 161 * ((sig.ht 3).ctr.toNat % 2 ^ 18)) * 15290 +
        (PackSigJoint.jsWord ((sig.ht 0).ctr.toNat / 2 ^ 18) ((sig.ht 1).ctr.toNat / 2 ^ 18)
          ((sig.ht 2).ctr.toNat / 2 ^ 18) % 65536 + (sig.ht 3).ctr.toNat / 2 ^ 18)) * 1976969 +
        (psQ sig 2 + 1273 * psQ sig 3)) * 1748025 + (psQ sig 0 + 1275 * psQ sig 1) := by
      unfold sigMidNat tailMidNat
      rw [hj, sigTop_toNat, sigR01_eq, sigR23_eq]
      unfold LABEL_D01 LABEL_D23 JOINT_NA
      ring
    refine ⟨st + 1, cyc + 1, t, by omega, by omega, Steps.of_eq (hstJ.trans hst) (by omega) (by omega),
      by rw [ht_pc, hs5_1]; decide, by rw [hmid]; exact ht_tail,
      by rw [ht_2, hs5, jal_getReg_ne _ _ _ (by decide), hs4_2], ?_, ?_⟩
    · intro r hr
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [ht_reg r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs5, jal_getReg_ne _ _ _ hr1]
    · intro a ha; rw [ht_mem a ha, hmem5]
  · obtain ⟨st, cyc, t, hst_le, hcy_le, hst, ht_pc⟩ := hfail_spec hnok
    exact ⟨st + 1, cyc + 1, t, by omega, by omega, Steps.of_eq (hstJ.trans hst) (by omega) (by omega),
      by rw [ht_pc]; decide⟩

/-! ### Full specification -/

/-- Full RV64IM refinement of `pack_sig` (`SG_CODE_pack_sig` at `0x171c#64`, `sp = DATA_BASE`), counters `JointOK`.
The 36 x 4-byte tail store also writes the byte just past the signature (`80 + SIG_BYTES`, the top byte of tail
limb 35), inside the frame range `(80, 2952)`. -/
theorem packSig_spec (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig)
    (hcap : ∀ l : Fin 4, (sig.ht l).ctr.toNat < htCtrCap l) (hro : RodataAt s) (hjt : F5d.JointAt s)
    (hok : JointOK (sig.ht 0).ctr.toNat (sig.ht 1).ctr.toNat (sig.ht 2).ctr.toNat (sig.ht 3).ctr.toNat = true) :
    ∃ st cyc t,
      st ≤ 45000 ∧ cyc ≤ 50000 ∧
      Steps signImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 SIG_BYTES = encodeSig sig ∧
      RegsPreserved packSigClob s t ∧
      MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128),
                    (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (0x10e0, 0x1100),
                    (PS_SP_FRAME.toNat - 32, DATA_BASE.toNat)] s t := by
  -- `[0..116]`
  obtain ⟨st4, cy4, s4, hst4_le, hcy4_le, hst4, hs4_pc, hs4_2, hs4_5, hs4_sp0, hs4_sp8, hs4_sp16, hs4_sp24, hs4_sp32,
    hs4_sp40, hs4_sp48, hsig4, hbytes4, hqt4, hjt4, hreg4, hmem4⟩ := ps_prefix sig s hpc hsp hsig hro hjt
  -- `[117]` + `ps43_tail`
  obtain ⟨st6, cy6, s6, hst6_le, hcy6_le, hst6, hs6_pc, hs6_tail, hs6_2, hreg6, hmem6⟩ :=
    (ps_call_tail sig s4 hs4_pc hs4_2 hs4_5 hsig4 hqt4 hjt4 hcap).1 hok
  -- `[118]` `jal zero, [174]`
  have hstJ := symRun_reloc psSymJ118 psIndepJ118 (psSub 118 1 psBlkJ118 rfl (by decide)) s6 hs6_pc
    (by simp [Result.obligs, psSymJ118.res, Oblig.all])
  set s8 := psSymJ118.res.st.toState s6 (psSymJ118.res.pc.eval s6 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 118)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 174) := by rw [hs8, SymState.toState_pc]; simp only [psSymJ118.res, E.eval]; decide
  have hregJ : RegsPreserved [] s6 s8 := SymState.regsPreserved (by decide) s6 _
  have hmemJ : ∀ a, s8.getMem a = s6.getMem a := SymState.memEq_of_nil psMemNilJ118 s6 _
  have htail8 : TailLimbsHold s8 (sigMidNat sig) := fun k => by rw [hmemJ]; exact hs6_tail k
  have hmem38 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat)] s4 s8 :=
    fun a ha => by rw [hmemJ, hmem6 a ha]
  have hsig8 : SigInMem s8 sig := SigInMem.of_memEqOutside hsig4 hmem38
    (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
  -- `[174..187]` `ps_q3_pack` + `muladd_u32(35^3)`
  have hstQ3I := symRun_reloc psSymQ3Init psIndepQ3Init (psSub 174 6 psBlkQ3Init rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, psSymQ3Init.res, Oblig.all])
  set s9 := psSymQ3Init.res.st.toState s8 (psSymQ3Init.res.pc.eval s8 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 174)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 180) := by rw [hs9, SymState.toState_pc]; simp only [psSymQ3Init.res, E.eval]; decide
  have hregQ3I : RegsPreserved [.x5, .x6, .x7, .x11] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemQ3I : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil psMemNilQ3Init s8 _
  have hsig9 : SigInMem s9 sig := SigInMem.of_memEqOutside (ranges := []) hsig8 (fun a _ => hmemQ3I a) (fun _ h => by cases h)
  obtain ⟨s10, hstQ3P, hs10_pc, hs10_11, hregQ3P, hmemQ3P⟩ :=
    ps_qpack_loop (psSub 180 5 psBlkQPack rfl (by decide)) sig 174 3 (by decide) (by decide)
      0 (by decide) s9 hs9_pc hsig9
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ3Init.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ3Init.res, RegFile.get, E.eval, ADDR_NARR])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ3Init.res, RegFile.get, E.eval])
      (by rw [hs9, SymState.toState_getReg]; simp [psSymQ3Init.res, RegFile.get, E.eval])
  have hs10_pc' : s10.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 185) := by rw [hs10_pc, BitVec.add_assoc]; decide
  have hstQ3C := symRun_reloc psSymQ3Call psIndepQ3Call (psSub 185 2 psBlkQ3Call rfl (by decide)) s10 hs10_pc'
    (by simp [Result.obligs, psSymQ3Call.res, Oblig.all])
  set s11 := psSymQ3Call.res.st.toState s10 (psSymQ3Call.res.pc.eval s10 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 185)) - 0x1000#64)) with hs11
  have hs11_pc : s11.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 187) := by rw [hs11, SymState.toState_pc]; simp only [psSymQ3Call.res, E.eval]; decide
  have hregQ3C : RegsPreserved [.x10] s10 s11 := SymState.regsPreserved (by decide) s10 _
  have hmemQ3C : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil psMemNilQ3Call s10 _
  have hfj3 : fetch signImage s11 = some (.base (.JAL .x1 (-924#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pack_sig 187 0xc65ff0ef#32 rfl s11 hs11_pc]; rfl
  have hstJ3 := Steps.of_jal_ra hfj3
  set s12 := (s11.setReg .x1 (s11.pc + 4#64)).setPC (s11.pc + signExtend21 (-924#21)) with hs12
  set q3Sum : Nat := ∑ m : Fin 3, (sigQuint sig ⟨174 + m.val, by unfold N_QUINTS; omega⟩).val * 35 ^ m.val
  have hq3_lt : q3Sum < 35 ^ 3 := pack5Nat_lt 3 (fun m => sigQuint sig ⟨174 + m.val, by unfold N_QUINTS; omega⟩)
  have h35_3 : (35 ^ 3 : Nat) = 42875 := by norm_num
  obtain ⟨s13, hstMA3, hs13_pc, hs13_tail, hregMA3, hmemMA3⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s12 (by change s11.pc + _ = _; rw [hs11_pc]; decide)
      (sigMidNat sig) (35 ^ 3) q3Sum (by rw [h35_3]; norm_num) (by rw [h35_3]; norm_num) hq3_lt
      (by rw [hs12, jal_getReg_ne _ _ _ (by decide), hs11, SymState.toState_getReg, h35_3]; simp [psSymQ3Call.res, RegFile.get, E.eval])
      (by rw [hs12, jal_getReg_ne _ _ _ (by decide), hregQ3C .x11 (by decide), hs10_11]; simp [q3Sum])
      (fun k => by rw [hs12, jal_getMem, hmemQ3C, hmemQ3P, hmemQ3I]; exact htail8 k)
  have hs13_pc' : s13.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hs13_pc, hs12, jal_getReg_x1, hs11_pc]; decide
  -- `[188]` + `[189..206]` `ps_q6_grp_loop`
  have hstQ6O := symRun_reloc psSymQ6Outer psIndepQ6Outer (psSub 188 1 psBlkQ6Outer rfl (by decide)) s13 hs13_pc'
    (by simp [Result.obligs, psSymQ6Outer.res, Oblig.all])
  set s14 := psSymQ6Outer.res.st.toState s13 (psSymQ6Outer.res.pc.eval s13 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with hs14
  have hs14_pc : s14.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 189) := by rw [hs14, SymState.toState_pc]; simp only [psSymQ6Outer.res, E.eval]; decide
  have hregQ6O : RegsPreserved [.x8] s13 s14 := SymState.regsPreserved (by decide) s13 _
  have hmemQ6O : ∀ a, s14.getMem a = s13.getMem a := SymState.memEq_of_nil psMemNilQ6Outer s13 _
  have hmem814 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)] s8 s14 := fun a ha => by
    rw [hmemQ6O, hmemMA3 a ha, hs12, jal_getMem, hmemQ3C, hmemQ3P, hmemQ3I]
  have hsig14 : SigInMem s14 sig := SigInMem.of_memEqOutside hsig8 hmem814 (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have htail14 : TailLimbsHold s14 (sigTailPrefix sig (6 * 29)) := fun k => by
    rw [hmemQ6O, show 6 * 29 = 174 by decide, ← sigTailPrefix_174 sig]; exact hs13_tail k
  obtain ⟨s15, hstQ6, hs15_pc, hs15_tail, hregQ6, hmemQ6⟩ :=
    ps_q6_grp_loop sig 29 (by decide) (by decide) s14 hs14_pc hsig14 htail14
      (by rw [hs14, SymState.toState_getReg]; simp [psSymQ6Outer.res, RegFile.get, E.eval])
  -- `[207..220]` `ps_tail_store`
  have hstTSI := symRun_reloc psSymTSInit psIndepTSInit (psSub 207 6 psBlkTSInit rfl (by decide)) s15 hs15_pc
    (by simp [Result.obligs, psSymTSInit.res, Oblig.all])
  set s16 := psSymTSInit.res.st.toState s15 (psSymTSInit.res.pc.eval s15 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 207)) - 0x1000#64)) with hs16
  have hs16_pc : s16.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 213) := by rw [hs16, SymState.toState_pc]; simp only [psSymTSInit.res, E.eval]; decide
  have hregTSI : RegsPreserved [.x8, .x9, .x18, .x19] s15 s16 := SymState.regsPreserved (by decide) s15 _
  have hmemTSI : ∀ a, s16.getMem a = s15.getMem a := SymState.memEq_of_nil psMemNilTSInit s15 _
  obtain ⟨s17, hstTSt, hs17_pc, hs17_tb, hs17_bout, hregTSt, hmemTSt⟩ :=
    ps_tail_store_loop sig 36 0 (by decide) (by decide) s16 hs16_pc
      (fun k => by rw [hmemTSI]; exact hs15_tail k)
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval, ADDR_TAIL])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
      (by rw [hs16, SymState.toState_getReg]; simp [psSymTSInit.res, RegFile.get, E.eval])
  -- Epilogue `[221..229]`
  have hreg4_17 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s4 s17 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregTSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTSI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ6 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ6O r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMA3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs12, jal_getReg_ne _ _ _ hr1,
      hregQ3C r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ3P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ3I r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregJ r (fun hm => by cases hm),
      hreg6 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hs17_2 : s17.getReg .x2 = PS_SP_FRAME := by rw [hreg4_17 .x2 (by decide), hs4_2]
  have hoblEp : psSymEp.res.obligs s17 := by
    simp only [Result.obligs, psSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs17_2, BitVec.add_zero]; decide
  have hstEp := symRun_reloc psSymEp psIndepEp (psSub 221 8 psBlkEp rfl (by decide)) s17 hs17_pc hoblEp
  set s18 := psSymEp.res.st.toState s17 (psSymEp.res.pc.eval s17 + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 221)) - 0x1000#64)) with hs18
  have hs18_pc : s18.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 229) := by rw [hs18, SymState.toState_pc]; simp only [psSymEp.res, E.eval]; decide
  have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s17 s18 := SymState.regsPreserved (by decide) s17 _
  have hmemEp : ∀ a, s18.getMem a = s17.getMem a := SymState.memEq_of_nil psMemNilEp s17 _
  have hret := Steps.of_ret codeAt_SG_pack_sig 229 rfl s18 hs18_pc
  set t := s18.setPC (s18.getReg .x1 &&& ~~~1#64) with ht
  -- Combine memory frame
  have hmem4_16 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat)] s4 s16 :=
    fun a ha => by
      have h1 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
      rw [hmemTSI,
        hmemQ6 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
        hmem814 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
        hmem38 a ha]
  have hmem4_17 : MemEqOutside [(80, 2952), (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
      (PS_SP_FRAME.toNat - 32, PS_SP_FRAME.toNat)] s4 s17 := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    rw [hmemTSt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hmem4_16 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact ha _ (by simp)
        · exact ha _ (by simp))]
  have hmemAll : MemEqOutside [(80, 2952), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128),
      (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (0x10e0, 0x1100), (PS_SP_FRAME.toNat - 32, DATA_BASE.toNat)] s t := fun a ha => by
    have h0 := ha (80, 2952) (by simp)
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp)
    have h2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
    have h3 := ha (0x10e0, 0x1100) (by simp)
    have h4 := ha (PS_SP_FRAME.toNat - 32, DATA_BASE.toNat) (by simp)
    have hPS : PS_SP_FRAME.toNat = 16775952 := by decide
    have hDB : DATA_BASE.toNat = 16776016 := by decide
    rw [ht, MachineState.getMem_setPC, hmemEp,
      hmem4_17 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl
        · exact h0
        · exact h2
        · rcases h4 with h | h
          · left; exact h
          · right; simp only [hPS, hDB] at h ⊢; omega),
      hmem4 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h3
        · rcases h4 with h | h
          · left; simp only [hPS, hDB] at h ⊢; omega
          · right; exact h)]
  have hsp_pres : ∀ off : Nat, off ≤ 48 → s17.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) = s4.getMem (PS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
    hmem4_17 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> (simp [PS_SP_FRAME, ADDR_TAIL, BitVec.toNat_add]; omega))
  have hsp0 : s17.getMem PS_SP_FRAME = s.getReg .x1 := by
    have h0 := hsp_pres 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, hs4_sp0]
  have hs18_1 : s18.getReg .x1 = s.getReg .x1 := by
    rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, Addr.eval, hs17_2, hsp0]
  refine ⟨_, _, t, ?_, ?_,
    hst4.trans hst6 |>.trans hstJ |>.trans hstQ3I |>.trans hstQ3P |>.trans hstQ3C |>.trans hstJ3 |>.trans hstMA3
      |>.trans hstQ6O |>.trans hstQ6 |>.trans hstTSI |>.trans hstTSt |>.trans hstEp |>.trans hret,
    by change s18.getReg .x1 &&& ~~~1#64 = _; rw [hs18_1],
    ?_, ?_, hmemAll⟩
  · simp only [psSymJ118.res, psSymQ3Init.res, psSymQ3Call.res, psSymQ6Outer.res, psSymTSInit.res, psSymEp.res] at hst4_le ⊢; omega
  · simp only [psSymJ118.res, psSymQ3Init.res, psSymQ3Call.res, psSymQ6Outer.res, psSymTSInit.res, psSymEp.res] at hcy4_le ⊢; omega
  · -- `readBuffer t 80 SIG_BYTES = encodeSig sig`
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD t 80 SIG_BYTES bit hbit]
    set k := bit / 8
    set r := bit % 8
    have hk : k < 2843 := by unfold SIG_BYTES at hbit; omega
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    have hbyte_eq : t.getByte (BitVec.ofNat 64 (80 + k)) = (encodeSig sig).extractLsb' (8 * k) 8 := by
      have ht17 : t.getByte (BitVec.ofNat 64 (80 + k)) = s17.getByte (BitVec.ofNat 64 (80 + k)) := by
        unfold MachineState.getByte; rw [ht, MachineState.getMem_setPC, hmemEp]
      rw [ht17]
      by_cases h2700 : k < 2700
      · rw [hs17_bout _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have h16_4 : s16.getByte (BitVec.ofNat 64 (80 + k)) = s4.getByte (BitVec.ofNat 64 (80 + k)) := by
          unfold MachineState.getByte
          rw [hmem4_16 _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;>
            (left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_TAIL, PS_SP_FRAME]; omega))]
        rw [h16_4, hbytes4 k h2700]
      · have hkeq : 80 + k = 80 + 2700 + (k - 2700) := by omega
        rw [hkeq, hs17_tb (k - 2700) (Nat.zero_le _) (by omega), tailByte_eq sig (k - 2700) (by omega),
          show 2700 + (k - 2700) = k by omega]
    rw [hbyte_eq, BitVec.getLsbD_extractLsb']
    simp only [hr, decide_true, Bool.true_and, show 8 * k + r = bit by omega]
  · -- `RegsPreserved packSigClob s t`
    intro reg hreg
    rw [ht, MachineState.getReg_setPC]
    by_cases h1 : reg = .x1
    · subst h1; exact hs18_1
    by_cases h2 : reg = .x2
    · subst h2; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, hs17_2, PS_SP_FRAME, hsp]
    by_cases h8 : reg = .x8
    · subst h8; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 8 (by decide), hs4_sp8]
    by_cases h9 : reg = .x9
    · subst h9; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 16 (by decide), hs4_sp16]
    by_cases h18 : reg = .x18
    · subst h18; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 24 (by decide), hs4_sp24]
    by_cases h19 : reg = .x19
    · subst h19; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 32 (by decide), hs4_sp32]
    by_cases h20 : reg = .x20
    · subst h20; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 40 (by decide), hs4_sp40]
    by_cases h21 : reg = .x21
    · subst h21; rw [hs18, SymState.toState_getReg]; simp [psSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs17_2, hsp_pres 48 (by decide), hs4_sp48]
    have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact hreg (by decide)
    rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg4_17 reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
      hreg4 reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]

/-- `pack_sig` on counters that are not `JointOK`: `ps43_tail` jumps to `sg_fail` (sign word `64`). -/
theorem packSig_fail (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (hsig : SigInMem s sig)
    (hcap : ∀ l : Fin 4, (sig.ht l).ctr.toNat < htCtrCap l) (hro : RodataAt s) (hjt : F5d.JointAt s)
    (hok : JointOK (sig.ht 0).ctr.toNat (sig.ht 1).ctr.toNat (sig.ht 2).ctr.toNat (sig.ht 3).ctr.toNat = false) :
    ∃ st cyc t,
      st ≤ 45000 ∧ cyc ≤ 50000 ∧
      Steps signImage s st cyc t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64) := by
  obtain ⟨st4, cy4, s4, hst4_le, hcy4_le, hst4, hs4_pc, hs4_2, hs4_5, -, -, -, -, -, -, -, hsig4, -, hqt4, hjt4, -, -⟩ :=
    ps_prefix sig s hpc hsp hsig hro hjt
  obtain ⟨st6, cy6, t, hst6_le, hcy6_le, hst6, ht_pc⟩ :=
    (ps_call_tail sig s4 hs4_pc hs4_2 hs4_5 hsig4 hqt4 hjt4 hcap).2 hok
  exact ⟨st4 + st6, cy4 + cy6, t, by omega, by omega, hst4.trans hst6, ht_pc⟩

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
