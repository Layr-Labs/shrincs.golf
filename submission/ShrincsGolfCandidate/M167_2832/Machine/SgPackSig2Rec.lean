import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Code

/-!
# `M167_2832` Compact `pack_sig`: Record Helper & Byte Loop (`SgPackSig2Rec.lean`)

* `storeLeBytes_spec2`: `store_le_bytes` with the final cursor `a0 = ptr + n` exported.
* `ps2_call_slb`: one `jal ra, store_le_bytes` from `CODE_pack_sig2`.
* `ps2_rec`: the local helper `rec` (link `t6`): 8 bytes of `[s4]`, then `s0` bytes of `[s4 + 8]`.
* `leVal`, `ps2_byte_step`, `ps2_byte_loop`: one Horner pass `byte := byte * r + carry` over a byte range.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem pc_setPC2 (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
theorem getReg_setByte2 (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

theorem accessValid_byte2 {n : Nat} (hn : n < 0x1000000) :
    accessValid (BitVec.ofNat 64 n) 1 = true :=
  accessValid_of_nat (BitVec.ofNat 64 n) 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)

theorem byte_zeroExtend_eq2 (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem bv_ofNat_ne_of_lt {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at this; exact h this

theorem ps2_pc_succ (idx : Nat) :
    SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ps2_pc_even (idx : Nat) : (SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_PC_pack_sig]; omega

/-! ### 1. `store_le_bytes` with the final cursor -/

def slb2Init : List (BitVec 32) := CODE_store_le_bytes.take 1
def slb2Body : List (BitVec 32) := (CODE_store_le_bytes.drop 2).take 3

shrincs_block slb2InitSym := symRun {} slb2Init 0x1000#64 4
shrincs_block slb2BodySym := symRun {} slb2Body 0x1000#64 6

theorem slb2IndepInit : allPcIndep slb2Init = true := rfl
theorem slb2IndepBody : allPcIndep slb2Body = true := rfl
theorem slb2PresInit : regFilePreserved storeLeBytesClob slb2InitSym.res.st.regs = true := rfl
theorem slb2PresBody : regFilePreserved storeLeBytesClob slb2BodySym.res.st.regs = true := rfl
theorem slb2MemInit  : slb2InitSym.res.st.mem = [] := rfl
theorem slb2MemBody  : slb2BodySym.res.st.mem = [] := rfl

theorem slb2_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes)
    (ptr0 : Nat) (n : Nat) (_hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) (val : Word) :
    ∀ (rem : Nat) (k : Nat) (_hkn : k + (rem + 1) = n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 1) →
      s.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) →
      s.getReg .x11 = val >>> (8 * k) →
      ∃ t : MachineState,
        Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 5) ∧
        t.getReg .x10 = BitVec.ofNat 64 (ptr0 + n) ∧
        RegsPreserved storeLeBytesClob s t ∧
        (∀ i, k ≤ i → i < n → t.getByte (BitVec.ofNat 64 (ptr0 + i)) = val.extractLsb' (8 * i) 8) ∧
        (∀ a : Word, (∀ i, k ≤ i → i < n → a ≠ BitVec.ofNat 64 (ptr0 + i)) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ i, k ≤ i → i < n → wa ≠ alignToDword (BitVec.ofNat 64 (ptr0 + i))) → t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkn s hpc hx5 hx10 hx11
    have hf_sb : fetch image s = some (.base (.SB .x10 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 1 0x00b50023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte2 (by omega)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1, pc_setPC2, hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) slb2Body := by
      simpa [slb2Body] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc slb2BodySym slb2IndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, slb2BodySym.res, Oblig.all])
    set u2 := slb2BodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2]
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved slb2PresBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2, hx5]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2, hx10]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by
      simp [BitVec.ult]
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil slb2MemBody u1 _
    refine ⟨u2, Steps.of_eq (hstSb.trans hstB) (by simp [slb2BodySym.res]) (by simp [slb2BodySym.res]),
      ?_, ?_, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_pc, slb2BodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · simp [hu2, slb2BodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1]
    · intro i hki hin
      have hik : i = k := by omega
      subst hik
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
      rw [haddr, getByte_setByte_eq, hbyte_eq]
    · intro a ha
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmem2, hu1, MachineState.getMem_setPC, haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]
  | succ r ih =>
    intro k hkn s hpc hx5 hx10 hx11
    have hf_sb : fetch image s = some (.base (.SB .x10 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 1 0x00b50023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte2 (by omega)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1, pc_setPC2, hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) slb2Body := by
      simpa [slb2Body] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc slb2BodySym slb2IndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, slb2BodySym.res, Oblig.all])
    set u2 := slb2BodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2]
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved slb2PresBody u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil slb2MemBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2, hx5]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2, hx10]
    have hu1_11 : u1.getReg .x11 = val >>> (8 * k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte2, hx11]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu2, SymState.toState_pc, slb2BodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu2_11 : u2.getReg .x11 = val >>> (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, slb2BodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    obtain ⟨t, hstT, htpc, ht10, hregT, hbytT, hbytOutT, hmemOutT⟩ := ih (k + 1) (by omega) u2 hu2pc
      (by simp [hu2, slb2BodySym.res, RegFile.get, E.eval, hu1_5])
      (by simp [hu2, slb2BodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1])
      hu2_11
    refine ⟨t, Steps.of_eq (hstSb.trans (hstB.trans hstT))
        (by simp [slb2BodySym.res]; omega) (by simp [slb2BodySym.res]; omega),
      htpc, ht10, hreg1.trans (hreg2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      ?_, ?_, ?_⟩
    · intro i hki hin
      by_cases hik : i = k
      · subst hik
        rw [hbytOutT (BitVec.ofNat 64 (ptr0 + i)) (fun j hj1 hj2 heq => by
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
        unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
        change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
        rw [haddr, getByte_setByte_eq, hbyte_eq]
      · exact hbytT i (by omega) hin
    · intro a ha
      rw [hbytOutT a (fun i hi1 hi2 => ha i (by omega) hi2)]
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmemOutT wa (fun i hi1 hi2 => hwa i (by omega) hi2), hmem2, hu1, MachineState.getMem_setPC,
        haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]

theorem storeLeBytes_spec2 {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr : Nat) (val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ptr) (ha1 : s.getReg .x11 = val)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (2 + 4 * n) (2 + 4 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (ptr + n) ∧
      RegsPreserved storeLeBytesClob s t ∧
      (∀ i < n, t.getByte (BitVec.ofNat 64 (ptr + i)) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ BitVec.ofNat 64 (ptr + i)) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, (∀ i < n, wa ≠ alignToDword (BitVec.ofNat 64 (ptr + i))) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image base slb2Init := by
    simpa [slb2Init] using CodeAt.sub hcode 0 1 (by decide)
  have hstI := symRun_reloc slb2InitSym slb2IndepInit hsubI s hpc
    (by simp [Result.obligs, slb2InitSym.res, Oblig.all])
  set u1 := slb2InitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu1, SymState.toState_pc, slb2InitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved storeLeBytesClob s u1 := SymState.regsPreserved slb2PresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil slb2MemInit s _
  obtain ⟨u2, hstL, hu2pc, hu2_10, hregL, hbytL, hbytOutL, hmemOutL⟩ :=
    slb2_loop hcode ptr n hn8 hmem val (n - 1) 0 (by omega) u1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, slb2InitSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha2]
          exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, slb2InitSym.res, RegFile.get, E.eval, ha0, Nat.add_zero])
      (by simp [hu1, slb2InitSym.res, RegFile.get, E.eval, ha1])
  have hret := Steps.of_ret hcode 5 rfl u2 hu2pc
  have hregAll := hregI.trans hregL (fun _ h => h) (fun _ h => h)
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans hret))
      (by simp [slb2InitSym.res]; omega) (by simp [slb2InitSym.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hu2_10
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro i hi; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hbytL i (Nat.zero_le _) hi
  · intro a ha
    have h1 := hbytOutL a (fun i _ hi => ha i hi)
    unfold MachineState.getByte at h1 ⊢
    rw [MachineState.getMem_setPC, h1, hmemI]
  · intro wa hwa; rw [MachineState.getMem_setPC, hmemOutL wa (fun i _ hi => hwa i hi), hmemI]

/-! ### 2. One `jal ra, store_le_bytes` from `CODE_pack_sig2` -/

theorem ps2_call_slb {image : Image} (hc : PackSig2Code image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig2[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr : Nat) (val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hlo : 0x50 ≤ ptr) (hhi : ptr + n ≤ 0xb60)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ptr) (ha1 : s.getReg .x11 = val)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (3 + 4 * n) (3 + 4 * n) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (ptr + n) ∧
      RegsPreserved (.x1 :: storeLeBytesClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ i < n, t.getByte (BitVec.ofNat 64 (ptr + i)) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ BitVec.ofNat 64 (ptr + i)) → t.getByte a = s.getByte a) := by
  have hjal := sg_jal hc.ps idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_store_le_bytes := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, ht10, htpr, hbyt, hbytOut, hmemOut⟩ :=
    storeLeBytes_spec2 hc.slb s1 hs1pc ptr val n hn1 hn8 (by omega)
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
      ((hs1r .x12 (by decide)).trans ha2)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), ?_, ht10, ?_, ?_, hbyt, fun a ha => ?_⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc,
      ps2_pc_succ]
    exact bv_and_not_one_of_even (ps2_pc_even _)
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ storeLeBytesClob := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb60) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

/-! ### 3. The local helper `rec` (idx 90..97, link `t6`) -/

theorem ps2_out_sig {x : Word} (hx : 0xb60 ≤ x.toNat) :
    ∀ rng ∈ [((0x50 : Nat), (0xb60 : Nat))], x.toNat < rng.1 ∨ rng.2 ≤ x.toNat := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; exact hx

theorem ps2_rec {image : Image} (hc : PackSig2Code image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig2[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x31 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm =
      SG_PC_pack_sig + BitVec.ofNat 64 (4 * 90))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hlo : 0x50 ≤ ptr) (hhi : ptr + 8 + n ≤ 0xb60)
    (src : Word) (hsrcLo : 0xb60 ≤ src.toNat) (hsrcHi : src.toNat + 16 ≤ 0x1000000)
    (hsrcAl : src.toNat % 8 = 0)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 ptr) (h8 : s.getReg .x8 = BitVec.ofNat 64 n)
    (h20 : s.getReg .x20 = src) :
    ∃ t : MachineState,
      Steps image s (45 + 4 * n) (45 + 4 * n) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (ptr + 8 + n) ∧
      t.getReg .x13 = s.getMem (src + 8#64) ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x31] s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ i < 8, t.getByte (BitVec.ofNat 64 (ptr + i)) = (s.getMem src).extractLsb' (8 * i) 8) ∧
      (∀ i < n, t.getByte (BitVec.ofNat 64 (ptr + 8 + i)) = (s.getMem (src + 8#64)).extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < 8 + n, a ≠ BitVec.ofNat 64 (ptr + i)) → t.getByte a = s.getByte a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hsrc8 : (src + 8#64).toNat = src.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  -- 0. `jal t6, rec`
  have hf0 : fetch image s = some (.base (.JAL .x31 imm)) := by
    rw [CodeAt.fetch_at hc.ps idx w hw s hpc, hdec]
  have hst0 := Steps.of_jal' hf0
  set s1 := (s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm) with hs1
  have hs1pc : s1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 90) := by
    rw [hs1, pc_setPC2, hpc, htgt]
  have hs1r : ∀ r, r ≠ .x31 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1_31 : s1.getReg .x31 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 1. `ld a1, 0(s4); li a2, 8`
  have hst1 := symRun_reloc psR1Sym psIndepR1 (CodeAt.sub hc.ps 90 2 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, psR1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1r .x20 (by decide), h20, BitVec.add_zero]; exact bgsAccessValid8 (by omega) hsrcAl)
  set s2 := psR1Sym.res.st.toState s1
    (psR1Sym.res.pc.eval s1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 90)) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 92) := by
    rw [hs2, SymState.toState_pc]; dsimp only [psR1Sym.res, E.eval]
    exact bv_reloc_off _ _ _ _ (by decide)
  have hs2pr : RegsPreserved [.x11, .x12] s1 s2 := regsPreserved_of_sym psPresR1 s1 _
  have hs2m : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemR1 s1 _
  have hs2_11 : s2.getReg .x11 = s.getMem src := by
    rw [hs2, SymState.toState_getReg]; dsimp only [psR1Sym.res, RegFile.get, E.eval]
    rw [hs1r .x20 (by decide), h20, hs1m]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 8 := by
    rw [hs2, SymState.toState_getReg]; rfl
  -- 2. `jal ra, store_le_bytes` (8 bytes)
  obtain ⟨s3, hst2, hs3pc, hs3_10, hs3pr, hs3m, hs3b, hs3bo⟩ :=
    ps2_call_slb hc 92 0xa94ff0ef#32 0x1ff294#21 rfl rfl (by decide) s2 hs2pc ptr (s.getMem src) 8
      (by decide) le_rfl hlo (by omega)
      ((hs2pr .x10 (by decide)).trans ((hs1r .x10 (by decide)).trans h10)) hs2_11 hs2_12
  have hs3_20 : s3.getReg .x20 = src :=
    (hs3pr .x20 (by decide)).trans ((hs2pr .x20 (by decide)).trans ((hs1r .x20 (by decide)).trans h20))
  have hs3src8 : s3.getMem (src + 8#64) = s.getMem (src + 8#64) := by
    rw [hs3m _ (ps2_out_sig (by rw [hsrc8]; omega)), hs2m, hs1m]
  -- 3. `ld a3, 8(s4); mv a1, a3; mv a2, s0`
  have hst3 := symRun_reloc psR2Sym psIndepR2 (CodeAt.sub hc.ps 93 3 (by decide)) s3 hs3pc
    (by dsimp only [Result.obligs, Oblig.all, psR2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_20]; exact bgsAccessValid8 (by rw [hsrc8]; omega) (by rw [hsrc8]; omega))
  set s4 := psR2Sym.res.st.toState s3
    (psR2Sym.res.pc.eval s3 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 93)) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 96) := by
    rw [hs4, SymState.toState_pc]; dsimp only [psR2Sym.res, E.eval]
    exact bv_reloc_off _ _ _ _ (by decide)
  have hs4pr : RegsPreserved [.x11, .x12, .x13] s3 s4 := regsPreserved_of_sym psPresR2 s3 _
  have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemR2 s3 _
  have hs4_11 : s4.getReg .x11 = s.getMem (src + 8#64) := by
    rw [hs4, SymState.toState_getReg]; dsimp only [psR2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs3_20, hs3src8]
  have hs4_13 : s4.getReg .x13 = s.getMem (src + 8#64) := by
    rw [hs4, SymState.toState_getReg]; dsimp only [psR2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs3_20, hs3src8]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 n := by
    rw [hs4, SymState.toState_getReg]; dsimp only [psR2Sym.res, RegFile.get, E.eval]
    rw [hs3pr .x8 (by decide), hs2pr .x8 (by decide), hs1r .x8 (by decide), h8]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (ptr + 8) := (hs4pr .x10 (by decide)).trans hs3_10
  -- 4. `jal ra, store_le_bytes` (`s0` bytes)
  obtain ⟨s5, hst4, hs5pc, hs5_10, hs5pr, hs5m, hs5b, hs5bo⟩ :=
    ps2_call_slb hc 96 0xa84ff0ef#32 0x1ff284#21 rfl rfl (by decide) s4 hs4pc (ptr + 8) (s.getMem (src + 8#64)) n
      hn1 hn8 (by omega) (by omega) hs4_10 hs4_11 hs4_12
  -- 5. `jalr zero, 0(t6)`
  have hf97 : fetch image s5 = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 97 0x000f8067#32 rfl s5 hs5pc]; rfl
  have hst5 := Steps.of_jr' hf97
  have hs5_31 : s5.getReg .x31 = s.pc + 4#64 := by
    rw [hs5pr .x31 (by decide), hs4pr .x31 (by decide), hs3pr .x31 (by decide), hs2pr .x31 (by decide), hs1_31]
  have hs5_13 : s5.getReg .x13 = s.getMem (src + 8#64) := (hs5pr .x13 (by decide)).trans hs4_13
  have h43 : ∀ x, s4.getByte x = s3.getByte x := fun x => by unfold MachineState.getByte; rw [hs4m]
  have h21 : ∀ x, s2.getByte x = s.getByte x := fun x => by unfold MachineState.getByte; rw [hs2m, hs1m]
  have hs1pr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x31] s s1 := fun r hr =>
    hs1r r (by rintro rfl; exact hr (by decide))
  have hpr5 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x31] s s5 :=
    hs1pr.sgComp ((hs2pr.sgWeaken (by decide)).sgComp ((hs3pr.sgWeaken (by decide)).sgComp
      ((hs4pr.sgWeaken (by decide)).sgComp (hs5pr.sgWeaken (by decide)))))
  have htb : ∀ x, (s5.setPC (s5.getReg .x31 &&& ~~~1#64)).getByte x = s5.getByte x := fun x => by
    unfold MachineState.getByte; rw [MachineState.getMem_setPC]
  refine ⟨s5.setPC (s5.getReg .x31 &&& ~~~1#64),
    Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans hst5)))))
      (by simp [psR1Sym.res, psR2Sym.res]; omega) (by simp [psR1Sym.res, psR2Sym.res]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_setPC2, hs5_31, hpc, ps2_pc_succ]; exact bv_and_not_one_of_even (ps2_pc_even _)
  · rw [MachineState.getReg_setPC]; exact hs5_10
  · rw [MachineState.getReg_setPC]; exact hs5_13
  · intro r hr; rw [MachineState.getReg_setPC]; exact hpr5 r hr
  · intro a ha
    rw [MachineState.getMem_setPC, hs5m a ha, hs4m, hs3m a ha, hs2m, hs1m]
  · intro i hi
    rw [htb, hs5bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)), h43]
    exact hs3b i hi
  · intro i hi
    rw [htb]; exact hs5b i hi
  · intro a ha
    rw [htb, hs5bo a (fun j hj => by
          have := ha (8 + j) (by omega); rwa [show ptr + (8 + j) = ptr + 8 + j by omega] at this),
      h43, hs3bo a (fun j hj => ha j (by omega)), h21]

/-! ### 4. Little-endian byte values & one Horner pass -/

/-- Little-endian value of the `n` bytes at addresses `a, a+1, …`. -/
def leVal (s : MachineState) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => (s.getByte (BitVec.ofNat 64 a)).toNat + 256 * leVal s (a + 1) n

theorem leVal_zero (s : MachineState) (a : Nat) : leVal s a 0 = 0 := rfl
theorem leVal_succ (s : MachineState) (a n : Nat) :
    leVal s a (n + 1) = (s.getByte (BitVec.ofNat 64 a)).toNat + 256 * leVal s (a + 1) n := rfl

theorem leVal_congr {s t : MachineState} : ∀ (n a : Nat),
    (∀ i < n, t.getByte (BitVec.ofNat 64 (a + i)) = s.getByte (BitVec.ofNat 64 (a + i))) →
    leVal t a n = leVal s a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
    have h' : ∀ i < n, t.getByte (BitVec.ofNat 64 (a + 1 + i)) = s.getByte (BitVec.ofNat 64 (a + 1 + i)) :=
      fun i hi => by
        have := h (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega] at this
    rw [leVal_succ, leVal_succ, h0, leVal_congr n (a + 1) h']

theorem leVal_lt (s : MachineState) : ∀ (n a : Nat), leVal s a n < 256 ^ n
  | 0, _ => by simp [leVal]
  | n + 1, a => by
    have h1 := leVal_lt s n (a + 1)
    have h2 := (s.getByte (BitVec.ofNat 64 a)).isLt
    rw [leVal_succ, pow_succ]
    have h3 : (2 : Nat) ^ 8 = 256 := rfl
    omega

theorem ps2_byte_step {image : Image} (hc : PackSig2Code image) (r EE a c : Nat) (hr : r < 2 ^ 32)
    (hE : EE ≤ 0xb60) (haE : a < EE) (ha : 0x50 ≤ a) (hcl : c < 2 ^ 41) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66))
    (h5 : s.getReg .x5 = BitVec.ofNat 64 a) (h7 : s.getReg .x7 = BitVec.ofNat 64 c)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (h21 : s.getReg .x21 = BitVec.ofNat 64 EE) :
    ∃ u : MachineState, Steps image s 7 10 u ∧
      (a + 1 < EE → u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66)) ∧
      (EE ≤ a + 1 → u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73)) ∧
      u.getReg .x5 = BitVec.ofNat 64 (a + 1) ∧
      u.getReg .x7 = BitVec.ofNat 64 (((s.getByte (BitVec.ofNat 64 a)).toNat * r + c) / 256) ∧
      RegsPreserved [.x5, .x7, .x28] s u ∧
      MemEqOutside [(0x50, 0xb60)] s u ∧
      (u.getByte (BitVec.ofNat 64 a)).toNat = ((s.getByte (BitVec.ofNat 64 a)).toNat * r + c) % 256 ∧
      (∀ x : Word, x ≠ BitVec.ofNat 64 a → u.getByte x = s.getByte x) := by
  set b := s.getByte (BitVec.ofNat 64 a) with hb
  have hbl : b.toNat < 256 := b.isLt
  have hbr : b.toNat * r ≤ 255 * r := Nat.mul_le_mul_right _ (by omega)
  have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 a := by rw [h5]; simp [signExtend12]
  -- `lbu t3, 0(t0)`
  have hf66 : fetch image s = some (.base (.LBU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 66 0x0002ce03#32 rfl s hpc]; rfl
  have hst1 := Steps.of_lbu hf66 (by rw [haddr]; exact accessValid_byte2 (by omega))
  set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 67) := by
    rw [hu1, pc_setPC2, hpc, BitVec.add_assoc]; rfl
  have hu1r : ∀ q, q ≠ .x28 → u1.getReg q = s.getReg q := fun q hq => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 b.toNat := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, byte_zeroExtend_eq2]
  have hu1m : ∀ x, u1.getMem x = s.getMem x := fun x => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `mul t3, t3, a3; add t3, t3, t2`
  have hst2 := symRun_reloc psB1Sym psIndepB1 (CodeAt.sub hc.ps 67 2 (by decide)) u1 hu1pc
    (by simp [Result.obligs, psB1Sym.res, Oblig.all])
  set u2 := psB1Sym.res.st.toState u1
    (psB1Sym.res.pc.eval u1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 69) := by
    rw [hu2, SymState.toState_pc]; dsimp only [psB1Sym.res, E.eval]
    exact bv_reloc_off _ _ _ _ (by decide)
  have hu2pr : RegsPreserved [.x28] u1 u2 := regsPreserved_of_sym psPresB1 u1 _
  have hu2m : ∀ x, u2.getMem x = u1.getMem x := SymState.memEq_of_nil psMemB1 u1 _
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (b.toNat * r + c) := by
    rw [hu2, SymState.toState_getReg]; dsimp only [psB1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu1_28, hu1r .x13 (by decide), h13, hu1r .x7 (by decide), h7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : b.toNat < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : r < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : b.toNat * r + c < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat * r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat * r + c < 2 ^ 64)]
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 a := by
    rw [hu2pr .x5 (by decide), hu1r .x5 (by decide), h5]
  -- `sb t3, 0(t0)`
  have haddr2 : u2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 a := by rw [hu2_5]; simp [signExtend12]
  have hf69 : fetch image u2 = some (.base (.SB .x5 .x28 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 69 0x01c28023#32 rfl u2 hu2pc]; rfl
  have hst3 := Steps.of_sb hf69 (by rw [haddr2]; exact accessValid_byte2 (by omega))
  set u3 := (u2.setByte (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x28).truncate 8)).setPC
    (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 70) := by
    rw [hu3, pc_setPC2, hu2pc, BitVec.add_assoc]; rfl
  have hu3r : ∀ q, u3.getReg q = u2.getReg q := fun q => by
    rw [hu3, MachineState.getReg_setPC, getReg_setByte2]
  -- `srli t2, t3, 8; addi t0, t0, 1; bltu t0, s5, h_byte`
  have hst4 := symRun_reloc psB2Sym psIndepB2 (CodeAt.sub hc.ps 70 3 (by decide)) u3 hu3pc
    (by simp [Result.obligs, psB2Sym.res, Oblig.all])
  set u4 := psB2Sym.res.st.toState u3
    (psB2Sym.res.pc.eval u3 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hu4
  have hu4pr : RegsPreserved [.x5, .x7] u3 u4 := regsPreserved_of_sym psPresB2 u3 _
  have hu4m : ∀ x, u4.getMem x = u3.getMem x := SymState.memEq_of_nil psMemB2 u3 _
  have hadd1 : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 a := (hu3r .x5).trans hu2_5
  have hu3_21 : u3.getReg .x21 = BitVec.ofNat 64 EE := by
    rw [hu3r, hu2pr .x21 (by decide), hu1r .x21 (by decide), h21]
  have hu4m3 : ∀ x, u4.getByte x = (u2.setByte (BitVec.ofNat 64 a) ((u2.getReg .x28).truncate 8)).getByte x :=
    fun x => by unfold MachineState.getByte; rw [hu4m, hu3, MachineState.getMem_setPC, haddr2]
  refine ⟨u4, Steps.of_eq (hst1.trans (hst2.trans (hst3.trans hst4)))
      (by simp [psB1Sym.res, psB2Sym.res]) (by simp [psB1Sym.res, psB2Sym.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [hu4, SymState.toState_pc]; dsimp only [psB2Sym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]
      rw [hu3_5, hu3_21, hadd1, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : a + 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : EE < 2 ^ 64)]; simp; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · intro hge
    rw [hu4, SymState.toState_pc]; dsimp only [psB2Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]
      rw [hu3_5, hu3_21, hadd1, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : a + 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : EE < 2 ^ 64)]; simp; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · rw [hu4, SymState.toState_getReg]; dsimp only [psB2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3_5, hadd1]
  · rw [hu4, SymState.toState_getReg]; dsimp only [psB2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3r, hu2_28, show (8#64 : Word).toNat % 64 = 8 from rfl, bv_srli_toNat,
      bv_ofNat_toNat_of_lt (by omega : b.toNat * r + c < 2 ^ 64)]
    rfl
  · have hp1 : RegsPreserved [.x5, .x7, .x28] s u1 := fun q hq =>
      hu1r q (by rintro rfl; exact hq (by decide))
    have hp3 : RegsPreserved [.x5, .x7, .x28] u2 u3 := fun q _ => hu3r q
    exact hp1.sgComp ((hu2pr.sgWeaken (by decide)).sgComp (hp3.sgComp (hu4pr.sgWeaken (by decide))))
  · intro x hx
    have hxa : x ≠ alignToDword (BitVec.ofNat 64 a) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h1
      rcases hx _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; omega)
    rw [hu4m, hu3, MachineState.getMem_setPC, haddr2, getMem_setByte_ne _ _ _ _ hxa, hu2m, hu1m]
  · rw [hu4m3, getByte_setByte_eq, hu2_28]
    rw [BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega : b.toNat * r + c < 2 ^ 64)]
    all_goals rfl
  · intro x hx
    rw [hu4m3, getByte_setByte_ne _ _ _ _ hx]
    unfold MachineState.getByte; rw [hu2m, hu1m]

theorem ps2_byte_loop {image : Image} (hc : PackSig2Code image) (r EE : Nat) (hr : r < 2 ^ 32)
    (hE : EE ≤ 0xb60) :
    ∀ (m a c : Nat) (s : MachineState), a + (m + 1) = EE → 0x50 ≤ a → c < 2 ^ 41 →
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66) →
      s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x13 = BitVec.ofNat 64 r → s.getReg .x21 = BitVec.ofNat 64 EE →
      ∃ (t : MachineState) (cf : Nat), Steps image s (7 * (m + 1)) (10 * (m + 1)) t ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        leVal t a (m + 1) + 256 ^ (m + 1) * cf = leVal s a (m + 1) * r + c ∧
        (∀ x : Word, (∀ i < m + 1, x ≠ BitVec.ofNat 64 (a + i)) → t.getByte x = s.getByte x) := by
  intro m
  induction m with
  | zero =>
    intro a c s haE ha hcl hpc h5 h7 h13 h21
    obtain ⟨u, hst, _, hpc2, _, _, hpr, hm, hbyte, hfr⟩ :=
      ps2_byte_step hc r EE a c hr hE (by omega) ha hcl s hpc h5 h7 h13 h21
    refine ⟨u, ((s.getByte (BitVec.ofNat 64 a)).toNat * r + c) / 256, hst, hpc2 (by omega), hpr, hm, ?_,
      fun x hx => hfr x (by have := hx 0 (by omega); rwa [Nat.add_zero] at this)⟩
    rw [leVal_succ, leVal_succ, leVal_zero, leVal_zero, hbyte]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_one]
    omega
  | succ m ih =>
    intro a c s haE ha hcl hpc h5 h7 h13 h21
    obtain ⟨u, hst, hpc1, _, hu5, hu7, hpr, hm, hbyte, hfr⟩ :=
      ps2_byte_step hc r EE a c hr hE (by omega) ha hcl s hpc h5 h7 h13 h21
    set B := (s.getByte (BitVec.ofNat 64 a)).toNat with hB
    have hBl : B < 256 := (s.getByte (BitVec.ofNat 64 a)).isLt
    have hbr : B * r ≤ 255 * r := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨t, cf, hstT, htpc, htpr, htm, hval, htfr⟩ :=
      ih (a + 1) ((B * r + c) / 256) u (by omega) (by omega) (by omega) (hpc1 (by omega)) hu5 hu7
        ((hpr .x13 (by decide)).trans h13) ((hpr .x21 (by decide)).trans h21)
    have hcongr : leVal u (a + 1) (m + 1) = leVal s (a + 1) (m + 1) :=
      leVal_congr (m + 1) (a + 1) (fun i hi => hfr _ (bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)))
    have hta : t.getByte (BitVec.ofNat 64 a) = u.getByte (BitVec.ofNat 64 a) :=
      htfr _ (fun i hi => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))
    refine ⟨t, cf, Steps.of_eq (hst.trans hstT) (by omega) (by omega), htpc,
      hpr.sgComp htpr, hm.trans htm, ?_, fun x hx => ?_⟩
    · rw [leVal_succ t a (m + 1), leVal_succ s a (m + 1), hta, hbyte, ← hB]
      rw [hcongr] at hval
      have e1 : 256 ^ (m + 1 + 1) * cf = 256 * (256 ^ (m + 1) * cf) := by ring
      have e2 : (B + 256 * leVal s (a + 1) (m + 1)) * r = B * r + 256 * (leVal s (a + 1) (m + 1) * r) := by ring
      rw [e1, e2]
      omega
    · rw [htfr x (fun i hi => by
          have := hx (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega] at this)]
      exact hfr x (by have := hx 0 (by omega); rwa [Nat.add_zero] at this)

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
