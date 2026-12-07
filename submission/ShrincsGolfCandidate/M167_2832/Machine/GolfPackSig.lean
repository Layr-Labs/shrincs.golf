import ShrincsGolfCandidate.M167_2832.Machine.PackSigProof

/-!
# `M167_2832` Ultra-Compact Drop-In `pack_sig` (`GolfPackSig.lean`)

Drop-in replacement `CODE_golf_pack_sig` (`92` insns = `368 B`, down from `237` insns = `948 B`,
saving `145` insns = **`580 B`**!) at `GOLF_PC_pack_sig = 0x3104#64`.

Key size-reduction techniques:
1. **Zero stack frame**: saves `ra` in caller-saved `t6` (`x31`) and returns via `jr t6`, using only
   registers in `callerClob` (neither `store_le_bytes` nor `muladd_limbs32` touches `a2..a7, t5, t6`).
2. **Local 7-insn `st_pair` helper** (`idx 85..91`, called via `jal t5, st_pair`) exploiting the fact
   that `store_le_bytes` returns `a0 = dst + n` (auto-advancing the output cursor) and
   `a1 = val >>> (8 * n)` (yielding `w1 >>> 56` for Region 0 and `w1 >>> 40` for Region 1 for free!).
3. **Unified 171-node Region 0 loop** (`134` chain-like + `37` Merkle) with branchless `mid[i/64]`
   bit-120 packing in `ADDR_SMALL_LIMBS[0..2]` (`0x1800..0x1818`), reusing `a6 = 0x1800` for
   Region 2b, `ADDR_CTRS = a6 - 1936`, zero-limbs, and Region 3 store.
4. **Unified single-digit Horner loop** (`k = 180..0`, `16` insns vs `60` insns).
5. **Uniform 42 × 4 B Region 3 limb store** (`168` B into `[0x50, 0xb5a) ⊆ [0x50, 0xb60)`),
   eliminating the 3-byte tail special case.

Proves `golfPackSig_spec_cond` (`st ≤ 150000`, `cyc ≤ 200000`, exact `91,317` steps / `115,209` cycles).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfPackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigHorner
open ShrincsGolfCandidate.M167_2832.Machine.PackSigProof

set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 0: Compact 92-Instruction `CODE_golf_pack_sig` & `GolfPackSigCode`
    ============================================================================ -/

abbrev GOLF_PC_pack_sig : Word := 0x2f98#64

def CODE_golf_pack_sig : List (BitVec 32) := [
  0x00008f93#32, 0x05000513#32, 0x00002737#32, 0x80070813#32, 0xa0070893#32, 0x00083023#32, 0x00083423#32, 0x00083823#32,
  0x00700793#32, 0x00000693#32, 0x12800f6f#32, 0x08600293#32, 0x0256fa63#32, 0x0015f313#32, 0x00d31333#32, 0x0066d293#32,
  0x00329293#32, 0x005802b3#32, 0x0002b383#32, 0x0063e3b3#32, 0x0072b023#32, 0x0015d593#32, 0x01073283#32, 0x00729293#32,
  0x0055e5b3#32, 0x00369293#32, 0x005882b3#32, 0x04b2b823#32, 0x02070713#32, 0x00168693#32, 0x0ab00293#32, 0xfa56e6e3#32,
  0x87080713#32, 0x00088693#32, 0x02088313#32, 0x00073283#32, 0x0056b023#32, 0x00870713#32, 0x00868693#32, 0xfe66e8e3#32,
  0x00500793#32, 0x04888313#32, 0x0a800f6f#32, 0x00b6b023#32, 0x01070713#32, 0x00868693#32, 0xfe66e8e3#32, 0xf8070713#32,
  0x00400793#32, 0x08c00f6f#32, 0x00080713#32, 0x00800793#32, 0x08000f6f#32, 0x01083283#32, 0x0458b423#32, 0x00050693#32,
  0x16080313#32, 0x00073023#32, 0x00870713#32, 0xfe676ce3#32, 0x5a000713#32, 0x010007b7#32, 0x08500513#32, 0x07800293#32,
  0x00577c63#32, 0x08b00513#32, 0x05000293#32, 0x00577663#32, 0x00e782b3#32, 0xfb02b503#32, 0x00e882b3#32, 0x0002b583#32,
  0x9d0ff0ef#32, 0xff870713#32, 0xfc0758e3#32, 0x00068513#32, 0x00080713#32, 0x15080793#32, 0x00400613#32, 0x00073583#32,
  0x998ff0ef#32, 0x00870713#32, 0xfef76ae3#32, 0x000f8067#32, 0x00073583#32, 0x00800613#32, 0x980ff0ef#32, 0x00873583#32,
  0x00078613#32, 0x974ff0ef#32, 0x000f0067#32
]

theorem CODE_golf_pack_sig_length : CODE_golf_pack_sig.length = 91 := rfl

structure GolfPackSigCode (image : Image) : Prop where
  slb : CodeAt image SG_PC_store_le_bytes CODE_store_le_bytes
  mal : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32
  ps  : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig

/-! ### Generic `JAL` / `JALR` Steppers & Small Arithmetic Lemmas -/

private theorem gp_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rd : Reg) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL rd imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
  have hf : fetch image s = some (.base (.JAL rd imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL rd imm)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem gp_jr {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rs : Reg)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JALR .x0 rs 0#12)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 rs 0#12)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem gp_pc_ret_align (idx : Nat) :
    (GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64) &&& ~~~1#64 =
      GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
  have h4 : GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + 4#64 =
      GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h4]
  apply bv_and_not_one_of_even
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GOLF_PC_pack_sig]
  omega

private theorem gp_bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

private theorem gp_bit_or_shift (acc : Word) (b : Bool) (pos : Nat) (hpos : pos < 64)
    (hz : acc.getLsbD pos = false) :
    ∀ k < 64, (acc ||| (BitVec.ofNat 64 (if b then 1 else 0) <<< pos)).getLsbD k =
      if k = pos then b else acc.getLsbD k := by
  intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hkp : k = pos
  · subst hkp
    simp only [hz, Bool.false_or, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hk, decide_true,
      Bool.true_and, Bool.not_false]
    cases b <;> rfl
  · by_cases hlt : k < pos
    · simp [hkp, hlt]
    · have hgt : k - pos = (k - pos - 1) + 1 := by omega
      have h0 : (BitVec.ofNat 64 (if b then 1 else 0)).getLsbD (k - pos) = false := by
        rw [hgt]; cases b <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      simp [hkp, hlt, h0]

private theorem gp_ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32)]
    have hsplit : ∀ m, (l + FracCodec.ofLimbs rest * 2 ^ 32).testBit m =
        if m < 32 then l.testBit m else (FracCodec.ofLimbs rest).testBit (m - 32) := by
      intro m
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hm : m < 32
      · rw [if_pos hm]
        have hdiv : (l + FracCodec.ofLimbs rest * 2 ^ 32) / 2 ^ m =
            l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m) := by
          have hpow : (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have hev : (FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (32 - m) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod,
          show (l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = (l / 2 ^ m) % 2 by omega]
      · rw [if_neg hm]
        have hpow : (2 : Nat) ^ m = 2 ^ 32 * 2 ^ (m - 32) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hl, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit]
    cases k with
    | zero => simp [hb]
    | succ k' =>
      rw [if_neg (by omega), show 32 * (k' + 1) + b - 32 = 32 * k' + b by omega]
      exact ih hrest k' b (by simpa using hk) hb

private theorem gp_encodeSig_byte_r3 (p : ParsedSig) (ls : List Nat) (hlen : ls.length = 44)
    (hok : FracCodec.LimbsOK ls) (hval : FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p))
    (b : Nat) (hb : b < 166) :
    (encodeSig p).extractLsb' (8 * (2658 + b)) 8 =
      (BitVec.ofNat 64 (ls.getD (b / 4) 0)).extractLsb' (8 * (b % 4)) 8 := by
  have hl_lt : ls.getD (b / 4) 0 < 2 ^ 32 := by
    have hk : b / 4 < ls.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hok ls[b / 4] (List.getElem_mem hk)
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2658 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2658 + b) + bit < BIT_OFF_SMALL) by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2658 + b) + bit - BIT_OFF_SMALL = 32 * (b / 4) + (8 * (b % 4) + bit) by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← hval, gp_ofLimbs_testBit ls hok (b / 4) (8 * (b % 4) + bit) (by omega) (by omega),
    ← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : ls.getD (b / 4) 0 < 2 ^ 64)]

/-! ============================================================================
    SECTION 1: Extended `store_le_bytes` Spec (`a0`, `a1` Outputs) & `st_pair`
    ============================================================================ -/

private def gpSlbInit : List (BitVec 32) := CODE_store_le_bytes.take 1
private def gpSlbBody : List (BitVec 32) := (CODE_store_le_bytes.drop 2).take 3

shrincs_block gpSlbInitSym := symRun {} gpSlbInit 0x1000#64 4
shrincs_block gpSlbBodySym := symRun {} gpSlbBody 0x1000#64 6

private theorem gpSlbIndepInit : allPcIndep gpSlbInit = true := rfl
private theorem gpSlbIndepBody : allPcIndep gpSlbBody = true := rfl
private theorem gpSlbPresInit  : regFilePreserved storeLeBytesClob gpSlbInitSym.res.st.regs = true := rfl
private theorem gpSlbPresBody  : regFilePreserved storeLeBytesClob gpSlbBodySym.res.st.regs = true := rfl
private theorem gpSlbMemInit   : gpSlbInitSym.res.st.mem = [] := rfl
private theorem gpSlbMemBody   : gpSlbBodySym.res.st.mem = [] := rfl

private theorem gp_slb_loop {image : Image} {base : Word}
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
        t.getReg .x11 = val >>> (8 * n) ∧
        RegsPreserved storeLeBytesClob s t ∧
        (∀ i, k ≤ i → i < n → t.getByte (BitVec.ofNat 64 (ptr0 + i)) = val.extractLsb' (8 * i) 8) ∧
        (∀ a : Word, (∀ i, k ≤ i → i < n → a ≠ BitVec.ofNat 64 (ptr0 + i)) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ i, k ≤ i → i < n → wa ≠ alignToDword (BitVec.ofNat 64 (ptr0 + i))) → t.getMem wa = s.getMem wa) := by
  intro rem; induction rem with
  | zero =>
    intro k hkn s hpc hx5 hx10 hx11
    have hf_sb : fetch image s = some (.base (.SB .x10 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 1 0x00b50023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat (BitVec.ofNat 64 (ptr0 + k)) 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) gpSlbBody := by
      simpa [gpSlbBody] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc gpSlbBodySym gpSlbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, gpSlbBodySym.res, Oblig.all])
    set u2 := gpSlbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => rfl
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved gpSlbPresBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := hx5
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := hx10
    have hu1_11 : u1.getReg .x11 = val >>> (8 * k) := hx11
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by
      simp [BitVec.ult]
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil gpSlbMemBody u1 _
    refine ⟨u2, Steps.of_eq (hstSb.trans hstB) (by simp [gpSlbBodySym.res]) (by simp [gpSlbBodySym.res]),
      ?_, ?_, ?_, hreg1.sgComp hreg2, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_pc, gpSlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, gpSlbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_10, hadd1]
    · simp only [hu2, SymState.toState_getReg, gpSlbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * n by omega]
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
      rw [haddr]
      exact accessValid_of_nat (BitVec.ofNat 64 (ptr0 + k)) 1
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) gpSlbBody := by
      simpa [gpSlbBody] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc gpSlbBodySym gpSlbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, gpSlbBodySym.res, Oblig.all])
    set u2 := gpSlbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => rfl
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved gpSlbPresBody u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil gpSlbMemBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := hx5
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := hx10
    have hu1_11 : u1.getReg .x11 = val >>> (8 * k) := hx11
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu2, SymState.toState_pc, gpSlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu2_11 : u2.getReg .x11 = val >>> (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, gpSlbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    obtain ⟨t, hstT, htpc, ht10, ht11, hregT, hbytT, hbytOutT, hmemOutT⟩ := ih (k + 1) (by omega) u2 hu2pc
      (by simp [hu2, gpSlbBodySym.res, RegFile.get, E.eval, hu1_5])
      (by simp [hu2, gpSlbBodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1])
      hu2_11
    refine ⟨t, Steps.of_eq (hstSb.trans (hstB.trans hstT))
        (by simp [gpSlbBodySym.res]; omega) (by simp [gpSlbBodySym.res]; omega),
      htpc, ht10, ht11, hreg1.sgComp (hreg2.sgComp hregT), ?_, ?_, ?_⟩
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

private theorem gp_slb_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (2 + 4 * n) (2 + 4 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 n ∧
      t.getReg .x11 = val >>> (8 * n) ∧
      RegsPreserved storeLeBytesClob s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, (∀ i < n, wa ≠ alignToDword (ptr + BitVec.ofNat 64 i)) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image base gpSlbInit := by
    simpa [gpSlbInit] using CodeAt.sub hcode 0 1 (by decide)
  have hstI := symRun_reloc gpSlbInitSym gpSlbIndepInit hsubI s hpc
    (by simp [Result.obligs, gpSlbInitSym.res, Oblig.all])
  set u1 := gpSlbInitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu1, SymState.toState_pc, gpSlbInitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved storeLeBytesClob s u1 := SymState.regsPreserved gpSlbPresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gpSlbMemInit s _
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hadd_i : ∀ i, ptr + BitVec.ofNat 64 i = BitVec.ofNat 64 (ptr.toNat + i) := fun i => by
    conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _
  obtain ⟨u2, hstL, hu2pc, hu2_10, hu2_11, hregL, hbytL, hbytOutL, hmemOutL⟩ :=
    gp_slb_loop hcode ptr.toNat n hn8 hmem val (n - 1) 0 (by omega) u1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, gpSlbInitSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha2]
          conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, gpSlbInitSym.res, RegFile.get, E.eval, ha0, Nat.add_zero]
          exact hptr_eq)
      (by simp [hu1, gpSlbInitSym.res, RegFile.get, E.eval, ha1])
  have hret := Steps.of_ret hcode 5 rfl u2 hu2pc
  have hregAll := hregI.sgComp hregL
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans hret))
      (by simp [gpSlbInitSym.res]; omega) (by simp [gpSlbInitSym.res]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu2_10, hadd_i]
  · rw [MachineState.getReg_setPC, hu2_11]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro i hi; rw [hadd_i i]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hbytL i (Nat.zero_le _) hi
  · intro a ha
    have h1 := hbytOutL a (fun i _ hi => by rw [← hadd_i i]; exact ha i hi)
    unfold MachineState.getByte at h1 ⊢; rw [MachineState.getMem_setPC, h1, hmemI]
  · intro wa hwa; rw [MachineState.getMem_setPC, hmemOutL wa (fun i _ hi => by rw [← hadd_i i]; exact hwa i hi), hmemI]

private theorem gp_call_slb {image : Image} (hc : GolfPackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_golf_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hlo : 0x50 ≤ ptr.toNat) (hhi : ptr.toNat + n ≤ 0xb60)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (3 + 4 * n) (3 + 4 * n) t ∧
      t.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 n ∧
      t.getReg .x11 = val >>> (8 * n) ∧
      RegsPreserved (.x1 :: storeLeBytesClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  have hjal := gp_jal hc.ps idx w .x1 imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_store_le_bytes := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, ht10, ht11, htpr, hbyt, hbytOut, hmemOut⟩ :=
    gp_slb_spec hc.slb s1 hs1pc ptr val n hn1 hn8 (by omega)
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1) ((hs1r .x12 (by decide)).trans ha2)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), ?_, ht10, ht11, ?_, ?_, hbyt, fun a ha => ?_⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    exact gp_pc_ret_align idx
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ storeLeBytesClob := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb60) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

/-! ### Local `st_pair` Helper (`idx 85..91`) -/

private def gpSpA : List (BitVec 32) := (CODE_golf_pack_sig.drop 84).take 2
private def gpSpB : List (BitVec 32) := (CODE_golf_pack_sig.drop 87).take 2

shrincs_block gpSpASym := symRun {} gpSpA 0x1000#64 4
shrincs_block gpSpBSym := symRun {} gpSpB 0x1000#64 4

private theorem gpIndepSpA : allPcIndep gpSpA = true := rfl
private theorem gpIndepSpB : allPcIndep gpSpB = true := rfl
private theorem gpPresSpA  : regFilePreserved [.x11, .x12] gpSpASym.res.st.regs = true := rfl
private theorem gpPresSpB  : regFilePreserved [.x11, .x12] gpSpBSym.res.st.regs = true := rfl
private theorem gpMemSpA   : gpSpASym.res.st.mem = [] := rfl
private theorem gpMemSpB   : gpSpBSym.res.st.mem = [] := rfl

private def gpStPairClob : List Reg := [.x1, .x5, .x10, .x11, .x12, .x30]

private theorem gp_call_st_pair {image : Image} (hc : GolfPackSigCode image)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_golf_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x30 imm)))
    (htgt : GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = GOLF_PC_pack_sig + 0x150#64)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (dst src : Word) (hiLen : Nat) (hhi1 : 1 ≤ hiLen) (hhi8 : hiLen ≤ 8)
    (hlo : 0x50 ≤ dst.toNat) (hhi : dst.toNat + 8 + hiLen ≤ 0xb60)
    (hsrcLo : 0xb60 ≤ src.toNat) (hsrcHi : src.toNat + 16 ≤ MEMORY_BYTES) (hsrcAl : src.toNat % 8 = 0)
    (ha0 : s.getReg .x10 = dst) (ha4 : s.getReg .x14 = src)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 hiLen) :
    ∃ t : MachineState,
      Steps image s (12 + 4 * (8 + hiLen)) (12 + 4 * (8 + hiLen)) t ∧
      t.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = dst + BitVec.ofNat 64 (8 + hiLen) ∧
      t.getReg .x11 = s.getMem (src + 8#64) >>> (8 * hiLen) ∧
      RegsPreserved gpStPairClob s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ i < 8, t.getByte (dst + BitVec.ofNat 64 i) = (s.getMem src).extractLsb' (8 * i) 8) ∧
      (∀ i < hiLen, t.getByte (dst + BitVec.ofNat 64 (8 + i)) = (s.getMem (src + 8#64)).extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < 8 + hiLen, a ≠ dst + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := GOLF_PC_pack_sig
  have hsrc8N : (src + 8#64).toNat = src.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  -- 1. jal t5, st_pair
  have hjal := gp_jal hc.ps idx w .x30 imm hw hdec s hpc
  set s1 := (s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = base + 0x150#64 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x30 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1_30 : s1.getReg .x30 = base + BitVec.ofNat 64 (4 * idx) + 4#64 := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
  -- 2. gpSpA (`85..86`): ld a1, 0(a4); li a2, 8
  have hstA := symRun_reloc gpSpASym gpIndepSpA (CodeAt.sub hc.ps 84 2 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, gpSpASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1r .x14 (by decide), ha4, BitVec.add_zero]
        exact bgsAccessValid8 (by omega) hsrcAl)
  set s2 := gpSpASym.res.st.toState s1 (gpSpASym.res.pc.eval s1 + ((base + 0x150#64) - 0x1000#64))
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 86) := by
    rw [SymState.toState_pc]; dsimp only [gpSpASym.res, E.eval]
    exact bv_reloc_off base 0x150#64 0x1008#64 0x158#64 (by decide)
  have hs2pr1 : RegsPreserved [.x11, .x12] s1 s2 := regsPreserved_of_sym gpPresSpA s1 _
  have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemSpA s1 _
  -- 3. `87`: jal ra, slb (8 B)
  obtain ⟨s3, hstS1, hs3pc, hs3_10, _, hs3pr2, hs3m2, hs3b1, hs3bo1⟩ :=
    gp_call_slb hc 86 0x980ff0ef#32 0x1ff180#21 rfl rfl (by decide) s2 hs2pc
      dst (s.getMem src) 8 (by decide) (by decide) hlo (by omega)
      ((hs2pr1 .x10 (by simp)).trans ((hs1r .x10 (by decide)).trans ha0))
      (by rw [SymState.toState_getReg]; dsimp only [gpSpASym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs1r .x14 (by decide), ha4, hs1m])
      (by rw [SymState.toState_getReg]; rfl)
  -- 4. gpSpB (`88..89`): ld a1, 8(a4); mv a2, a5
  have hs3_14 : s3.getReg .x14 = src :=
    (hs3pr2 .x14 (by decide)).trans ((hs2pr1 .x14 (by simp)).trans ((hs1r .x14 (by decide)).trans ha4))
  have hs3_15 : s3.getReg .x15 = BitVec.ofNat 64 hiLen :=
    (hs3pr2 .x15 (by decide)).trans ((hs2pr1 .x15 (by simp)).trans ((hs1r .x15 (by decide)).trans ha5))
  have hs3_30 : s3.getReg .x30 = base + BitVec.ofNat 64 (4 * idx) + 4#64 :=
    (hs3pr2 .x30 (by decide)).trans ((hs2pr1 .x30 (by simp)).trans hs1_30)
  have hs3_src8 : s3.getMem (src + 8#64) = s.getMem (src + 8#64) := by
    rw [hs3m2 _ (fun r hr => by simp at hr; subst hr; right; omega), hs2m1, hs1m]
  have hstB := symRun_reloc gpSpBSym gpIndepSpB (CodeAt.sub hc.ps 87 2 (by decide)) s3 hs3pc
    (by dsimp only [Result.obligs, Oblig.all, gpSpBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_14]; exact bgsAccessValid8 (by omega) (by omega))
  set s4 := gpSpBSym.res.st.toState s3 (gpSpBSym.res.pc.eval s3 + ((base + 0x15c#64) - 0x1000#64))
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 89) := by
    rw [SymState.toState_pc]; dsimp only [gpSpBSym.res, E.eval]
    exact bv_reloc_off base 0x15c#64 0x1008#64 0x164#64 (by decide)
  have hs4pr3 : RegsPreserved [.x11, .x12] s3 s4 := regsPreserved_of_sym gpPresSpB s3 _
  have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemSpB s3 _
  -- 5. `90`: jal ra, slb (hiLen B)
  have hdst8N : (dst + 8#64).toNat = dst.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  obtain ⟨s5, hstS2, hs5pc, hs5_10, hs5_11, hs5pr4, hs5m4, hs5b2, hs5bo2⟩ :=
    gp_call_slb hc 89 0x974ff0ef#32 0x1ff174#21 rfl rfl (by decide) s4 hs4pc
      (dst + 8#64) (s.getMem (src + 8#64)) hiLen hhi1 hhi8 (by omega) (by omega)
      ((hs4pr3 .x10 (by simp)).trans hs3_10)
      (by rw [SymState.toState_getReg]; dsimp only [gpSpBSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [hs3_14, hs3_src8])
      (by rw [SymState.toState_getReg]; dsimp only [gpSpBSym.res, RegFile.get, E.eval, BinOp.eval]
          exact hs3_15)
  -- 6. `91`: jr t5
  have hjr := gp_jr hc.ps 90 0x000f0067#32 .x30 rfl rfl s5 hs5pc
  set t := s5.setPC (s5.getReg .x30 &&& ~~~1#64)
  have hs5_30 : s5.getReg .x30 = base + BitVec.ofNat 64 (4 * idx) + 4#64 :=
    (hs5pr4 .x30 (by decide)).trans ((hs4pr3 .x30 (by simp)).trans hs3_30)
  have hdstAdd : dst + 8#64 + BitVec.ofNat 64 hiLen = dst + BitVec.ofNat 64 (8 + hiLen) := by
    rw [BitVec.add_assoc]; congr 1; exact bv_ofNat_add 8 hiLen
  refine ⟨t, Steps.of_eq ((((hjal.trans hstA).trans hstS1).trans hstB).trans hstS2 |>.trans hjr)
      (by dsimp only [gpSpASym.res, gpSpBSym.res]; omega)
      (by dsimp only [gpSpASym.res, gpSpBSym.res]; omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [t, MachineState.setPC]; rw [hs5_30]; exact gp_pc_ret_align idx
  · dsimp only [t]; rw [MachineState.getReg_setPC, hs5_10, hdstAdd]
  · dsimp only [t]; rw [MachineState.getReg_setPC, hs5_11]
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]
    have hne30 : r ≠ .x30 := fun h => hr (by subst h; decide)
    have hnot1 : r ∉ [.x11, .x12] := fun h => hr (by revert h; cases r <;> decide)
    have hnot2 : r ∉ (.x1 :: storeLeBytesClob) := fun h => hr (by revert h; cases r <;> decide)
    rw [hs5pr4 r hnot2, hs4pr3 r hnot1, hs3pr2 r hnot2, hs2pr1 r hnot1, hs1r r hne30]
  · intro a ha; dsimp only [t]
    rw [MachineState.getMem_setPC, hs5m4 a ha, hs4m3 a, hs3m2 a ha, hs2m1 a, hs1m a]
  · intro i hi
    dsimp only [t]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]
    change s5.getByte (dst + BitVec.ofNat 64 i) = _
    rw [hs5bo2 _ (fun j hj heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
    unfold MachineState.getByte; rw [hs4m3]; exact hs3b1 i hi
  · intro i hi
    dsimp only [t]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]
    have heq : dst + BitVec.ofNat 64 (8 + i) = (dst + 8#64) + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc]; congr 1; exact (bv_ofNat_add 8 i).symm
    change s5.getByte (dst + BitVec.ofNat 64 (8 + i)) = _
    rw [heq]; exact hs5b2 i hi
  · intro a ha
    dsimp only [t]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]
    change s5.getByte a = s.getByte a
    rw [hs5bo2 a (fun j hj => by
      rw [BitVec.add_assoc, show (8#64 : Word) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) from bv_ofNat_add 8 j]
      exact ha (8 + j) (by omega))]
    unfold MachineState.getByte; rw [hs4m3]
    change s3.getByte a = s.getByte a
    rw [hs3bo1 a (fun j hj => ha j (by omega))]
    unfold MachineState.getByte; rw [hs2m1, hs1m]

/-! ============================================================================
    SECTION 2: Phase 0 (`0..9`) & Unified Region 0 Loop (`10..31`, 171 iters)
    ============================================================================ -/

private def gpInit   : List (BitVec 32) := CODE_golf_pack_sig.take 10
private def gpR0Chk  : List (BitVec 32) := (CODE_golf_pack_sig.drop 11).take 2
private def gpR0Mid  : List (BitVec 32) := (CODE_golf_pack_sig.drop 13).take 8
private def gpR0Hi   : List (BitVec 32) := (CODE_golf_pack_sig.drop 21).take 4
private def gpR0Tail : List (BitVec 32) := (CODE_golf_pack_sig.drop 25).take 7

shrincs_block gpInitSym   := symRun {} gpInit   0x1000#64 14
shrincs_block gpR0ChkSym  := symRun {} gpR0Chk  0x1000#64 4
shrincs_block gpR0MidSym  := symRun {} gpR0Mid  0x1000#64 12
shrincs_block gpR0HiSym   := symRun {} gpR0Hi   0x1000#64 6
shrincs_block gpR0TailSym := symRun {} gpR0Tail 0x1000#64 10

private theorem gpIndepInit   : allPcIndep gpInit   = true := rfl
private theorem gpIndepR0Chk  : allPcIndep gpR0Chk  = true := rfl
private theorem gpIndepR0Mid  : allPcIndep gpR0Mid  = true := rfl
private theorem gpIndepR0Hi   : allPcIndep gpR0Hi   = true := rfl
private theorem gpIndepR0Tail : allPcIndep gpR0Tail = true := rfl

private theorem gpPresInit   : regFilePreserved [.x10, .x13, .x14, .x15, .x16, .x17, .x31] gpInitSym.res.st.regs = true := rfl
private theorem gpPresR0Chk  : regFilePreserved [.x5] gpR0ChkSym.res.st.regs = true := rfl
private theorem gpPresR0Mid  : regFilePreserved [.x5, .x6, .x7] gpR0MidSym.res.st.regs = true := rfl
private theorem gpPresR0Hi   : regFilePreserved [.x5, .x11] gpR0HiSym.res.st.regs = true := rfl
private theorem gpPresR0Tail : regFilePreserved [.x5, .x13, .x14] gpR0TailSym.res.st.regs = true := rfl

private theorem gpMemR0Chk : gpR0ChkSym.res.st.mem = [] := rfl
private theorem gpMemR0Hi  : gpR0HiSym.res.st.mem = [] := rfl

/-- Bit-120 accumulator in `ADDR_SMALL_LIMBS[0..2]` (`0x1800, 0x1808, 0x1810`) after `n` nodes. -/
private def MidBitsAt (s : MachineState) (p : ParsedSig) (n : Nat) : Prop :=
  ∀ (w : Nat) (_hw : w < 3) (bit : Nat) (_hbit : bit < 64),
    (s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * w))).getLsbD bit =
      if hlt : 64 * w + bit < min n 134 then
        (p.chainLike ⟨64 * w + bit, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120
      else false

private theorem MidBitsAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {n : Nat}
    {rs : List (Nat × Nat)} (h : MidBitsAt s p n) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x1818 ≤ r.1 ∨ r.2 ≤ 0x1800) : MidBitsAt t p n := by
  intro w hw bit hbit
  rw [hm _ (fun r hr => by
    rcases hdisj r hr with h1 | h2 <;>
      (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega))]
  exact h w hw bit hbit

private theorem gp_init_spec {image : Image} (hc : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig) (p : ParsedSig) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = GOLF_PC_pack_sig + 0x28#64 ∧
      t.getReg .x31 = s.getReg .x1 ∧
      t.getReg .x10 = 0x50#64 ∧
      t.getReg .x13 = 0#64 ∧
      t.getReg .x14 = ADDR_NARR ∧
      t.getReg .x15 = 7#64 ∧
      t.getReg .x16 = ADDR_SMALL_LIMBS ∧
      t.getReg .x17 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x10, .x13, .x14, .x15, .x16, .x17, .x31] s t ∧
      MemEqOutside [(0x1800, 0x1818)] s t ∧
      MidBitsAt t p 0 := by
  set base := GOLF_PC_pack_sig
  have hst := symRun_reloc gpInitSym gpIndepInit (CodeAt.sub hc 0 10 (by decide)) s hpc (by trivial)
  set t := gpInitSym.res.st.toState s (gpInitSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hm : MemEqOutside [(0x1800, 0x1818)] s t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpInitSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  refine ⟨t, Steps.of_eq hst (by dsimp only [gpInitSym.res]) (by dsimp only [gpInitSym.res]),
    by rw [SymState.toState_pc]; dsimp only [gpInitSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1028#64 0x28#64 (by decide),
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    by rw [SymState.toState_getReg]; rfl,
    regsPreserved_of_sym gpPresInit s _, hm, ?_⟩
  intro w hw bit hbit
  have h0 : t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * w)) = 0#64 := by
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with rfl | rfl | rfl
    · rw [SymState.toState_getMem]; dsimp only [gpInitSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
        sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
        sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [gpInitSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
        sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [gpInitSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
  rw [h0]; simp

private theorem gp_r0_loop {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig) :
    ∀ (rem i : Nat), i + rem = 171 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0x28#64 →
      ParsedSigInMem s p →
      s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (15 * i) →
      s.getReg .x13 = BitVec.ofNat 64 i →
      s.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) →
      s.getReg .x15 = 7#64 →
      s.getReg .x16 = ADDR_SMALL_LIMBS →
      s.getReg .x17 = ADDR_SMALL_DIGS →
      SigBytesAt s p (15 * i) →
      MidBitsAt s p i →
      ∃ st t, Steps image s st st t ∧ st ≤ 100 * rem ∧
        t.pc = GOLF_PC_pack_sig + 0x80#64 ∧
        t.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2565 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x30] s t ∧
        MemEqOutside [(0x50, 0xb60), (0x1800, 0x1818), (0x1a50 + 8 * i, 0x1fa8)] s t ∧
        SigBytesAt t p 2565 ∧
        MidBitsAt t p 134 ∧
        (Encodable p → ∀ j, i ≤ j → j < 171 →
          t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + j))) =
            BitVec.ofNat 64 ((smallDigitsOf p).getD (10 + j) 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc hpm h10 h13 h14 h15 h16 h17 hsig hmid
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    set nd : Node := if hi : i < 134 then p.chainLike ⟨i, hi⟩ else p.merkle ⟨i - 134, by unfold N_MERKLE_UNCARRY; omega⟩
    have hndAt : NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * i)) nd := by
      dsimp only [nd]; split_ifs with hi
      · exact hpm.2.2.2.2.1 ⟨i, hi⟩
      · have h := hpm.2.2.2.2.2 ⟨i - 134, by unfold N_MERKLE_UNCARRY; omega⟩
        simpa [N_CHAIN_LIKE, show 134 + (i - 134) = i by omega] using h
    have hdstN : (0x50#64 + BitVec.ofNat 64 (15 * i)).toNat = 0x50 + 15 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsrcN : (ADDR_NARR + BitVec.ofNat 64 (32 * i)).toNat = 0x2000 + 32 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    -- 1. idx 10: jal t5, st_pair (8 + 7 = 15 B)
    obtain ⟨s1, hstP, hs1pc, hs1_10, hs1_11, hs1pr, hs1m, hs1b1, hs1b2, hs1bo⟩ :=
      gp_call_st_pair hc 10 0x12800f6f#32 0x000128#21 rfl rfl (by decide) s hpc
        (0x50#64 + BitVec.ofNat 64 (15 * i)) (ADDR_NARR + BitVec.ofNat 64 (32 * i)) 7 (by decide) (by decide)
        (by rw [hdstN]; omega) (by rw [hdstN]; omega)
        (by rw [hsrcN]; omega) (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
        h10 h14 h15
    have hs1_10' : s1.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (15 * (i + 1)) := by
      rw [hs1_10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_11' : s1.getReg .x11 = nodeLo1 nd >>> (56 : Nat) := by
      rw [hs1_11, hndAt.2.1]
    have hs1sig : SigBytesAt s1 p (15 * (i + 1)) := by
      intro k hk
      by_cases hk1 : k < 15 * i
      · rw [hs1bo _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        exact hsig k hk1
      · by_cases hk2 : k < 15 * i + 8
        · set b := k - 15 * i
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (15 * i)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs1b1 b (by omega), hndAt.1, show k = 15 * i + b by omega]
          dsimp only [nd]; split_ifs with hi
          · exact (encodeSig_byte_r0c_lo p i b hi (by omega)).symm
          · simpa [show 2010 + 15 * (i - 134) + b = 15 * i + b by omega] using
              (encodeSig_byte_r0m_lo p (i - 134) b (by omega) (by omega)).symm
        · set b := k - (15 * i + 8)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (15 * i)) + BitVec.ofNat 64 (8 + b) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs1b2 b (by omega), hndAt.2.1, show k = 15 * i + 8 + b by omega]
          dsimp only [nd]; split_ifs with hi
          · exact (encodeSig_byte_r0c_hi p i b hi (by omega)).symm
          · simpa [show 2010 + 15 * (i - 134) + 8 + b = 15 * i + 8 + b by omega] using
              (encodeSig_byte_r0m_hi p (i - 134) b (by omega) (by omega)).symm
    have hs1mid : MidBitsAt s1 p i :=
      hmid.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; right; decide)
    -- 2. idx 11..12: check i >= 134
    have hstC := symRun_reloc gpR0ChkSym gpIndepR0Chk (CodeAt.sub hc.ps 11 2 (by decide)) s1 hs1pc (by trivial)
    set s2 := gpR0ChkSym.res.st.toState s1 (gpR0ChkSym.res.pc.eval s1 + ((base + 0x2c#64) - 0x1000#64))
    have hs2pr1 : RegsPreserved [.x5] s1 s2 := regsPreserved_of_sym gpPresR0Chk s1 _
    have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemR0Chk s1 _
    have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 i := (hs2pr1 .x13 (by simp)).trans ((hs1pr .x13 (by decide)).trans h13)
    have hs2_14 : s2.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := (hs2pr1 .x14 (by simp)).trans ((hs1pr .x14 (by decide)).trans h14)
    have hs2_16 : s2.getReg .x16 = ADDR_SMALL_LIMBS := (hs2pr1 .x16 (by simp)).trans ((hs1pr .x16 (by decide)).trans h16)
    have hs2_11 : s2.getReg .x11 = nodeLo1 nd >>> (56 : Nat) := (hs2pr1 .x11 (by simp)).trans hs1_11'
    have hs2mid : MidBitsAt s2 p i := hs1mid.of_memEqOutside (rs := []) (fun a _ => hs2m1 a) (by simp)
    -- 3. Branch: chain (`i < 134`) vs merkle (`134 ≤ i`) → arrive at idx 25 (`+0x64`)
    have hbranch :
        ∃ stB s3, Steps image s2 stB stB s3 ∧ stB ≤ 12 ∧
          s3.pc = base + 0x64#64 ∧
          RegsPreserved [.x5, .x6, .x7, .x11] s2 s3 ∧
          MemEqOutside [(0x1800, 0x1818)] s2 s3 ∧
          MidBitsAt s3 p (i + 1) ∧
          (Encodable p → s3.getReg .x11 = BitVec.ofNat 64 ((smallDigitsOf p).getD (10 + i) 0)) := by
      by_cases hi134 : i < 134
      · have hs2pc : s2.pc = base + 0x34#64 := by
          rw [SymState.toState_pc]; dsimp only [gpR0ChkSym.res]
          rw [sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval]; rw [(hs1pr .x13 (by decide)).trans h13]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x2c#64 0x1008#64 0x34#64 (by decide)
        have hmidAddr : ADDR_SMALL_LIMBS + (((BitVec.ofNat 64 i >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64))) =
            ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i / 64)) := by
          apply congrArg (ADDR_SMALL_LIMBS + ·); apply BitVec.eq_of_toNat_eq
          rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
            BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : 8 * (i / 64) < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          omega
        have hmidN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i / 64))).toNat = 0x1800 + 8 * (i / 64) := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
        have hsrc16N : (ADDR_NARR + BitVec.ofNat 64 (32 * i) + 16#64).toNat = 0x2000 + 32 * i + 16 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
        have hstMid := symRun_reloc gpR0MidSym gpIndepR0Mid (CodeAt.sub hc.ps 13 8 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, gpR0MidSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [hs2_16, hs2_13, hmidAddr, BitVec.add_zero]
              exact bgsAccessValid8 (by rw [hmidN]; omega) (by rw [hmidN]; omega))
        set s2a := gpR0MidSym.res.st.toState s2 (gpR0MidSym.res.pc.eval s2 + ((base + 0x34#64) - 0x1000#64))
        have hs2apc : s2a.pc = base + 0x54#64 := by
          rw [SymState.toState_pc]; dsimp only [gpR0MidSym.res, E.eval]
          exact bv_reloc_off base 0x34#64 0x1020#64 0x54#64 (by decide)
        have hs2apr : RegsPreserved [.x5, .x6, .x7] s2 s2a := regsPreserved_of_sym gpPresR0Mid s2 _
        have hs2am : MemEqOutside [(0x1800, 0x1818)] s2 s2a := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpR0MidSym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs2_16, hs2_13, hmidAddr, BitVec.add_zero]
          intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hmidN] at h; omega)
        have hndEq : nd = p.chainLike ⟨i, hi134⟩ := by dsimp only [nd]; rw [dif_pos hi134]
        have hs2amid : MidBitsAt s2a p (i + 1) := by
          intro w hw bit hbit
          by_cases hwEq : w = i / 64
          · subst hwEq
            rw [SymState.toState_getMem]; dsimp only [gpR0MidSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs2_16, hs2_13, hmidAddr, BitVec.add_zero])]
            dsimp only [E.eval, BinOp.eval, Addr.eval]
            rw [hs2_16, hs2_13, hs2_11, hmidAddr, hndEq, node_bit120_word,
              bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]
            have hz : (s2.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i / 64)))).getLsbD (i % 64) = false := by
              rw [hs2mid (i / 64) (by omega) (i % 64) (Nat.mod_lt _ (by decide))]
              rw [dif_neg (by omega)]
            rw [gp_bit_or_shift _ _ (i % 64) (Nat.mod_lt _ (by decide)) hz bit hbit]
            by_cases hbi : bit = i % 64
            · subst hbi
              rw [if_pos rfl, dif_pos (by omega)]
              exact congrArg (fun x => (p.chainLike x).getLsbD 120) (Fin.ext (by dsimp only; omega))
            · rw [if_neg hbi, hs2mid (i / 64) (by omega) bit hbit]
              by_cases hlt : 64 * (i / 64) + bit < i
              · rw [dif_pos (by omega), dif_pos (by omega)]
              · rw [dif_neg (by omega), dif_neg (by omega)]
          · rw [SymState.toState_getMem]; dsimp only [gpR0MidSym.res]
            rw [sgMemEval_cons_ne (by
              dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs2_16, hs2_13, hmidAddr, BitVec.add_zero]
              intro heq; have := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS] at this; omega)]
            dsimp only [memEval]; rw [hs2mid w hw bit hbit]
            by_cases hlt : 64 * w + bit < i
            · rw [dif_pos (by omega), dif_pos (by omega)]
            · rw [dif_neg (by omega), dif_neg (by omega)]
        have hs2a_14 : s2a.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := (hs2apr .x14 (by simp)).trans hs2_14
        have hs2a_11 : s2a.getReg .x11 = nodeLo1 nd >>> 56 := (hs2apr .x11 (by simp)).trans hs2_11
        have hstHi := symRun_reloc gpR0HiSym gpIndepR0Hi (CodeAt.sub hc.ps 21 4 (by decide)) s2a hs2apc
          (by dsimp only [Result.obligs, Oblig.all, gpR0HiSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2a_14]; exact bgsAccessValid8 (by rw [hsrc16N]; omega) (by rw [hsrc16N]; omega))
        set s3 := gpR0HiSym.res.st.toState s2a (gpR0HiSym.res.pc.eval s2a + ((base + 0x54#64) - 0x1000#64))
        have hs3prH : RegsPreserved [.x5, .x11] s2a s3 := regsPreserved_of_sym gpPresR0Hi s2a _
        have hs3mH : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil gpMemR0Hi s2a _
        refine ⟨12, s3, Steps.of_eq (hstMid.trans hstHi)
            (by dsimp only [gpR0MidSym.res, gpR0HiSym.res]) (by dsimp only [gpR0MidSym.res, gpR0HiSym.res]), le_rfl,
          by rw [SymState.toState_pc]; dsimp only [gpR0HiSym.res, E.eval]; exact bv_reloc_off base 0x54#64 0x1010#64 0x64#64 (by decide),
          (hs2apr.sgWeaken (by decide)).sgComp (hs3prH.sgWeaken (by decide)),
          fun a ha => (hs3mH a).trans (hs2am a ha),
          fun w hw bit hbit => by rw [hs3mH]; exact hs2amid w hw bit hbit, ?_⟩
        intro _
        rw [SymState.toState_getReg]; dsimp only [gpR0HiSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [hs2a_11, hs2a_14, hs2am _ (fun r hr => by simp at hr; subst hr; right; rw [hsrc16N]; omega),
          hs2m1, hs1m _ (fun r hr => by simp at hr; subst hr; right; rw [hsrc16N]; omega),
          hndAt.2.2, show (1#64 : Word).toNat % 64 = 1 from rfl, show (7#64 : Word).toNat % 64 = 7 from rfl]
        have hsh57 : (nodeLo1 nd >>> (56 : Nat)) >>> (1 : Nat) = nodeLo1 nd >>> (57 : Nat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul]
        rw [hsh57, node_hiDig_chain nd, hndEq, (smallDigitsOf_getD_eq p).2.2.1 i hi134]
      · have hs2pc : s2.pc = base + 0x64#64 := by
          rw [SymState.toState_pc]; dsimp only [gpR0ChkSym.res]
          rw [sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval]; rw [(hs1pr .x13 (by decide)).trans h13]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x2c#64 0x1038#64 0x64#64 (by decide)
        refine ⟨0, s2, Steps.refl s2, by omega, hs2pc, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
        · intro w hw bit hbit
          rw [hs2mid w hw bit hbit]; split_ifs <;> first | rfl | omega
        · intro hp
          have hndEq : nd = p.merkle ⟨i - 134, by unfold N_MERKLE_UNCARRY; omega⟩ := by
            dsimp only [nd]; rw [dif_neg hi134]
          rw [hs2_11, hndEq, node_hiDig_merkle (hp.2.2.2.2.2 ⟨i - 134, by unfold N_MERKLE_UNCARRY; omega⟩)]
          congr 1; rw [show 10 + i = 144 + (i - 134) by omega, (smallDigitsOf_getD_eq p).2.2.2 (i - 134) (by omega)]
    obtain ⟨stB, s3, hstB, hstBLe, hs3pc, hs3pr2, hs3m2, hs3mid, hs3_11⟩ := hbranch
    have hs3pr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x30] s s3 :=
      (hs1pr.sgWeaken (by decide)).sgComp ((hs2pr1.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide)))
    have hs3m : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1818)] s s3 :=
      (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
        (fun a ha => (hs3m2 a (fun r hr => ha r (List.mem_cons_of_mem _ hr))).trans (hs2m1 a))
    -- 4. idx 25..31: store digs[10 + i] & advance
    have hdigAddr : ADDR_SMALL_DIGS + (BitVec.ofNat 64 i <<< ((3#64 : Word).toNat % 64)) + 80#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i)) := by
      rw [BitVec.add_assoc]; apply congrArg (ADDR_SMALL_DIGS + ·); apply BitVec.eq_of_toNat_eq
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hdigN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))).toNat = 0x1a50 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 i := (hs3pr2 .x13 (by simp)).trans hs2_13
    have hs3_14 : s3.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * i) := (hs3pr2 .x14 (by simp)).trans hs2_14
    have hs3_17 : s3.getReg .x17 = ADDR_SMALL_DIGS := (hs3pr .x17 (by decide)).trans h17
    have hstT := symRun_reloc gpR0TailSym gpIndepR0Tail (CodeAt.sub hc.ps 25 7 (by decide)) s3 hs3pc
      (by dsimp only [Result.obligs, Oblig.all, gpR0TailSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs3_17, hs3_13, hdigAddr]
          exact bgsAccessValid8 (by rw [hdigN]; omega) (by rw [hdigN]; omega))
    set s4 := gpR0TailSym.res.st.toState s3 (gpR0TailSym.res.pc.eval s3 + ((base + 0x64#64) - 0x1000#64))
    have hs4pr3 : RegsPreserved [.x5, .x13, .x14] s3 s4 := regsPreserved_of_sym gpPresR0Tail s3 _
    have hs4pr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x30] s s4 :=
      (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
    have hs4m3 : MemEqOutside [(0x1a50 + 8 * i, 0x1a50 + 8 * i + 8)] s3 s4 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpR0TailSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs3_17, hs3_13, hdigAddr]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hdigN] at h; omega)
    have hs4m : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1818), (0x1a50 + 8 * i, 0x1a50 + 8 * i + 8)] s s4 :=
      (hs3m.sgWeaken (fun r hr => by
        simp at hr; rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
        (hs4m3.sgWeaken (fun r hr => by
          simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩))
    have hs4_10 : s4.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (15 * (i + 1)) :=
      (hs4pr3 .x10 (by simp)).trans ((hs3pr2 .x10 (by simp)).trans ((hs2pr1 .x10 (by simp)).trans hs1_10'))
    have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
      rw [SymState.toState_getReg]; dsimp only [gpR0TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs3_13]; exact bv_ofNat_add i 1
    have hs4_14 : s4.getReg .x14 = ADDR_NARR + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpR0TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs3_14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs4sig : SigBytesAt s4 p (15 * (i + 1)) :=
      ((hs1sig.of_memEqOutside (by omega) (rs := []) (fun a _ => hs2m1 a) (by simp)).of_memEqOutside (by omega) hs3m2
        (fun r hr => by simp at hr; subst hr; left; decide)).of_memEqOutside (by omega) hs4m3
        (fun r hr => by simp at hr; subst hr; left; omega)
    have hs4mid : MidBitsAt s4 p (i + 1) :=
      hs3mid.of_memEqOutside hs4m3 (fun r hr => by simp at hr; subst hr; left; omega)
    have hs4_dig : Encodable p → s4.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (10 + i) 0) := fun hp => by
      rw [SymState.toState_getMem]; dsimp only [gpR0TailSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs3_17, hs3_13, hdigAddr])]
      exact hs3_11 hp
    have hstStep := ((hstP.trans hstC).trans hstB).trans hstT
    cases rem' with
    | zero =>
      have hi170 : i = 170 := by omega
      have hs4pc : s4.pc = base + 0x80#64 := by
        rw [SymState.toState_pc]; dsimp only [gpR0TailSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_13, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x64#64 0x101c#64 0x80#64 (by decide)
      refine ⟨_, s4, hstStep, by dsimp only [gpR0ChkSym.res, gpR0TailSym.res]; omega,
        hs4pc, by rw [hs4_10, hi170], hs4pr,
        hs4m.sgWeaken (fun r hr => by
          simp at hr; rcases hr with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩),
        by simpa [hi170] using hs4sig,
        by intro w hw bit hbit; rw [hs4mid w hw bit hbit]; split_ifs <;> first | rfl | omega,
        fun hp j hj1 hj2 => by have hji : j = i := (by omega); rw [hji]; exact hs4_dig hp⟩
    | succ rem'' =>
      have hs4pc : s4.pc = base + 0x28#64 := by
        rw [SymState.toState_pc]; dsimp only [gpR0TailSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_13, bv_ofNat_add]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x64#64 0xfc4#64 0x28#64 (by decide)
      have hs4pm : ParsedSigInMem s4 p := hpm.of_memEqOutside hs4m
        (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; right; decide; right; omega)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht10, htpr4, htm4, htsig, htmid, htdigs⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4pc hs4pm hs4_10 hs4_13 hs4_14
          ((hs4pr .x15 (by decide)).trans h15) ((hs4pr .x16 (by decide)).trans h16)
          ((hs4pr .x17 (by decide)).trans h17) hs4sig hs4mid
      refine ⟨_, t, hstStep.trans hstR, by dsimp only [gpR0ChkSym.res, gpR0TailSym.res]; omega,
        htpc, ht10, hs4pr.sgComp htpr4,
        (hs4m.sgWeaken (fun r hr => by
          simp at hr; rcases hr with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩)).trans
          (htm4.sgWeaken (fun r hr => by
            simp at hr; rcases hr with rfl | rfl | rfl
            · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, le_rfl⟩)),
        htsig, htmid, fun hp j hj1 hj2 => by
          by_cases hji : j = i
          · subst hji
            rw [htm4 _ (fun r hr => by
              simp at hr; rcases hr with rfl | rfl | rfl
              · right; rw [hdigN]; omega
              · right; rw [hdigN]; omega
              · left; rw [hdigN]; omega)]
            exact hs4_dig hp
          · exact htdigs hp j (by omega) hj2⟩

/-! ============================================================================
    SECTION 3: Phase 2 (`ctrs_loop` `32..39`, `r1_loop` `40..46`, Region 2 `47..55`)
    ============================================================================ -/

private def gpCtrsInit : List (BitVec 32) := (CODE_golf_pack_sig.drop 32).take 3
private def gpCtrsBody : List (BitVec 32) := (CODE_golf_pack_sig.drop 35).take 5
private def gpR1Init   : List (BitVec 32) := (CODE_golf_pack_sig.drop 40).take 2
private def gpR1Tail   : List (BitVec 32) := (CODE_golf_pack_sig.drop 43).take 4
private def gpR2A      : List (BitVec 32) := (CODE_golf_pack_sig.drop 47).take 2
private def gpR2B      : List (BitVec 32) := (CODE_golf_pack_sig.drop 50).take 2
private def gpR2C      : List (BitVec 32) := (CODE_golf_pack_sig.drop 53).take 3

shrincs_block gpCtrsInitSym := symRun {} gpCtrsInit 0x1000#64 6
shrincs_block gpCtrsBodySym := symRun {} gpCtrsBody 0x1000#64 8
shrincs_block gpR1InitSym   := symRun {} gpR1Init   0x1000#64 4
shrincs_block gpR1TailSym   := symRun {} gpR1Tail   0x1000#64 6
shrincs_block gpR2ASym      := symRun {} gpR2A      0x1000#64 4
shrincs_block gpR2BSym      := symRun {} gpR2B      0x1000#64 4
shrincs_block gpR2CSym      := symRun {} gpR2C      0x1000#64 6

private theorem gpIndepCtrsInit : allPcIndep gpCtrsInit = true := rfl
private theorem gpIndepCtrsBody : allPcIndep gpCtrsBody = true := rfl
private theorem gpIndepR1Init   : allPcIndep gpR1Init   = true := rfl
private theorem gpIndepR1Tail   : allPcIndep gpR1Tail   = true := rfl
private theorem gpIndepR2A      : allPcIndep gpR2A      = true := rfl
private theorem gpIndepR2B      : allPcIndep gpR2B      = true := rfl
private theorem gpIndepR2C      : allPcIndep gpR2C      = true := rfl

private theorem gpPresCtrsInit : regFilePreserved [.x6, .x13, .x14] gpCtrsInitSym.res.st.regs = true := rfl
private theorem gpPresCtrsBody : regFilePreserved [.x5, .x13, .x14] gpCtrsBodySym.res.st.regs = true := rfl
private theorem gpPresR1Init   : regFilePreserved [.x6, .x15] gpR1InitSym.res.st.regs = true := rfl
private theorem gpPresR1Tail   : regFilePreserved [.x13, .x14] gpR1TailSym.res.st.regs = true := rfl
private theorem gpPresR2A      : regFilePreserved [.x14, .x15] gpR2ASym.res.st.regs = true := rfl
private theorem gpPresR2B      : regFilePreserved [.x14, .x15] gpR2BSym.res.st.regs = true := rfl
private theorem gpPresR2C      : regFilePreserved [.x5, .x13] gpR2CSym.res.st.regs = true := rfl

private theorem gpMemCtrsInit : gpCtrsInitSym.res.st.mem = [] := rfl
private theorem gpMemR1Init   : gpR1InitSym.res.st.mem = [] := rfl
private theorem gpMemR2A      : gpR2ASym.res.st.mem = [] := rfl
private theorem gpMemR2B      : gpR2BSym.res.st.mem = [] := rfl

private theorem gp_ctrs_loop {image : Image} (hc : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig)
    (p : ParsedSig) :
    ∀ (rem l : Nat), l + rem = 4 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0x8c#64 →
      ParsedSigInMem s p →
      s.getReg .x14 = ADDR_CTRS + BitVec.ofNat 64 (8 * l) →
      s.getReg .x13 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * l) →
      s.getReg .x6  = ADDR_SMALL_DIGS + 32#64 →
      ∃ t, Steps image s (5 * rem) (5 * rem) t ∧
        t.pc = GOLF_PC_pack_sig + 0xa0#64 ∧
        t.getReg .x14 = ADDR_CARRY_REM ∧
        t.getReg .x13 = ADDR_SMALL_DIGS + 32#64 ∧
        RegsPreserved [.x5, .x13, .x14] s t ∧
        MemEqOutside [(0x1a00 + 8 * l, 0x1a20)] s t ∧
        (∀ j, l ≤ j → j < 4 → t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * j)) =
          BitVec.ofNat 64 ((smallDigitsOf p).getD j 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro l hlrem _ s hpc hpm h14 h13 h6
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    have hsrcN : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
    have hdstN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * l)).toNat = 0x1a00 + 8 * l := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hst := symRun_reloc gpCtrsBodySym gpIndepCtrsBody (CodeAt.sub hc 35 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, gpCtrsBodySym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h14, h13]; simp only [BitVec.add_zero]
          exact ⟨bgsAccessValid8 (by rw [hdstN]; omega) (by rw [hdstN]; omega),
                 bgsAccessValid8 (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)⟩)
    set s1 := gpCtrsBodySym.res.st.toState s (gpCtrsBodySym.res.pc.eval s + ((base + 0x8c#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x13, .x14] s s1 := regsPreserved_of_sym gpPresCtrsBody s _
    have hs1m : MemEqOutside [(0x1a00 + 8 * l, 0x1a00 + 8 * l + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpCtrsBodySym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h13, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hdstN] at h; omega)
    have hs1_14 : s1.getReg .x14 = ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpCtrsBodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_13 : s1.getReg .x13 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (l + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpCtrsBodySym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h13, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_dig : s1.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * l)) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD l 0) := by
      rw [SymState.toState_getMem]; dsimp only [gpCtrsBodySym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h13, BitVec.add_zero])]
      dsimp only [E.eval, Addr.eval]; rw [h14, hpm.2.2.1 ⟨l, by omega⟩, (smallDigitsOf_getD_eq p).1 l (by omega)]
    cases rem' with
    | zero =>
      have hl3 : l = 3 := by omega
      have hs1pc : s1.pc = base + 0xa0#64 := by
        rw [SymState.toState_pc]; dsimp only [gpCtrsBodySym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h13, h6]; simp [BitVec.ult, ADDR_SMALL_DIGS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x8c#64 0x1014#64 0xa0#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [gpCtrsBodySym.res]) (by dsimp only [gpCtrsBodySym.res]),
        hs1pc, by rw [hs1_14, hl3]; decide, by rw [hs1_13, hl3], hs1pr,
        hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩),
        fun j hj1 hj2 => by have hjl : j = l := (by omega); rw [hjl]; exact hs1_dig⟩
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x8c#64 := by
        rw [SymState.toState_pc]; dsimp only [gpCtrsBodySym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h13, h6]; simp [BitVec.ult, ADDR_SMALL_DIGS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x8c#64 0x1000#64 0x8c#64 (by decide)
      have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
        (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
        (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; right; omega)
      obtain ⟨t, hst2, htpc, ht14, ht13, htpr, htm2, htdigs⟩ :=
        ih (l + 1) (by omega) (by omega) s1 hs1pc hs1pm hs1_14 hs1_13 ((hs1pr .x6 (by simp)).trans h6)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [gpCtrsBodySym.res]; omega) (by dsimp only [gpCtrsBodySym.res]; omega),
        htpc, ht14, ht13, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro j hj1 hj2
      by_cases hjl : j = l
      · subst hjl; rw [htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hdstN]; omega)]; exact hs1_dig
      · exact htdigs j (by omega) hj2

private theorem gp_r1_loop {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig) :
    ∀ (rem c : Nat), c + rem = 5 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0xa8#64 →
      ParsedSigInMem s p →
      s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2565 + 13 * c) →
      s.getReg .x14 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) →
      s.getReg .x13 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c)) →
      s.getReg .x15 = 5#64 →
      s.getReg .x6  = ADDR_SMALL_DIGS + 72#64 →
      (Encodable p → SigBytesAt s p (2565 + 13 * c)) →
      ∃ st t, Steps image s st st t ∧ st ≤ 80 * rem ∧
        t.pc = GOLF_PC_pack_sig + 0xbc#64 ∧
        t.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2630 ∧
        t.getReg .x14 = ADDR_CARRY_REM + 80#64 ∧
        RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x30] s t ∧
        MemEqOutside [(0x50, 0xb60), (0x1a20 + 8 * c, 0x1a48)] s t ∧
        (Encodable p → SigBytesAt t p 2630) ∧
        (Encodable p → ∀ k, c ≤ k → k < 5 →
          t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + k))) =
            BitVec.ofNat 64 ((smallDigitsOf p).getD (4 + k) 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro c hcrem _ s hpc hpm h10 h14 h13 h15 h6 hsig
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    have hdstN : (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)).toNat = 0x50 + 2565 + 13 * c := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsrcN : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)).toNat = 0x1090 + 16 * c := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
    have hdigN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c))).toNat = 0x1a20 + 8 * c := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    -- 1. idx 42: jal t5, st_pair (8 + 5 = 13 B)
    obtain ⟨s1, hstP, hs1pc, hs1_10, hs1_11, hs1pr, hs1m, hs1b1, hs1b2, hs1bo⟩ :=
      gp_call_st_pair hc 42 0x0a800f6f#32 0x0000a8#21 rfl rfl (by decide) s hpc
        (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)) (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)) 5 (by decide) (by decide)
        (by rw [hdstN]; omega) (by rw [hdstN]; omega)
        (by rw [hsrcN]; omega) (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
        h10 h14 h15
    have hs1_10' : s1.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2565 + 13 * (c + 1)) := by
      rw [hs1_10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1sig : Encodable p → SigBytesAt s1 p (2565 + 13 * (c + 1)) := fun hp => by
      have hremLt : p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ < 2 ^ 128 := ps_carryRem_lt hp c (by omega)
      intro k hk
      by_cases hk1 : k < 2565 + 13 * c
      · rw [hs1bo _ (fun b hb heq => by
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        exact hsig hp k hk1
      · by_cases hk2 : k < 2565 + 13 * c + 8
        · set b := k - (2565 + 13 * c)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)) + BitVec.ofNat 64 b := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs1b1 b (by omega), (hpm.2.2.2.1 ⟨c, by unfold N_CARRY_TOTAL; omega⟩).1,
            show k = 2565 + 13 * c + b by omega]
          exact (encodeSig_byte_r1_lo p c b (by omega) (by omega)).symm
        · set b := k - (2565 + 13 * c + 8)
          have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2565 + 13 * c)) + BitVec.ofNat 64 (8 + b) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hkeq, hs1b2 b (by omega), (hpm.2.2.2.1 ⟨c, by unfold N_CARRY_TOTAL; omega⟩).2,
            show k = 2565 + 13 * c + 8 + b by omega]
          exact (encodeSig_byte_r1_hi p c b (by omega) (by omega) hremLt).symm
    -- 2. idx 43..46: sd a1, 0(a3); addi a4,16; addi a3,8; bltu a3, t1
    have hs1_13 : s1.getReg .x13 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c)) := (hs1pr .x13 (by decide)).trans h13
    have hs1_14 : s1.getReg .x14 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) := (hs1pr .x14 (by decide)).trans h14
    have hs1_6  : s1.getReg .x6  = ADDR_SMALL_DIGS + 72#64 := (hs1pr .x6 (by decide)).trans h6
    have hstT := symRun_reloc gpR1TailSym gpIndepR1Tail (CodeAt.sub hc.ps 43 4 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, gpR1TailSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_13, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hdigN]; omega) (by rw [hdigN]; omega))
    set s2 := gpR1TailSym.res.st.toState s1 (gpR1TailSym.res.pc.eval s1 + ((base + 0xac#64) - 0x1000#64))
    have hs2pr1 : RegsPreserved [.x13, .x14] s1 s2 := regsPreserved_of_sym gpPresR1Tail s1 _
    have hs2pr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x30] s s2 :=
      (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m1 : MemEqOutside [(0x1a20 + 8 * c, 0x1a20 + 8 * c + 8)] s1 s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpR1TailSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [hs1_13, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hdigN] at h; omega)
    have hs2m : MemEqOutside [(0x50, 0xb60), (0x1a20 + 8 * c, 0x1a20 + 8 * c + 8)] s s2 :=
      (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
        (hs2m1.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
    have hs2_14 : s2.getReg .x14 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (c + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpR1TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs1_14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs2_13 : s2.getReg .x13 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + (c + 1))) := by
      rw [SymState.toState_getReg]; dsimp only [gpR1TailSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs1_13, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs2_dig : Encodable p → s2.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c))) =
        BitVec.ofNat 64 ((smallDigitsOf p).getD (4 + c) 0) := fun hp => by
      have hremLt : p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ < 2 ^ 128 := ps_carryRem_lt hp c (by omega)
      rw [SymState.toState_getMem]; dsimp only [gpR1TailSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_13, BitVec.add_zero])]
      dsimp only [E.eval]
      rw [hs1_11, (hpm.2.2.2.1 ⟨c, by unfold N_CARRY_TOTAL; omega⟩).2, bv_srli_toNat,
        bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul hremLt),
        Nat.div_div_eq_div_mul, (smallDigitsOf_getD_eq p).2.1 c (by omega)]
      rfl
    have hs2sig : Encodable p → SigBytesAt s2 p (2565 + 13 * (c + 1)) := fun hp =>
      (hs1sig hp).of_memEqOutside (by omega) hs2m1 (fun r hr => by simp at hr; subst hr; left; omega)
    cases rem' with
    | zero =>
      have hc4 : c = 4 := by omega
      have hs2pc : s2.pc = base + 0xbc#64 := by
        rw [SymState.toState_pc]; dsimp only [gpR1TailSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs1_13, hs1_6]; simp [BitVec.ult, ADDR_SMALL_DIGS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xac#64 0x1010#64 0xbc#64 (by decide)
      refine ⟨_, s2, hstP.trans hstT, by dsimp only [gpR1TailSym.res]; omega,
        hs2pc, by rw [(hs2pr1 .x10 (by simp)).trans hs1_10', hc4], by rw [hs2_14, hc4], hs2pr,
        hs2m.sgWeaken (fun r hr => by
          simp at hr; rcases hr with rfl | rfl
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩),
        fun hp => by simpa [hc4] using hs2sig hp,
        fun hp k hk1 hk2 => by have hkc : k = c := (by omega); rw [hkc]; exact hs2_dig hp⟩
    | succ rem'' =>
      have hs2pc : s2.pc = base + 0xa8#64 := by
        rw [SymState.toState_pc]; dsimp only [gpR1TailSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs1_13, hs1_6]; simp [BitVec.ult, ADDR_SMALL_DIGS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xac#64 0xffc#64 0xa8#64 (by decide)
      have hs2pm : ParsedSigInMem s2 p := hpm.of_memEqOutside hs2m
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; omega)
        (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; omega)
      obtain ⟨stR, t, hstR, hstRLe, htpc, ht10, ht14, htpr2, htm2, htsig, htdigs⟩ :=
        ih (c + 1) (by omega) (by omega) s2 hs2pc hs2pm ((hs2pr1 .x10 (by simp)).trans hs1_10')
          hs2_14 hs2_13 ((hs2pr .x15 (by decide)).trans h15) ((hs2pr .x6 (by decide)).trans h6) hs2sig
      refine ⟨_, t, (hstP.trans hstT).trans hstR, by dsimp only [gpR1TailSym.res]; omega,
        htpc, ht10, ht14, hs2pr.sgComp htpr2,
        (hs2m.sgWeaken (fun r hr => by
          simp at hr; rcases hr with rfl | rfl
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by
            simp at hr; rcases hr with rfl | rfl
            · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)),
        htsig, fun hp k hk1 hk2 => by
          by_cases hkc : k = c
          · subst hkc
            rw [htm2 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hdigN]; omega; left; rw [hdigN]; omega)]
            exact hs2_dig hp
          · exact htdigs hp k (by omega) hk2⟩

private theorem gp_mid2_eq_dig9 (p : ParsedSig) (w : Word)
    (hw : ∀ k < 64, w.getLsbD k = if _ : k < 6 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false) :
    w = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
  have h := mid7_word_eq p w hw
  have hrlt : p.r.toNat < 2 ^ 96 := p.r.isLt
  have hrshr : BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) >>> (32 : Nat) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : p.r.toNat / 2 ^ 64 < 2 ^ 32)]
    rfl
  rw [hrshr, show (((0#64 : Word) &&& 1#64) <<< (6 : Nat)) = 0#64 from rfl, BitVec.or_zero] at h
  exact h

/-- Combined Phases 0–2 (`idx 0..55`): emits Regions 0–2 (`2,658` B) and populates `SmallDigsAt`. -/
private theorem gp_fields_spec {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig) (hpm : ParsedSigInMem s p) :
    ∃ st t, Steps image s st st t ∧ st ≤ 18000 ∧
      t.pc = GOLF_PC_pack_sig + 0xe0#64 ∧
      t.getReg .x31 = s.getReg .x1 ∧
      t.getReg .x13 = 0x50#64 + BitVec.ofNat 64 2658 ∧
      t.getReg .x14 = ADDR_SMALL_LIMBS ∧
      t.getReg .x16 = ADDR_SMALL_LIMBS ∧
      t.getReg .x17 = ADDR_SMALL_DIGS ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x50, 0xb60), (0x1800, 0x1818), (0x1a00, 0x1fa8)] s t ∧
      (Encodable p → SigBytesAt t p 2658) ∧
      (Encodable p → SmallDigsAt t p) := by
  set base := GOLF_PC_pack_sig
  -- Phase 0 (`0..9`)
  obtain ⟨s1, hst0, hs1pc, hs1_31, hs1_10, hs1_13, hs1_14, hs1_15, hs1_16, hs1_17, hs1pr, hs1m, hs1mid⟩ :=
    gp_init_spec hc.ps s hpc p
  have hs1pm : ParsedSigInMem s1 p := hpm.of_memEqOutside hs1m
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; right; decide)
  -- Phase 1 (`10..31`): Region 0 (171 nodes)
  obtain ⟨st1, s2, hst1, hst1Le, hs2pc, hs2_10, hs2pr1, hs2m1, hs2sig, hs2mid, hs2digs⟩ :=
    gp_r0_loop hc p 171 0 rfl (by decide) s1 hs1pc hs1pm
      hs1_10 hs1_13 (by simpa using hs1_14) hs1_15 hs1_16 hs1_17 (fun _ hk => by omega) hs1mid
  have hs2_16 : s2.getReg .x16 = ADDR_SMALL_LIMBS := (hs2pr1 .x16 (by decide)).trans hs1_16
  have hs2_17 : s2.getReg .x17 = ADDR_SMALL_DIGS  := (hs2pr1 .x17 (by decide)).trans hs1_17
  have hs2_31 : s2.getReg .x31 = s.getReg .x1     := (hs2pr1 .x31 (by decide)).trans hs1_31
  have hs2pm : ParsedSigInMem s2 p := hs1pm.of_memEqOutside hs2m1
    (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; left; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; right; decide; right; decide; right; decide)
  -- Phase 2a (`32..39`): ctrs_loop (rHt[0..3] -> digs[0..3])
  have hstCI := symRun_reloc gpCtrsInitSym gpIndepCtrsInit (CodeAt.sub hc.ps 32 3 (by decide)) s2 hs2pc (by trivial)
  set s2a := gpCtrsInitSym.res.st.toState s2 (gpCtrsInitSym.res.pc.eval s2 + ((base + 0x80#64) - 0x1000#64))
  have hs2apc : s2a.pc = base + 0x8c#64 := by
    rw [SymState.toState_pc]; dsimp only [gpCtrsInitSym.res, E.eval]
    exact bv_reloc_off base 0x80#64 0x100c#64 0x8c#64 (by decide)
  have hs2apr : RegsPreserved [.x6, .x13, .x14] s2 s2a := regsPreserved_of_sym gpPresCtrsInit s2 _
  have hs2am : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil gpMemCtrsInit s2 _
  obtain ⟨s3, hstC, hs3pc, hs3_14, hs3_13, hs3pr2, hs3m2, hs3digs⟩ :=
    gp_ctrs_loop hc.ps p 4 0 rfl (by decide) s2a hs2apc
      (hs2pm.of_memEqOutside (rs := []) (fun a _ => hs2am a) (by simp) (by simp) (by simp) (by simp))
      (by rw [SymState.toState_getReg]; dsimp only [gpCtrsInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2_16]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [gpCtrsInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2_17]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [gpCtrsInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2_17])
  have hs3pr : RegsPreserved [.x5, .x6, .x13, .x14] s2 s3 :=
    (hs2apr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  have hs3m : MemEqOutside [(0x1a00, 0x1a20)] s2 s3 := fun a ha => (hs3m2 a (by simpa using ha)).trans (hs2am a)
  have hs3_10 : s3.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2565 := (hs3pr .x10 (by simp)).trans hs2_10
  have hs3_16 : s3.getReg .x16 = ADDR_SMALL_LIMBS := (hs3pr .x16 (by simp)).trans hs2_16
  have hs3_17 : s3.getReg .x17 = ADDR_SMALL_DIGS  := (hs3pr .x17 (by simp)).trans hs2_17
  have hs3_31 : s3.getReg .x31 = s.getReg .x1     := (hs3pr .x31 (by simp)).trans hs2_31
  have hs3sig : SigBytesAt s3 p 2565 := hs2sig.of_memEqOutside (by decide) hs3m (fun r hr => by simp at hr; subst hr; left; decide)
  have hs3mid : MidBitsAt s3 p 134 := hs2mid.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; left; decide)
  have hs3pm : ParsedSigInMem s3 p := hs2pm.of_memEqOutside hs3m
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; left; decide)
    (fun r hr => by simp at hr; subst hr; left; decide) (fun r hr => by simp at hr; subst hr; right; decide)
  -- Phase 2b (`40..46`): r1_loop (5 carry rems + digs[4..8])
  have hstR1I := symRun_reloc gpR1InitSym gpIndepR1Init (CodeAt.sub hc.ps 40 2 (by decide)) s3 hs3pc (by trivial)
  set s3a := gpR1InitSym.res.st.toState s3 (gpR1InitSym.res.pc.eval s3 + ((base + 0xa0#64) - 0x1000#64))
  have hs3apc : s3a.pc = base + 0xa8#64 := by
    rw [SymState.toState_pc]; dsimp only [gpR1InitSym.res, E.eval]
    exact bv_reloc_off base 0xa0#64 0x1008#64 0xa8#64 (by decide)
  have hs3apr : RegsPreserved [.x6, .x15] s3 s3a := regsPreserved_of_sym gpPresR1Init s3 _
  have hs3am : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemR1Init s3 _
  obtain ⟨stR1, s4, hstR1, hstR1Le, hs4pc, hs4_10, hs4_14, hs4pr3, hs4m3, hs4sig, hs4digs⟩ :=
    gp_r1_loop hc p 5 0 rfl (by decide) s3a hs3apc
      (hs3pm.of_memEqOutside (rs := []) (fun a _ => hs3am a) (by simp) (by simp) (by simp) (by simp))
      ((hs3apr .x10 (by simp)).trans hs3_10) ((hs3apr .x14 (by simp)).trans (by simpa using hs3_14))
      ((hs3apr .x13 (by simp)).trans (by simpa using hs3_13))
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [gpR1InitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_17])
      (fun _ => hs3sig.of_memEqOutside (by decide) (rs := []) (fun a _ => hs3am a) (by simp))
  have hs4pr : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x30] s3 s4 :=
    (hs3apr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
  have hs4m : MemEqOutside [(0x50, 0xb60), (0x1a20, 0x1a48)] s3 s4 :=
    fun a ha => (hs4m3 a (by simpa using ha)).trans (hs3am a)
  have hs4_16 : s4.getReg .x16 = ADDR_SMALL_LIMBS := (hs4pr .x16 (by decide)).trans hs3_16
  have hs4_17 : s4.getReg .x17 = ADDR_SMALL_DIGS  := (hs4pr .x17 (by decide)).trans hs3_17
  have hs4_31 : s4.getReg .x31 = s.getReg .x1     := (hs4pr .x31 (by decide)).trans hs3_31
  have hs4mid : MidBitsAt s4 p 134 :=
    hs3mid.of_memEqOutside hs4m (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
  have hs4pm : ParsedSigInMem s4 p := hs3pm.of_memEqOutside hs4m
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; left; decide)
    (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; decide; right; decide)
  -- Phase 2c (`47..55`): r (12 B) + mid128 (16 B) + digs[9] = mid[2] + a3 = a0
  have hstR2A := symRun_reloc gpR2ASym gpIndepR2A (CodeAt.sub hc.ps 47 2 (by decide)) s4 hs4pc (by trivial)
  set s5 := gpR2ASym.res.st.toState s4 (gpR2ASym.res.pc.eval s4 + ((base + 0xbc#64) - 0x1000#64))
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 49) := by
    rw [SymState.toState_pc]; dsimp only [gpR2ASym.res, E.eval]
    exact bv_reloc_off base 0xbc#64 0x1008#64 0xc4#64 (by decide)
  have hs5pr4 : RegsPreserved [.x14, .x15] s4 s5 := regsPreserved_of_sym gpPresR2A s4 _
  have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil gpMemR2A s4 _
  obtain ⟨s6, hstR2S1, hs6pc, hs6_10, _, hs6pr5, hs6m5, hs6b1, hs6b2, hs6bo⟩ :=
    gp_call_st_pair hc 49 0x08c00f6f#32 0x00008c#21 rfl rfl (by decide) s5 hs5pc
      (0x50#64 + BitVec.ofNat 64 2630) ADDR_R97 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ((hs5pr4 .x10 (by simp)).trans hs4_10)
      (by rw [SymState.toState_getReg]; dsimp only [gpR2ASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs4_14]; decide)
      (by rw [SymState.toState_getReg]; rfl)
  have hs6_10' : s6.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2642 := by rw [hs6_10]; decide
  have hs6pr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x30] s4 s6 :=
    (hs5pr4.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide))
  have hs6m : MemEqOutside [(0x50, 0xb60)] s4 s6 := fun a ha => (hs6m5 a ha).trans (hs5m4 a)
  have hs6sig : Encodable p → SigBytesAt s6 p 2642 := fun hp => by
    intro k hk
    by_cases hk1 : k < 2630
    · rw [hs6bo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      unfold MachineState.getByte; rw [hs5m4]; exact hs4sig hp k hk1
    · by_cases hk2 : k < 2638
      · set b := k - 2630
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2630) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs6b1 b (by omega), hs5m4, hs4pm.1, show k = 2630 + b by omega]
        exact (encodeSig_byte_r2_rlo p b (by omega)).symm
      · set b := k - 2638
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2630) + BitVec.ofNat 64 (8 + b) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs6b2 b (by omega), hs5m4, hs4pm.2.1, show k = 2638 + b by omega]
        exact (encodeSig_byte_r2_rhi p b (by omega)).symm
  have hs6mid : MidBitsAt s6 p 134 := hs4mid.of_memEqOutside hs6m (fun r hr => by simp at hr; subst hr; right; decide)
  have hstR2B := symRun_reloc gpR2BSym gpIndepR2B (CodeAt.sub hc.ps 50 2 (by decide)) s6 hs6pc (by trivial)
  set s7 := gpR2BSym.res.st.toState s6 (gpR2BSym.res.pc.eval s6 + ((base + 0xc8#64) - 0x1000#64))
  have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 52) := by
    rw [SymState.toState_pc]; dsimp only [gpR2BSym.res, E.eval]
    exact bv_reloc_off base 0xc8#64 0x1008#64 0xd0#64 (by decide)
  have hs7pr6 : RegsPreserved [.x14, .x15] s6 s7 := regsPreserved_of_sym gpPresR2B s6 _
  have hs7m6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil gpMemR2B s6 _
  have hs7_14 : s7.getReg .x14 = ADDR_SMALL_LIMBS := by
    rw [SymState.toState_getReg]; dsimp only [gpR2BSym.res, RegFile.get, E.eval, BinOp.eval]
    exact (hs6pr .x16 (by decide)).trans hs4_16
  obtain ⟨s8, hstR2S2, hs8pc, hs8_10, _, hs8pr7, hs8m7, hs8b1, hs8b2, hs8bo⟩ :=
    gp_call_st_pair hc 52 0x08000f6f#32 0x000080#21 rfl rfl (by decide) s7 hs7pc
      (0x50#64 + BitVec.ofNat 64 2642) ADDR_SMALL_LIMBS 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ((hs7pr6 .x10 (by simp)).trans hs6_10') hs7_14 (by rw [SymState.toState_getReg]; rfl)
  have hs8_10' : s8.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2658 := by rw [hs8_10]; decide
  have hs8pr : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x30] s4 s8 :=
    hs6pr.sgComp ((hs7pr6.sgWeaken (by decide)).sgComp (hs8pr7.sgWeaken (by decide)))
  have hs8m : MemEqOutside [(0x50, 0xb60)] s4 s8 :=
    hs6m.trans (fun a ha => (hs8m7 a ha).trans (hs7m6 a))
  have hs8sig : Encodable p → SigBytesAt s8 p 2658 := fun hp => by
    intro k hk
    by_cases hk1 : k < 2642
    · rw [hs8bo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
      unfold MachineState.getByte; rw [hs7m6]; exact hs6sig hp k hk1
    · by_cases hk2 : k < 2650
      · set b := k - 2642
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2642) + BitVec.ofNat 64 b := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs8b1 b (by omega), hs7m6, show k = 2642 + 8 * 0 + b by omega]
        exact (encodeSig_byte_r2_mid p (s6.getMem ADDR_SMALL_LIMBS) 0 b (Or.inl rfl) (by omega)
          (fun bit hbit => by
            have hm := hs6mid 0 (by decide) bit hbit
            simpa [show min 134 134 = 134 by rfl, show bit < 134 by omega] using hm)).symm
      · set b := k - 2650
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 2642) + BitVec.ofNat 64 (8 + b) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs8b2 b (by omega), hs7m6, show k = 2642 + 8 * 1 + b by omega]
        exact (encodeSig_byte_r2_mid p (s6.getMem (ADDR_SMALL_LIMBS + 8#64)) 1 b (Or.inr rfl) (by omega)
          (fun bit hbit => by
            have hm := hs6mid 1 (by decide) bit hbit
            simpa [show min 134 134 = 134 by rfl, show 64 + bit < 134 by omega] using hm)).symm
  have hs8_14 : s8.getReg .x14 = ADDR_SMALL_LIMBS := (hs8pr7 .x14 (by decide)).trans hs7_14
  have hs8_16 : s8.getReg .x16 = ADDR_SMALL_LIMBS := (hs8pr .x16 (by decide)).trans hs4_16
  have hs8_17 : s8.getReg .x17 = ADDR_SMALL_DIGS  := (hs8pr .x17 (by decide)).trans hs4_17
  have hs8mid : MidBitsAt s8 p 134 := hs4mid.of_memEqOutside hs8m (fun r hr => by simp at hr; subst hr; right; decide)
  have hstR2C := symRun_reloc gpR2CSym gpIndepR2C (CodeAt.sub hc.ps 53 3 (by decide)) s8 hs8pc
    (by dsimp only [Result.obligs, Oblig.all, gpR2CSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs8_16, hs8_17]; decide)
  set t := gpR2CSym.res.st.toState s8 (gpR2CSym.res.pc.eval s8 + ((base + 0xd4#64) - 0x1000#64))
  have htpr8 : RegsPreserved [.x5, .x13] s8 t := regsPreserved_of_sym gpPresR2C s8 _
  have htm8 : MemEqOutside [(0x1a48, 0x1a50)] s8 t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpR2CSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]; rw [hs8_17]; intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp [ADDR_SMALL_DIGS] at h)
  have htdig9 : t.getMem (ADDR_SMALL_DIGS + 72#64) = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
    rw [SymState.toState_getMem]; dsimp only [gpR2CSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8_17])]
    dsimp only [E.eval, Addr.eval]; rw [hs8_16]
    exact gp_mid2_eq_dig9 p (s8.getMem (ADDR_SMALL_LIMBS + 16#64))
      (fun k hk => by
        have hm := hs8mid 2 (by decide) k hk
        simpa [show min 134 134 = 134 by rfl, show 64 * 2 + k < 134 ↔ k < 6 by omega] using hm)
  -- Combine MemEqOutside
  have hm4t : MemEqOutside [(0x50, 0xb60), (0x1a48, 0x1a50)] s4 t :=
    (hs8m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
      (htm8.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
  have hmAll : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1818), (0x1a00, 0x1fa8)] s t :=
    ((((hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)).trans
      (hs2m1.sgWeaken (fun r hr => by
        simp at hr; rcases hr with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by decide, le_rfl⟩))).trans
      (hs3m.sgWeaken (fun r hr => by
        simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by decide⟩))).trans
      (hs4m.sgWeaken (fun r hr => by
        simp at hr; rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by decide, by decide⟩))).trans
      (hm4t.sgWeaken (fun r hr => by
        simp at hr; rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by decide, by decide⟩))
  have hprAll : RegsPreserved callerClob s t :=
    (((((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
      (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide))).sgComp
      (hs8pr.sgWeaken (by decide))).sgComp (htpr8.sgWeaken (by decide))
  refine ⟨_, t, ((((((((hst0.trans hst1).trans hstCI).trans hstC).trans hstR1I).trans hstR1).trans hstR2A).trans hstR2S1).trans hstR2B).trans (hstR2S2.trans hstR2C),
    by dsimp only [gpCtrsInitSym.res, gpR1InitSym.res, gpR2ASym.res, gpR2BSym.res, gpR2CSym.res]; omega,
    by rw [SymState.toState_pc]; dsimp only [gpR2CSym.res, E.eval]; exact bv_reloc_off base 0xd4#64 0x100c#64 0xe0#64 (by decide),
    (htpr8 .x31 (by simp)).trans ((hs8pr .x31 (by decide)).trans hs4_31),
    by rw [SymState.toState_getReg]; dsimp only [gpR2CSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs8_10',
    (htpr8 .x14 (by simp)).trans hs8_14,
    (htpr8 .x16 (by simp)).trans hs8_16,
    (htpr8 .x17 (by simp)).trans hs8_17,
    hprAll, hmAll,
    fun hp => (hs8sig hp).of_memEqOutside (by decide) htm8 (fun r hr => by simp at hr; subst hr; left; decide),
    ?_⟩
  intro hp k hk; unfold SMALL_DIGITS at hk
  have hkN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  by_cases h4 : k < 4
  · rw [hm4t _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega),
      hs4m _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega)]
    exact hs3digs k (Nat.zero_le _) h4
  · by_cases h9 : k < 9
    · rw [hm4t _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; left; rw [hkN]; omega)]
      simpa [show 4 + (k - 4) = k by omega] using hs4digs hp (k - 4) (Nat.zero_le _) (by omega)
    · by_cases heq9 : k = 9
      · subst heq9; exact htdig9
      · rw [hm4t _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; right; rw [hkN]; omega),
          hs4m _ (fun r hr => by simp at hr; rcases hr with rfl | rfl; right; rw [hkN]; omega; right; rw [hkN]; omega),
          hs3m _ (fun r hr => by simp at hr; subst hr; right; rw [hkN]; omega)]
        simpa [show 10 + (k - 10) = k by omega] using hs2digs hp (k - 10) (Nat.zero_le _) (by omega)

/-! ============================================================================
    SECTION 4: Phase 3 (`zlimbs_loop` `56..59`) & Phase 4 (Horner `60..75`)
    ============================================================================ -/

private def gpZInit  : List (BitVec 32) := (CODE_golf_pack_sig.drop 56).take 1
private def gpZLoop  : List (BitVec 32) := (CODE_golf_pack_sig.drop 57).take 3
private def gpHInit  : List (BitVec 32) := (CODE_golf_pack_sig.drop 60).take 2
private def gpHGe15  : List (BitVec 32) := (CODE_golf_pack_sig.drop 62).take 3
private def gpHGe10  : List (BitVec 32) := (CODE_golf_pack_sig.drop 65).take 3
private def gpHLt10  : List (BitVec 32) := (CODE_golf_pack_sig.drop 68).take 2
private def gpHLoad  : List (BitVec 32) := (CODE_golf_pack_sig.drop 70).take 2
private def gpHStep  : List (BitVec 32) := (CODE_golf_pack_sig.drop 73).take 2

shrincs_block gpZInitSym := symRun {} gpZInit 0x1000#64 4
shrincs_block gpZLoopSym := symRun {} gpZLoop 0x1000#64 6
shrincs_block gpHInitSym := symRun {} gpHInit 0x1000#64 6
shrincs_block gpHGe15Sym := symRun {} gpHGe15 0x1000#64 6
shrincs_block gpHGe10Sym := symRun {} gpHGe10 0x1000#64 6
shrincs_block gpHLt10Sym := symRun {} gpHLt10 0x1000#64 4
shrincs_block gpHLoadSym := symRun {} gpHLoad 0x1000#64 4
shrincs_block gpHStepSym := symRun {} gpHStep 0x1000#64 4

private theorem gpIndepZInit : allPcIndep gpZInit = true := rfl
private theorem gpIndepZLoop : allPcIndep gpZLoop = true := rfl
private theorem gpIndepHInit : allPcIndep gpHInit = true := rfl
private theorem gpIndepHGe15 : allPcIndep gpHGe15 = true := rfl
private theorem gpIndepHGe10 : allPcIndep gpHGe10 = true := rfl
private theorem gpIndepHLt10 : allPcIndep gpHLt10 = true := rfl
private theorem gpIndepHLoad : allPcIndep gpHLoad = true := rfl
private theorem gpIndepHStep : allPcIndep gpHStep = true := rfl

private theorem gpPresZInit : regFilePreserved [.x6] gpZInitSym.res.st.regs = true := rfl
private theorem gpPresZLoop : regFilePreserved [.x14] gpZLoopSym.res.st.regs = true := rfl
private theorem gpPresHInit : regFilePreserved [.x14, .x15] gpHInitSym.res.st.regs = true := rfl
private theorem gpPresHGe15 : regFilePreserved [.x5, .x10] gpHGe15Sym.res.st.regs = true := rfl
private theorem gpPresHGe10 : regFilePreserved [.x5, .x10] gpHGe10Sym.res.st.regs = true := rfl
private theorem gpPresHLt10 : regFilePreserved [.x5, .x10] gpHLt10Sym.res.st.regs = true := rfl
private theorem gpPresHLoad : regFilePreserved [.x5, .x11] gpHLoadSym.res.st.regs = true := rfl
private theorem gpPresHStep : regFilePreserved [.x14] gpHStepSym.res.st.regs = true := rfl

private theorem gpMemZInit : gpZInitSym.res.st.mem = [] := rfl
private theorem gpMemHInit : gpHInitSym.res.st.mem = [] := rfl
private theorem gpMemHGe15 : gpHGe15Sym.res.st.mem = [] := rfl
private theorem gpMemHGe10 : gpHGe10Sym.res.st.mem = [] := rfl
private theorem gpMemHLt10 : gpHLt10Sym.res.st.mem = [] := rfl
private theorem gpMemHLoad : gpHLoadSym.res.st.mem = [] := rfl
private theorem gpMemHStep : gpHStepSym.res.st.mem = [] := rfl

private theorem gp_zlimbs_loop {image : Image} (hc : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig) :
    ∀ (rem k : Nat), k + rem = 44 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0xe4#64 →
      s.getReg .x14 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6  = ADDR_SMALL_LIMBS + 352#64 →
      ∃ t, Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = GOLF_PC_pack_sig + 0xf0#64 ∧
        RegsPreserved [.x14] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t ∧
        (∀ i, k ≤ i → i < 44 → t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = 0#64) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro k hkrem _ s hpc h14 h6
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc gpZLoopSym gpIndepZLoop (CodeAt.sub hc 57 3 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, gpZLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h14, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := gpZLoopSym.res.st.toState s (gpZLoopSym.res.pc.eval s + ((base + 0xe4#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x14] s s1 := regsPreserved_of_sym gpPresZLoop s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [gpZLoopSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h14, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hs1_0 : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = 0#64 := by
      rw [SymState.toState_getMem]; dsimp only [gpZLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h14, BitVec.add_zero])]; rfl
    have hs1_14 : s1.getReg .x14 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpZLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rem' with
    | zero =>
      have hk43 : k = 43 := by omega
      have hs1pc : s1.pc = base + 0xf0#64 := by
        rw [SymState.toState_pc]; dsimp only [gpZLoopSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h14, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xe4#64 0x100c#64 0xf0#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [gpZLoopSym.res]) (by dsimp only [gpZLoopSym.res]),
        hs1pc, hs1pr, hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩),
        fun i hi1 hi2 => by have hik : i = k := (by omega); rw [hik]; exact hs1_0⟩
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0xe4#64 := by
        rw [SymState.toState_pc]; dsimp only [gpZLoopSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h14, h6]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xe4#64 0x1000#64 0xe4#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, ht0⟩ := ih (k + 1) (by omega) (by omega) s1 hs1pc hs1_14 ((hs1pr .x6 (by simp)).trans h6)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [gpZLoopSym.res]; omega) (by dsimp only [gpZLoopSym.res]; omega),
        htpc, hs1pr.sgComp htpr,
        (hs1m.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; rw [htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega)]; exact hs1_0
      · exact ht0 i (by omega) hi2

private theorem gp_zlimbs_spec {image : Image} (hc : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + 0xe0#64)
    (h14 : s.getReg .x14 = ADDR_SMALL_LIMBS) (h16 : s.getReg .x16 = ADDR_SMALL_LIMBS) :
    ∃ t, Steps image s 133 133 t ∧
      t.pc = GOLF_PC_pack_sig + 0xf0#64 ∧
      RegsPreserved [.x6, .x14] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t (List.replicate 44 0) ∧
      FracCodec.ofLimbs (List.replicate 44 0) = 0 := by
  set base := GOLF_PC_pack_sig
  have hstI := symRun_reloc gpZInitSym gpIndepZInit (CodeAt.sub hc 56 1 (by decide)) s hpc (by trivial)
  set s1 := gpZInitSym.res.st.toState s (gpZInitSym.res.pc.eval s + ((base + 0xe0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xe4#64 := by
    rw [SymState.toState_pc]; dsimp only [gpZInitSym.res, E.eval]
    exact bv_reloc_off base 0xe0#64 0x1004#64 0xe4#64 (by decide)
  have hs1pr : RegsPreserved [.x6] s s1 := regsPreserved_of_sym gpPresZInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil gpMemZInit s _
  obtain ⟨t, hstL, htpc, htpr, htm, ht0⟩ := gp_zlimbs_loop hc 44 0 rfl (by decide) s1 hs1pc
    ((hs1pr .x14 (by simp)).trans (by simpa using h14))
    (by rw [SymState.toState_getReg]; dsimp only [gpZInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h16])
  have hrep0 : FracCodec.ofLimbs (List.replicate 44 0) = 0 := by decide
  refine ⟨t, Steps.of_eq (hstI.trans hstL) (by dsimp only [gpZInitSym.res]) (by dsimp only [gpZInitSym.res]),
    htpc, (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
    fun a ha => (htm a (by simpa using ha)).trans (hs1m a),
    ⟨by simp, fun x hx => by simp at hx; subst hx; decide, fun i hi => by
      rw [ht0 i (Nat.zero_le _) hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]⟩, hrep0⟩

/-! ### Pure Mixed-Radix Helpers & Unified Single-Digit Horner Loop (`60..75`) -/

private def gpTailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

private theorem gp_smallRadList_getD :
    (∀ k < 10, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 1388725) ∧
    (∀ k, 10 ≤ k → k < 15 → smallRadList.getD k 0 = 139) ∧
    (∀ k, 15 ≤ k → k < 181 → smallRadList.getD k 0 = 133) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 10 < 5 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 10 < 5 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 10) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 10 < 5) by omega, ↓reduceIte]
    by_cases h144 : k < 144
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 10 - 5 < 129 by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 10 - 5 < 129 by omega, ↓reduceIte, Option.getD_some, HI_A]
    · rw [hget]; simp only [List.length_replicate, N_CHAINS, show ¬ (k - 10 - 5 < 129) by omega, ↓reduceIte]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_MERKLE_UNCARRY, show k - 10 - 5 - 129 < 37 by omega, ↓reduceIte, Option.getD_some, HI_A]

private theorem gp_smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

private theorem gp_smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [gp_smallDigitsOf_len hp]; exact hk)

private theorem gp_tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    gpTailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * gpTailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [gp_smallDigitsOf_len hp]; exact hk
  unfold gpTailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

private theorem gp_tailVal_181 (p : ParsedSig) : gpTailVal p 181 = 0 := by
  unfold gpTailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

private theorem gp_tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
    gpTailVal p k < 2 ^ (8 * SMALL_BYTES) := by
  have hsub : ∀ {rs xs : List Nat}, FracCodec.valid rs xs = true →
      ∀ j ≤ rs.length, FracCodec.encode (rs.drop j) (xs.drop j) < (rs.drop j).prod ∧
        (rs.drop j).prod ≤ rs.prod := by
    intro rs xs hv; induction rs generalizing xs with
    | nil => cases xs with
      | nil => intro j hj; simp at hj; subst hj; simp
      | cons _ _ => simp [FracCodec.valid] at hv
    | cons r rs ih => cases xs with
      | nil => simp [FracCodec.valid] at hv
      | cons x xs =>
        obtain ⟨hx, hv'⟩ := FracCodec.valid_cons.mp hv
        intro j hj
        cases j with
        | zero => exact ⟨FracCodec.encode_lt (FracCodec.valid_cons.mpr ⟨hx, hv'⟩), le_rfl⟩
        | succ j' =>
          obtain ⟨h1, h2⟩ := ih hv' j' (by simpa using hj)
          refine ⟨h1, le_trans h2 ?_⟩
          rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hsub (smallDigitsOf_valid hp) k (by rw [smallRadList_length]; exact hk)
  exact lt_trans (lt_of_lt_of_le h1.1 h1.2) smallRadList_prod_lt

private theorem gp_call_muladd {image : Image} (hc : GolfPackSigCode image)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44))
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * 72))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps image s 403 535 t ∧
      t.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  have hjal := gp_jal hc.ps 72 0x9d0ff0ef#32 .x1 0x1ff1d0#21 rfl rfl s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1ff1d0#21)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc]; decide
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec hc.mal D carry ls hD hcarry s1 hs1pc
    ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
    ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
  have hsp := FracCodec.mulAddLimbs32_spec D ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 D ls carry).1, t,
    Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a), htls, hsp⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    exact gp_pc_ret_align 72
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ [.x5, .x6, .x7, .x28, .x29] := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]

private theorem gp_call_muladd_any {image : Image} (hc : GolfPackSigCode image)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * 72)) :
    ∃ t : MachineState,
      Steps image s 403 535 t ∧
      t.pc = GOLF_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t := by
  have hjal := gp_jal hc.ps 72 0x9d0ff0ef#32 .x1 0x1ff1d0#21 rfl rfl s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1ff1d0#21)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc]; decide
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm⟩ := muladdLimbs32_steps_any hc.mal s1 hs1pc
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), ?_, ?_, fun a ha => (htm a ha).trans (hs1m a)⟩
  · rw [htpc]; dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    exact gp_pc_ret_align 72
  · intro r hr
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    have hnot : r ∉ [.x5, .x6, .x7, .x28, .x29] := fun h => hr (List.mem_cons_of_mem _ h)
    rw [htpr r hnot, hs1r r hne1]

/-- Radix-selection block (`idx 63..70`) arriving at `h_do` (`idx 71 = +0x11c`). -/
private theorem gp_horner_rad {image : Image} (hc : CodeAt image GOLF_PC_pack_sig CODE_golf_pack_sig)
    (k : Nat) (hk : k < 181) (s : MachineState)
    (hpc : s.pc = GOLF_PC_pack_sig + 0xf8#64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (8 * k))
    (h15 : s.getReg .x15 = 0x1000000#64) :
    ∃ st s1, Steps image s st st s1 ∧ st ≤ 8 ∧
      s1.pc = GOLF_PC_pack_sig + 0x118#64 ∧
      RegsPreserved [.x5, .x10] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) ∧
      (RodataAt s → s1.getReg .x10 = BitVec.ofNat 64 (smallRadList.getD k 0)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := GOLF_PC_pack_sig
  have hst1 := symRun_reloc gpHGe15Sym gpIndepHGe15 (CodeAt.sub hc 62 3 (by decide)) s hpc (by trivial)
  set u1 := gpHGe15Sym.res.st.toState s (gpHGe15Sym.res.pc.eval s + ((base + 0xf8#64) - 0x1000#64))
  have hu1pr : RegsPreserved [.x5, .x10] s u1 := regsPreserved_of_sym gpPresHGe15 s _
  have hu1m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gpMemHGe15 s _
  by_cases hk15 : 15 ≤ k
  · have hu1pc : u1.pc = base + 0x118#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHGe15Sym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [h14]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xf8#64 0x1020#64 0x118#64 (by decide)
    refine ⟨3, u1, Steps.of_eq hst1 (by dsimp only [gpHGe15Sym.res]) (by dsimp only [gpHGe15Sym.res]), by omega,
      hu1pc, hu1pr, hu1m, fun _ => ?_⟩
    rw [gp_smallRadList_getD.2.2 k hk15 hk]; rw [SymState.toState_getReg]; rfl
  · have hu1pc : u1.pc = base + 0x104#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHGe15Sym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [h14]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xf8#64 0x100c#64 0x104#64 (by decide)
    have hst2 := symRun_reloc gpHGe10Sym gpIndepHGe10 (CodeAt.sub hc 65 3 (by decide)) u1 hu1pc (by trivial)
    set u2 := gpHGe10Sym.res.st.toState u1 (gpHGe10Sym.res.pc.eval u1 + ((base + 0x104#64) - 0x1000#64))
    have hu2pr : RegsPreserved [.x5, .x10] u1 u2 := regsPreserved_of_sym gpPresHGe10 u1 _
    have hu2m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil gpMemHGe10 u1 _
    by_cases hk10 : 10 ≤ k
    · have hu2pc : u2.pc = base + 0x118#64 := by
        rw [SymState.toState_pc]; dsimp only [gpHGe10Sym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval]; rw [(hu1pr .x14 (by simp)).trans h14]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x104#64 0x1014#64 0x118#64 (by decide)
      refine ⟨6, u2, Steps.of_eq (hst1.trans hst2) (by dsimp only [gpHGe15Sym.res, gpHGe10Sym.res])
          (by dsimp only [gpHGe15Sym.res, gpHGe10Sym.res]), by omega,
        hu2pc, hu1pr.sgComp hu2pr, fun a => (hu2m a).trans (hu1m a), fun _ => ?_⟩
      rw [gp_smallRadList_getD.2.1 k hk10 (by omega)]; rw [SymState.toState_getReg]; rfl
    · have hu2pc : u2.pc = base + 0x110#64 := by
        rw [SymState.toState_pc]; dsimp only [gpHGe10Sym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval]; rw [(hu1pr .x14 (by simp)).trans h14]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 8 * k < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x104#64 0x100c#64 0x110#64 (by decide)
      have hu2_14 : u2.getReg .x14 = BitVec.ofNat 64 (8 * k) := (hu2pr .x14 (by simp)).trans ((hu1pr .x14 (by simp)).trans h14)
      have hu2_15 : u2.getReg .x15 = 0x1000000#64 := (hu2pr .x15 (by simp)).trans ((hu1pr .x15 (by simp)).trans h15)
      have hroEq : (0x1000000#64 + BitVec.ofNat 64 (8 * k)) + 18446744073709551536#64 =
          DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * k)) 18446744073709551536#64,
          ← BitVec.add_assoc, show (0x1000000#64 : Word) + 18446744073709551536#64 = DATA_BASE + RO_SMALL_HEAD from by decide]
      have hroN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)).toNat = 0xffffb0 + 8 * k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
      have hst3 := symRun_reloc gpHLt10Sym gpIndepHLt10 (CodeAt.sub hc 68 2 (by decide)) u2 hu2pc
        (by dsimp only [Result.obligs, Oblig.all, gpHLt10Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [hu2_15, hu2_14, hroEq]
            exact bgsAccessValid8 (by rw [hroN]; omega) (by rw [hroN]; omega))
      set u3 := gpHLt10Sym.res.st.toState u2 (gpHLt10Sym.res.pc.eval u2 + ((base + 0x110#64) - 0x1000#64))
      have hu3pr : RegsPreserved [.x5, .x10] u2 u3 := regsPreserved_of_sym gpPresHLt10 u2 _
      have hu3m : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gpMemHLt10 u2 _
      refine ⟨8, u3, Steps.of_eq ((hst1.trans hst2).trans hst3)
          (by dsimp only [gpHGe15Sym.res, gpHGe10Sym.res, gpHLt10Sym.res])
          (by dsimp only [gpHGe15Sym.res, gpHGe10Sym.res, gpHLt10Sym.res]), le_rfl,
        by rw [SymState.toState_pc]; dsimp only [gpHLt10Sym.res, E.eval]; exact bv_reloc_off base 0x110#64 0x1008#64 0x118#64 (by decide),
        (hu1pr.sgComp hu2pr).sgComp hu3pr, fun a => (hu3m a).trans ((hu2m a).trans (hu1m a)), fun hro => ?_⟩
      rw [SymState.toState_getReg]; dsimp only [gpHLt10Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hu2_15, hu2_14, hroEq, hu2m, hu1m, (gp_smallRadList_getD.1 k (by omega)).1]
      exact hro.smallHead k (by omega)

private theorem gp_horner_loop {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig) (hp : Encodable p) :
    ∀ (k : Nat), k ≤ 180 →
    ∀ (ls : List Nat) (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0xf8#64 →
      RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = gpTailVal p (k + 1) →
      s.getReg .x14 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x15 = 0x1000000#64 →
      s.getReg .x17 = ADDR_SMALL_DIGS →
      ∃ (ls' : List Nat) (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 555 * (k + 1) ∧
        t.pc = GOLF_PC_pack_sig + 0x12c#64 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t ∧
        LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = gpTailVal p 0 := by
  intro k; induction k with
  | zero =>
    intro _ ls s hpc hro hdg hls hval h14 h15 h17
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    obtain ⟨stR, s1, hstR, hstRLe, hs1pc, hs1pr, hs1m, hs1_10⟩ :=
      gp_horner_rad hc.ps 0 (by decide) s hpc h14 h15
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := (hs1pr .x14 (by simp)).trans h14
    have hs1_17 : s1.getReg .x17 = ADDR_SMALL_DIGS := (hs1pr .x17 (by simp)).trans h17
    have hstL := symRun_reloc gpHLoadSym gpIndepHLoad (CodeAt.sub hc.ps 70 2 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, gpHLoadSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs1_17, hs1_14]; decide)
    set s2 := gpHLoadSym.res.st.toState s1 (gpHLoadSym.res.pc.eval s1 + ((base + 0x118#64) - 0x1000#64))
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 72) := by
      rw [SymState.toState_pc]; dsimp only [gpHLoadSym.res, E.eval]
      exact bv_reloc_off base 0x118#64 0x1008#64 0x120#64 (by decide)
    have hs2pr1 : RegsPreserved [.x5, .x11] s1 s2 := regsPreserved_of_sym gpPresHLoad s1 _
    have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemHLoad s1 _
    have hrad0 : smallRadList.getD 0 0 ≤ 1388725 := by
      have h := gp_smallRadList_getD.1 0 (by decide); rw [h.1]; exact h.2
    have hd0 : (smallDigitsOf p).getD 0 0 < smallRadList.getD 0 0 := gp_smallDigitsOf_lt_rad hp 0 (by decide)
    have htv0 : gpTailVal p 0 = gpTailVal p 1 * smallRadList.getD 0 0 + (smallDigitsOf p).getD 0 0 := by
      rw [gp_tailVal_step hp 0 (by decide)]; ring
    have hfit : FracCodec.ofLimbs ls * smallRadList.getD 0 0 + (smallDigitsOf p).getD 0 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htv0]; exact lt_trans (gp_tailVal_lt hp 0 (by decide)) (by decide)
    obtain ⟨ls', s3, hstM, hs3pc, hs3pr2, hs3m2, hs3ls, hs3val⟩ :=
      gp_call_muladd hc (smallRadList.getD 0 0) ((smallDigitsOf p).getD 0 0) ls (by omega) (by omega) hfit
        s2 hs2pc ((hs2pr1 .x10 (by simp)).trans (hs1_10 hro))
        (by rw [SymState.toState_getReg]; dsimp only [gpHLoadSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [hs1_17, hs1_14, hs1m]; exact hdg 0 (by decide))
        ⟨hls.1, hls.2.1, fun i hi => (hs2m1 _).trans ((hs1m _).trans (hls.2.2 i hi))⟩
    have hstS := symRun_reloc gpHStepSym gpIndepHStep (CodeAt.sub hc.ps 73 2 (by decide)) s3 hs3pc (by trivial)
    set t := gpHStepSym.res.st.toState s3 (gpHStepSym.res.pc.eval s3 + ((base + 0x124#64) - 0x1000#64))
    have htpc : t.pc = base + 0x12c#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHStepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]
                               rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x124#64 0x1008#64 0x12c#64 (by decide)
    have htpr3 : RegsPreserved [.x14] s3 t := regsPreserved_of_sym gpPresHStep s3 _
    have htm3 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemHStep s3 _
    exact ⟨ls', _, _, t, ((hstR.trans hstL).trans hstM).trans hstS,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      htpc, (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
        (hs3pr2.sgWeaken (by decide))).sgComp (htpr3.sgWeaken (by decide)),
      fun a ha => (htm3 a).trans ((hs3m2 a ha).trans ((hs2m1 a).trans (hs1m a))),
      ⟨hs3ls.1, hs3ls.2.1, fun i hi => (htm3 _).trans (hs3ls.2.2 i hi)⟩, by rw [hs3val, hval, ← htv0]⟩
  | succ k' ih =>
    intro hk ls s hpc hro hdg hls hval h14 h15 h17
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    obtain ⟨stR, s1, hstR, hstRLe, hs1pc, hs1pr, hs1m, hs1_10⟩ :=
      gp_horner_rad hc.ps (k' + 1) (by omega) s hpc h14 h15
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (8 * (k' + 1)) := (hs1pr .x14 (by simp)).trans h14
    have hs1_17 : s1.getReg .x17 = ADDR_SMALL_DIGS := (hs1pr .x17 (by simp)).trans h17
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstL := symRun_reloc gpHLoadSym gpIndepHLoad (CodeAt.sub hc.ps 70 2 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, gpHLoadSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs1_17, hs1_14, BitVec.add_zero]
          exact bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega))
    set s2 := gpHLoadSym.res.st.toState s1 (gpHLoadSym.res.pc.eval s1 + ((base + 0x118#64) - 0x1000#64))
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 72) := by
      rw [SymState.toState_pc]; dsimp only [gpHLoadSym.res, E.eval]
      exact bv_reloc_off base 0x118#64 0x1008#64 0x120#64 (by decide)
    have hs2pr1 : RegsPreserved [.x5, .x11] s1 s2 := regsPreserved_of_sym gpPresHLoad s1 _
    have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemHLoad s1 _
    have hradLe : smallRadList.getD (k' + 1) 0 ≤ 1388725 := by
      by_cases h10 : k' + 1 < 10
      · have h := gp_smallRadList_getD.1 (k' + 1) h10; rw [h.1]; exact h.2
      · by_cases h15' : k' + 1 < 15
        · rw [gp_smallRadList_getD.2.1 (k' + 1) (by omega) h15']; decide
        · rw [gp_smallRadList_getD.2.2 (k' + 1) (by omega) (by omega)]; decide
    have hdk : (smallDigitsOf p).getD (k' + 1) 0 < smallRadList.getD (k' + 1) 0 :=
      gp_smallDigitsOf_lt_rad hp (k' + 1) (by omega)
    have htvk : gpTailVal p (k' + 1) = gpTailVal p (k' + 2) * smallRadList.getD (k' + 1) 0 + (smallDigitsOf p).getD (k' + 1) 0 := by
      rw [gp_tailVal_step hp (k' + 1) (by omega)]; ring
    have hfit : FracCodec.ofLimbs ls * smallRadList.getD (k' + 1) 0 + (smallDigitsOf p).getD (k' + 1) 0 < 2 ^ (32 * 44) := by
      rw [hval, ← htvk]; exact lt_trans (gp_tailVal_lt hp (k' + 1) (by omega)) (by decide)
    obtain ⟨ls1, s3, hstM, hs3pc, hs3pr2, hs3m2, hs3ls, hs3val⟩ :=
      gp_call_muladd hc (smallRadList.getD (k' + 1) 0) ((smallDigitsOf p).getD (k' + 1) 0) ls (by omega) (by omega) hfit
        s2 hs2pc ((hs2pr1 .x10 (by simp)).trans (hs1_10 hro))
        (by rw [SymState.toState_getReg]; dsimp only [gpHLoadSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [hs1_17, hs1_14, hs1m]; exact hdg (k' + 1) (by unfold SMALL_DIGITS; omega))
        ⟨hls.1, hls.2.1, fun i hi => (hs2m1 _).trans ((hs1m _).trans (hls.2.2 i hi))⟩
    have hstS := symRun_reloc gpHStepSym gpIndepHStep (CodeAt.sub hc.ps 73 2 (by decide)) s3 hs3pc (by trivial)
    set s4 := gpHStepSym.res.st.toState s3 (gpHStepSym.res.pc.eval s3 + ((base + 0x124#64) - 0x1000#64))
    have hdec14 : BitVec.ofNat 64 (8 * (k' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k') := by
      rw [show BitVec.ofNat 64 (8 * (k' + 1)) = BitVec.ofNat 64 (8 * k') + 8#64 by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        BitVec.add_assoc, show (8#64 + 0xfffffffffffffff8#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs4pc : s4.pc = base + 0xf8#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHStepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14, hdec14]
        exact gp_bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x124#64 0xfd4#64 0xf8#64 (by decide)
    have hs4pr3 : RegsPreserved [.x14] s3 s4 := regsPreserved_of_sym gpPresHStep s3 _
    have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemHStep s3 _
    have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := fun a ha => (hs4m3 a).trans ((hs3m2 a ha).trans ((hs2m1 a).trans (hs1m a)))
    have hs4pr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x28, .x29] s s4 :=
      (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
        (hs3pr2.sgWeaken (by decide))).sgComp (hs4pr3.sgWeaken (by decide))
    obtain ⟨ls', stRest, cycRest, t, hstRest, hstRestLe, hcycRestLe, htpc, htpr4, htm4, htls', htval'⟩ :=
      ih (by omega) ls1 s4 hs4pc
        (hro.of_memEqOutside hs4m (fun r hr => by simp at hr; subst hr; decide))
        (hdg.of_memEqOutside hs4m (fun r hr => by simp at hr; subst hr; right; decide))
        ⟨hs3ls.1, hs3ls.2.1, fun i hi => (hs4m3 _).trans (hs3ls.2.2 i hi)⟩
        (by rw [hs3val, hval, ← htvk])
        (by rw [SymState.toState_getReg]; dsimp only [gpHStepSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14, hdec14])
        ((hs4pr .x15 (by decide)).trans h15) ((hs4pr .x17 (by decide)).trans h17)
    exact ⟨ls', _, _, t, (((hstR.trans hstL).trans hstM).trans hstS).trans hstRest,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      htpc, hs4pr.sgComp htpr4, hs4m.trans htm4, htls', htval'⟩

private theorem gp_horner_loop_any {image : Image} (hc : GolfPackSigCode image) :
    ∀ (k : Nat), k ≤ 180 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0xf8#64 →
      s.getReg .x14 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x15 = 0x1000000#64 →
      s.getReg .x17 = ADDR_SMALL_DIGS →
      ∃ (st cyc : Nat) (t : MachineState),
        Steps image s st cyc t ∧ st ≤ 420 * (k + 1) ∧ cyc ≤ 555 * (k + 1) ∧
        t.pc = GOLF_PC_pack_sig + 0x12c#64 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960)] s t := by
  intro k; induction k with
  | zero =>
    intro _ s hpc h14 h15 h17
    set base := GOLF_PC_pack_sig
    obtain ⟨stR, s1, hstR, hstRLe, hs1pc, hs1pr, hs1m, _⟩ := gp_horner_rad hc.ps 0 (by decide) s hpc h14 h15
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := (hs1pr .x14 (by simp)).trans h14
    have hs1_17 : s1.getReg .x17 = ADDR_SMALL_DIGS := (hs1pr .x17 (by simp)).trans h17
    have hstL := symRun_reloc gpHLoadSym gpIndepHLoad (CodeAt.sub hc.ps 70 2 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, gpHLoadSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs1_17, hs1_14]; decide)
    set s2 := gpHLoadSym.res.st.toState s1 (gpHLoadSym.res.pc.eval s1 + ((base + 0x118#64) - 0x1000#64))
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 72) := by
      rw [SymState.toState_pc]; dsimp only [gpHLoadSym.res, E.eval]
      exact bv_reloc_off base 0x118#64 0x1008#64 0x120#64 (by decide)
    have hs2pr1 : RegsPreserved [.x5, .x11] s1 s2 := regsPreserved_of_sym gpPresHLoad s1 _
    have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemHLoad s1 _
    obtain ⟨s3, hstM, hs3pc, hs3pr2, hs3m2⟩ := gp_call_muladd_any hc s2 hs2pc
    have hstS := symRun_reloc gpHStepSym gpIndepHStep (CodeAt.sub hc.ps 73 2 (by decide)) s3 hs3pc (by trivial)
    set t := gpHStepSym.res.st.toState s3 (gpHStepSym.res.pc.eval s3 + ((base + 0x124#64) - 0x1000#64))
    have htpc : t.pc = base + 0x12c#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHStepSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]
                               rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x124#64 0x1008#64 0x12c#64 (by decide)
    have htpr3 : RegsPreserved [.x14] s3 t := regsPreserved_of_sym gpPresHStep s3 _
    have htm3 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemHStep s3 _
    exact ⟨_, _, t, ((hstR.trans hstL).trans hstM).trans hstS,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      htpc, (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
        (hs3pr2.sgWeaken (by decide))).sgComp (htpr3.sgWeaken (by decide)),
      fun a ha => (htm3 a).trans ((hs3m2 a ha).trans ((hs2m1 a).trans (hs1m a)))⟩
  | succ k' ih =>
    intro hk s hpc h14 h15 h17
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    obtain ⟨stR, s1, hstR, hstRLe, hs1pc, hs1pr, hs1m, _⟩ := gp_horner_rad hc.ps (k' + 1) (by omega) s hpc h14 h15
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (8 * (k' + 1)) := (hs1pr .x14 (by simp)).trans h14
    have hs1_17 : s1.getReg .x17 = ADDR_SMALL_DIGS := (hs1pr .x17 (by simp)).trans h17
    have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (k' + 1))).toNat = 0x1a00 + 8 * (k' + 1) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hstL := symRun_reloc gpHLoadSym gpIndepHLoad (CodeAt.sub hc.ps 70 2 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, gpHLoadSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [hs1_17, hs1_14, BitVec.add_zero]
          exact bgsAccessValid8 (by rw [hdgN]; omega) (by rw [hdgN]; omega))
    set s2 := gpHLoadSym.res.st.toState s1 (gpHLoadSym.res.pc.eval s1 + ((base + 0x118#64) - 0x1000#64))
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 72) := by
      rw [SymState.toState_pc]; dsimp only [gpHLoadSym.res, E.eval]
      exact bv_reloc_off base 0x118#64 0x1008#64 0x120#64 (by decide)
    have hs2pr1 : RegsPreserved [.x5, .x11] s1 s2 := regsPreserved_of_sym gpPresHLoad s1 _
    have hs2m1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil gpMemHLoad s1 _
    obtain ⟨s3, hstM, hs3pc, hs3pr2, hs3m2⟩ := gp_call_muladd_any hc s2 hs2pc
    have hstS := symRun_reloc gpHStepSym gpIndepHStep (CodeAt.sub hc.ps 73 2 (by decide)) s3 hs3pc (by trivial)
    set s4 := gpHStepSym.res.st.toState s3 (gpHStepSym.res.pc.eval s3 + ((base + 0x124#64) - 0x1000#64))
    have hdec14 : BitVec.ofNat 64 (8 * (k' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k') := by
      rw [show BitVec.ofNat 64 (8 * (k' + 1)) = BitVec.ofNat 64 (8 * k') + 8#64 by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        BitVec.add_assoc, show (8#64 + 0xfffffffffffffff8#64 : Word) = 0#64 from by decide, BitVec.add_zero]
    have hs4pc : s4.pc = base + 0xf8#64 := by
      rw [SymState.toState_pc]; dsimp only [gpHStepSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14, hdec14]
        exact gp_bv_not_slt_zero (by omega))]
      dsimp only [E.eval]; exact bv_reloc_off base 0x124#64 0xfd4#64 0xf8#64 (by decide)
    have hs4pr3 : RegsPreserved [.x14] s3 s4 := regsPreserved_of_sym gpPresHStep s3 _
    have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemHStep s3 _
    have hs4m : MemEqOutside [(0x1800, 0x1960)] s s4 := fun a ha => (hs4m3 a).trans ((hs3m2 a ha).trans ((hs2m1 a).trans (hs1m a)))
    have hs4pr : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x28, .x29] s s4 :=
      (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
        (hs3pr2.sgWeaken (by decide))).sgComp (hs4pr3.sgWeaken (by decide))
    obtain ⟨stRest, cycRest, t, hstRest, hstRestLe, hcycRestLe, htpc, htpr4, htm4⟩ :=
      ih (by omega) s4 hs4pc
        (by rw [SymState.toState_getReg]; dsimp only [gpHStepSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr2 .x14 (by simp), hs2pr1 .x14 (by simp), hs1_14, hdec14])
        ((hs4pr .x15 (by decide)).trans h15) ((hs4pr .x17 (by decide)).trans h17)
    exact ⟨_, _, t, (((hstR.trans hstL).trans hstM).trans hstS).trans hstRest,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      by dsimp only [gpHLoadSym.res, gpHStepSym.res]; omega,
      htpc, hs4pr.sgComp htpr4, hs4m.trans htm4⟩

private theorem gp_horner_spec {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig + 0xf0#64)
    (hro : RodataAt s) (hdg : Encodable p → SmallDigsAt s p)
    (hls : LimbsAt s (List.replicate 44 0)) (hval0 : FracCodec.ofLimbs (List.replicate 44 0) = 0)
    (h17 : s.getReg .x17 = ADDR_SMALL_DIGS) :
    ∃ (st cyc : Nat) (t : MachineState),
      Steps image s st cyc t ∧ st ≤ 76100 ∧ cyc ≤ 100500 ∧
      t.pc = GOLF_PC_pack_sig + 0x12c#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (Encodable p → ∃ ls', LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRadList (smallDigitsOf p)) := by
  set base := GOLF_PC_pack_sig
  have hstI := symRun_reloc gpHInitSym gpIndepHInit (CodeAt.sub hc.ps 60 2 (by decide)) s hpc (by trivial)
  set s1 := gpHInitSym.res.st.toState s (gpHInitSym.res.pc.eval s + ((base + 0xf0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xf8#64 := by
    rw [SymState.toState_pc]; dsimp only [gpHInitSym.res, E.eval]
    exact bv_reloc_off base 0xf0#64 0x1008#64 0xf8#64 (by decide)
  have hs1pr : RegsPreserved [.x14, .x15] s s1 := regsPreserved_of_sym gpPresHInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil gpMemHInit s _
  have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (8 * 180) := by
    rw [SymState.toState_getReg]; rfl
  have hs1_15 : s1.getReg .x15 = 0x1000000#64 := by
    rw [SymState.toState_getReg]; rfl
  have hs1_17 : s1.getReg .x17 = ADDR_SMALL_DIGS := (hs1pr .x17 (by simp)).trans h17
  by_cases hp : Encodable p
  · obtain ⟨ls', stL, cycL, t, hstL, hstLLe, hcycLLe, htpc, htpr, htm, htls', htval'⟩ :=
      gp_horner_loop hc p hp 180 le_rfl (List.replicate 44 0) s1 hs1pc
        (hro.of_memEqOutside (ranges := []) (fun a _ => hs1m a) (by simp))
        ((hdg hp).of_memEqOutside (rs := []) (fun a _ => hs1m a) (by simp))
        ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
        (by rw [hval0, gp_tailVal_181]) hs1_14 hs1_15 hs1_17
    exact ⟨_, _, t, hstI.trans hstL, by dsimp only [gpHInitSym.res]; omega,
      by dsimp only [gpHInitSym.res]; omega, htpc,
      (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
      fun a ha => (htm a ha).trans (hs1m a), fun _ => ⟨ls', htls', htval'⟩⟩
  · obtain ⟨stL, cycL, t, hstL, hstLLe, hcycLLe, htpc, htpr, htm⟩ :=
      gp_horner_loop_any hc 180 le_rfl s1 hs1pc hs1_14 hs1_15 hs1_17
    exact ⟨_, _, t, hstI.trans hstL, by dsimp only [gpHInitSym.res]; omega,
      by dsimp only [gpHInitSym.res]; omega, htpc,
      (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
      fun a ha => (htm a ha).trans (hs1m a), fun h => absurd h hp⟩

/-! ============================================================================
    SECTION 5: Phase 5 (`st_loop` `76..84`, 42 × 4 B + `jr t6`) & Top-Level Spec
    ============================================================================ -/

private def gpStInit : List (BitVec 32) := (CODE_golf_pack_sig.drop 75).take 4
private def gpStLd   : List (BitVec 32) := (CODE_golf_pack_sig.drop 79).take 1
private def gpStNext : List (BitVec 32) := (CODE_golf_pack_sig.drop 81).take 2

shrincs_block gpStInitSym := symRun {} gpStInit 0x1000#64 6
shrincs_block gpStLdSym   := symRun {} gpStLd   0x1000#64 4
shrincs_block gpStNextSym := symRun {} gpStNext 0x1000#64 4

private theorem gpIndepStInit : allPcIndep gpStInit = true := rfl
private theorem gpIndepStLd   : allPcIndep gpStLd   = true := rfl
private theorem gpIndepStNext : allPcIndep gpStNext = true := rfl

private theorem gpPresStInit : regFilePreserved [.x10, .x12, .x14, .x15] gpStInitSym.res.st.regs = true := rfl
private theorem gpPresStLd   : regFilePreserved [.x11] gpStLdSym.res.st.regs = true := rfl
private theorem gpPresStNext : regFilePreserved [.x14] gpStNextSym.res.st.regs = true := rfl

private theorem gpMemStInit : gpStInitSym.res.st.mem = [] := rfl
private theorem gpMemStLd   : gpStLdSym.res.st.mem = [] := rfl
private theorem gpMemStNext : gpStNextSym.res.st.mem = [] := rfl

private theorem gp_st_loop {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig) :
    ∀ (rem i : Nat), i + rem = 42 → rem > 0 →
    ∀ (s : MachineState),
      s.pc = GOLF_PC_pack_sig + 0x13c#64 →
      s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * i) →
      s.getReg .x14 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) →
      s.getReg .x15 = ADDR_SMALL_LIMBS + 336#64 →
      s.getReg .x12 = 4#64 →
      ∃ t, Steps image s (22 * rem) (22 * rem) t ∧
        t.pc = GOLF_PC_pack_sig + 0x14c#64 ∧
        RegsPreserved [.x1, .x5, .x10, .x11, .x14] s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        (∀ ls, LimbsAt s ls →
          FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p) →
          SigBytesAt s p (min (2658 + 4 * i) 2824) → SigBytesAt t p 2824) := by
  intro rem; induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem' ih =>
    intro i hirem _ s hpc h10 h14 h15 h12
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := GOLF_PC_pack_sig
    have hlimN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hptrN : (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)).toNat = 0x50 + 2658 + 4 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 1. idx 80: ld a1, 0(a4)
    have hstL := symRun_reloc gpStLdSym gpIndepStLd (CodeAt.sub hc.ps 79 1 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, gpStLdSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h14, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hlimN]; omega) (by rw [hlimN]; omega))
    set s1 := gpStLdSym.res.st.toState s (gpStLdSym.res.pc.eval s + ((base + 0x13c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 80) := by
      rw [SymState.toState_pc]; dsimp only [gpStLdSym.res, E.eval]
      exact bv_reloc_off base 0x13c#64 0x1004#64 0x140#64 (by decide)
    have hs1pr : RegsPreserved [.x11] s s1 := regsPreserved_of_sym gpPresStLd s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil gpMemStLd s _
    have hs1_11 : s1.getReg .x11 = s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) := by
      rw [SymState.toState_getReg]; dsimp only [gpStLdSym.res, RegFile.get, E.eval, Addr.eval]; rw [h14]
    -- 2. idx 81: jal ra, slb (4 B; 0x50 + 2658 + 4*i + 4 <= 0xb5a <= 0xb60!)
    obtain ⟨s2, hstS, hs2pc, hs2_10, _, hs2pr1, hs2m1, hs2b, hs2bo⟩ :=
      gp_call_slb hc 80 0x998ff0ef#32 0x1ff198#21 rfl rfl (by decide) s1 hs1pc
        (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) (s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i))) 4
        (by decide) (by decide) (by rw [hptrN]; omega) (by rw [hptrN]; omega)
        ((hs1pr .x10 (by simp)).trans h10) hs1_11 ((hs1pr .x12 (by simp)).trans h12)
    have hs2_10' : s2.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2658 + 4 * (i + 1)) := by
      rw [hs2_10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs2pr : RegsPreserved [.x1, .x5, .x10, .x11] s s2 :=
      (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hs2m : MemEqOutside [(0x50, 0xb60)] s s2 := fun a ha => (hs2m1 a ha).trans (hs1m a)
    have hs2sig : ∀ ls, LimbsAt s ls →
        FracCodec.ofLimbs ls = FracCodec.encode smallRadList (smallDigitsOf p) →
        SigBytesAt s p (min (2658 + 4 * i) 2824) → SigBytesAt s2 p (min (2658 + 4 * (i + 1)) 2824) := by
      intro ls hls hval hsig k hk
      by_cases hk1 : k < 2658 + 4 * i
      · rw [hs2bo _ (fun b hb heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
        unfold MachineState.getByte; rw [hs1m]; exact hsig k (by omega)
      · set r := k - (2658 + 4 * i)
        have hkeq : 0x50#64 + BitVec.ofNat 64 k = (0x50#64 + BitVec.ofNat 64 (2658 + 4 * i)) + BitVec.ofNat 64 r := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hkeq, hs2b r (by omega), hls.2.2 i (by omega), show k = 2658 + (4 * i + r) by omega,
          gp_encodeSig_byte_r3 p ls hls.1 hls.2.1 hval (4 * i + r) (by omega),
          show (4 * i + r) / 4 = i by omega, show (4 * i + r) % 4 = r by omega]
    -- 3. idx 82..83: addi a4, a4, 8; bltu a4, a5, st_loop
    have hs2_14 : s2.getReg .x14 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := (hs2pr .x14 (by decide)).trans h14
    have hs2_15 : s2.getReg .x15 = ADDR_SMALL_LIMBS + 336#64 := (hs2pr .x15 (by decide)).trans h15
    have hstN := symRun_reloc gpStNextSym gpIndepStNext (CodeAt.sub hc.ps 81 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := gpStNextSym.res.st.toState s2 (gpStNextSym.res.pc.eval s2 + ((base + 0x144#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x14] s2 s3 := regsPreserved_of_sym gpPresStNext s2 _
    have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil gpMemStNext s2 _
    have hs3pr : RegsPreserved [.x1, .x5, .x10, .x11, .x14] s s3 :=
      (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m : MemEqOutside [(0x50, 0xb60)] s s3 := fun a ha => (hs3m2 a).trans (hs2m a ha)
    have hs3_14 : s3.getReg .x14 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [gpStNextSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs2_14, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rem' with
    | zero =>
      have hi41 : i = 41 := by omega
      have hs3pc : s3.pc = base + 0x14c#64 := by
        rw [SymState.toState_pc]; dsimp only [gpStNextSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_14, hs2_15]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x144#64 0x1008#64 0x14c#64 (by decide)
      refine ⟨s3, Steps.of_eq ((hstL.trans hstS).trans hstN)
          (by dsimp only [gpStLdSym.res, gpStNextSym.res])
          (by dsimp only [gpStLdSym.res, gpStNextSym.res]),
        hs3pc, hs3pr, hs3m, fun ls hls hval hsig => ?_⟩
      have h2824 : min (2658 + 4 * (i + 1)) 2824 = 2824 := by omega
      rw [← h2824]
      exact (hs2sig ls hls hval hsig).of_memEqOutside (by omega) (rs := []) (fun a _ => hs3m2 a) (by simp)
    | succ rem'' =>
      have hs3pc : s3.pc = base + 0x13c#64 := by
        rw [SymState.toState_pc]; dsimp only [gpStNextSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs2_14, hs2_15]; simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x144#64 0xff8#64 0x13c#64 (by decide)
      obtain ⟨t, hstR, htpc, htpr3, htm3, htsig⟩ :=
        ih (i + 1) (by omega) (by omega) s3 hs3pc ((hs3pr2 .x10 (by simp)).trans hs2_10')
          hs3_14 ((hs3pr .x15 (by decide)).trans h15) ((hs3pr .x12 (by decide)).trans h12)
      refine ⟨t, Steps.of_eq (((hstL.trans hstS).trans hstN).trans hstR)
          (by dsimp only [gpStLdSym.res, gpStNextSym.res]; omega)
          (by dsimp only [gpStLdSym.res, gpStNextSym.res]; omega),
        htpc, hs3pr.sgComp htpr3, hs3m.trans htm3, fun ls hls hval hsig => ?_⟩
      exact htsig ls ⟨hls.1, hls.2.1, fun k hk =>
        (hs3m _ (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans (hls.2.2 k hk)⟩
        hval ((hs2sig ls hls hval hsig).of_memEqOutside (by omega) (rs := []) (fun a _ => hs3m2 a) (by simp))

/-- Drop-in replacement specification for `CODE_golf_pack_sig` (`92` insns = `368 B`, `-580 B` vs `CODE_pack_sig`). -/
theorem golfPackSig_spec_cond {image : Image} (hc : GolfPackSigCode image) (p : ParsedSig)
    (sp : Word) (_hsp8 : sp.toNat % 8 = 0) (_hspLo : 0x100080 ≤ sp.toNat) (_hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = GOLF_PC_pack_sig) (_hsp : s.getReg .x2 = sp)
    (hro : RodataAt s) (hpm : ParsedSigInMem s p) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 150000 ∧ cyc ≤ 200000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (packSigRange sp) s t ∧
      (Encodable p → readBuffer t 0x50 2824 = encodeSig p) := by
  set base := GOLF_PC_pack_sig
  -- 1. Phases 0–2 (`0..55`): Regions 0–2 + SmallDigsAt
  obtain ⟨st1, s1, hst1, hst1Le, hs1pc, hs1_31, hs1_13, hs1_14, hs1_16, hs1_17, hs1pr, hs1m, hs1sig, hs1dg⟩ :=
    gp_fields_spec hc p s hpc hpm
  -- 2. Phase 3 (`56..59`): Zero 44 limbs
  obtain ⟨s2, hst2, hs2pc, hs2pr1, hs2m1, hs2ls, hs2val0⟩ :=
    gp_zlimbs_spec hc.ps s1 hs1pc hs1_14 hs1_16
  have hs2ro : RodataAt s2 :=
    (hro.of_memEqOutside hs1m (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)).of_memEqOutside hs2m1
      (fun r hr => by simp at hr; subst hr; decide)
  have hs2dg : Encodable p → SmallDigsAt s2 p := fun hp =>
    (hs1dg hp).of_memEqOutside hs2m1 (fun r hr => by simp at hr; subst hr; right; decide)
  have hs2_17 : s2.getReg .x17 = ADDR_SMALL_DIGS := (hs2pr1 .x17 (by simp)).trans hs1_17
  -- 3. Phase 4 (`60..75`): Unified Single-Digit Horner (181 digits)
  obtain ⟨st3, cyc3, s3, hst3, hst3Le, hcyc3Le, hs3pc, hs3pr2, hs3m2, hs3ls⟩ :=
    gp_horner_spec hc p s2 hs2pc hs2ro hs2dg hs2ls hs2val0 hs2_17
  -- 4. Phase 5 (`76..84`): Store 42 × 4 B limbs + jr t6
  have hs3_13 : s3.getReg .x13 = 0x50#64 + BitVec.ofNat 64 2658 :=
    (hs3pr2 .x13 (by decide)).trans ((hs2pr1 .x13 (by simp)).trans hs1_13)
  have hs3_16 : s3.getReg .x16 = ADDR_SMALL_LIMBS :=
    (hs3pr2 .x16 (by decide)).trans ((hs2pr1 .x16 (by simp)).trans hs1_16)
  have hs3_31 : s3.getReg .x31 = s.getReg .x1 :=
    (hs3pr2 .x31 (by decide)).trans ((hs2pr1 .x31 (by simp)).trans hs1_31)
  have hstSI := symRun_reloc gpStInitSym gpIndepStInit (CodeAt.sub hc.ps 75 4 (by decide)) s3 hs3pc (by trivial)
  set s4 := gpStInitSym.res.st.toState s3 (gpStInitSym.res.pc.eval s3 + ((base + 0x12c#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x13c#64 := by
    rw [SymState.toState_pc]; dsimp only [gpStInitSym.res, E.eval]
    exact bv_reloc_off base 0x12c#64 0x1010#64 0x13c#64 (by decide)
  have hs4pr3 : RegsPreserved [.x10, .x12, .x14, .x15] s3 s4 := regsPreserved_of_sym gpPresStInit s3 _
  have hs4m3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil gpMemStInit s3 _
  obtain ⟨s5, hstSL, hs5pc, hs5pr4, hs5m4, hs5sig⟩ :=
    gp_st_loop hc p 42 0 rfl (by decide) s4 hs4pc
      (by rw [SymState.toState_getReg]; dsimp only [gpStInitSym.res, RegFile.get, E.eval, BinOp.eval]; exact hs3_13)
      (by rw [SymState.toState_getReg]; dsimp only [gpStInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_16, BitVec.add_zero])
      (by rw [SymState.toState_getReg]; dsimp only [gpStInitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_16])
      (by rw [SymState.toState_getReg]; rfl)
  have hjr := gp_jr hc.ps 83 0x000f8067#32 .x31 rfl rfl s5 hs5pc
  set t := s5.setPC (s5.getReg .x31 &&& ~~~1#64)
  have htpr_s5 : RegsPreserved callerClob s s5 :=
    (((hs1pr.sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))).sgComp
      (hs4pr3.sgWeaken (by decide))).sgComp (hs5pr4.sgWeaken (by decide))
  have hmAll : MemEqOutside (packSigRange sp) s t := by
    have hm15 : MemEqOutside [(0x50, 0xb60), (0x1800, 0x1960), (0x1a00, 0x1fa8)] s s5 :=
      (((hs1m.sgWeaken (fun r hr => by
        simp at hr; rcases hr with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by decide⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)).trans
        (hs2m1.sgWeaken (fun r hr => by
          simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
        (hs3m2.sgWeaken (fun r hr => by
          simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))).trans
        (fun a ha => (hs5m4 a (fun r hr => ha r (by simp at hr; subst hr; exact List.mem_cons_self ..))).trans (hs4m3 a))
    intro a ha; dsimp only [t]; rw [MachineState.getMem_setPC]
    exact (hm15.sgWeaken (fun r hr => by
      simp at hr; rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)) a ha
  refine ⟨_, _, t, ((((hst1.trans hst2).trans hst3).trans hstSI).trans hstSL).trans hjr,
    by dsimp only [gpStInitSym.res]; omega,
    by dsimp only [gpStInitSym.res]; omega,
    ?_, ?_, hmAll, ?_⟩
  · dsimp only [t, MachineState.setPC]
    rw [hs5pr4 .x31 (by simp), hs4pr3 .x31 (by simp), hs3_31]
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]; exact htpr_s5 r hr
  · intro hp
    obtain ⟨ls', hls', hval'⟩ := hs3ls hp
    have hs4ls' : LimbsAt s4 ls' := ⟨hls'.1, hls'.2.1, fun i hi => (hs4m3 _).trans (hls'.2.2 i hi)⟩
    have hs4sig' : SigBytesAt s4 p (min (2658 + 4 * 0) 2824) :=
      (((hs1sig hp).of_memEqOutside (by decide) hs2m1 (fun r hr => by simp at hr; subst hr; left; decide)).of_memEqOutside
        (by decide) hs3m2 (fun r hr => by simp at hr; subst hr; left; decide)).of_memEqOutside
        (by decide) (rs := []) (fun a _ => hs4m3 a) (by simp)
    have ht_sig : SigBytesAt t p 2824 :=
      (hs5sig ls' hs4ls' hval' hs4sig').of_memEqOutside le_rfl (rs := []) (fun _ _ => MachineState.getMem_setPC) (by simp)
    exact readBuffer_of_sigBytesAt ht_sig

end ShrincsGolfCandidate.M167_2832.Machine.GolfPackSig
