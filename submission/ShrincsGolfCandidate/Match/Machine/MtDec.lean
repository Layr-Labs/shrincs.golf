import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# Bitmask decoder for the 256-byte monotonic `mtBytes` table (`0xfff970 .. 0xfffa70`)

`mtBytes` starts at `0`, increments by `0` or `1` at each step `i ∈ 1 .. 254`, and ends with `0`
at `i = 255`. The 256 delta bits pack into four 64-bit words (`mtMaskWords`, 32 bytes) decoded by
the relocatable 12-instruction loop `CODE_mt_dec` (`48 B`, `1,554` cycles), shared verbatim by
both `verifyImage` and `signImage`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.MtDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def mtMaskWords : List Word := [
  0x0842102020842080#64, 0x4204084444204041#64, 0x4421088884104444#64, 0x0080810410421084#64]

theorem mtMaskBytes_len : mtMaskBytes.length = 32 := by decide +kernel

theorem mtMaskBytes_words : ∀ w < 4,
    bytesToWordLE ((mtMaskBytes.drop (8 * w)).take 8) = mtMaskWords.getD w 0#64 := by
  decide +kernel

/-- Delta bit `i < 256` extracted from `mtMaskWords`. -/
def mtBit (i : Nat) : Word := ((mtMaskWords.getD (i / 64) 0#64) >>> (i % 64)) &&& 1#64

/-- Running sum after processing bits `0 .. i - 1`. -/
def mtAcc : Nat → Word
  | 0 => 0#64
  | i + 1 => mtAcc i + mtBit i

/-- Final decoded byte at index `i < 256`. -/
def mtOutByte (i : Nat) : Byte := if i = 255 then 0#8 else (mtAcc (i + 1)).truncate 8

theorem mtOutByte_eq_tabWord : ∀ i < 32, ∀ b < 8,
    mtOutByte (8 * i + b) = extractByte (BitVec.ofNat 64 (CodeW.Dig.M.tabWord i)) b := by
  decide +kernel

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem ushr_succ (x : Word) (n : Nat) : (x >>> n) >>> 1 = x >>> (n + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1; omega

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private def mtBlk0  : List (BitVec 32) := (CODE_mt_dec.drop 0).take 1
private def mtBlk2  : List (BitVec 32) := (CODE_mt_dec.drop 2).take 2
private def mtBlk4  : List (BitVec 32) := (CODE_mt_dec.drop 4).take 2
private def mtBlk7  : List (BitVec 32) := (CODE_mt_dec.drop 7).take 3
private def mtBlk10 : List (BitVec 32) := (CODE_mt_dec.drop 10).take 1

shrincs_block mtSym0  := symRun {} mtBlk0  0x1000#64 2
shrincs_block mtSym2  := symRun {} mtBlk2  0x1000#64 3
shrincs_block mtSym4  := symRun {} mtBlk4  0x1000#64 3
shrincs_block mtSym7  := symRun {} mtBlk7  0x1000#64 4
shrincs_block mtSym10 := symRun {} mtBlk10 0x1000#64 2

private theorem mtIndep0  : allPcIndep mtBlk0  = true := rfl
private theorem mtIndep2  : allPcIndep mtBlk2  = true := rfl
private theorem mtIndep4  : allPcIndep mtBlk4  = true := rfl
private theorem mtIndep7  : allPcIndep mtBlk7  = true := rfl
private theorem mtIndep10 : allPcIndep mtBlk10 = true := rfl

private theorem mtPres0  : regFilePreserved [.x5] mtSym0.res.st.regs = true := rfl
private theorem mtPres2  : regFilePreserved [.x2, .x29] mtSym2.res.st.regs = true := rfl
private theorem mtPres4  : regFilePreserved [.x5, .x30] mtSym4.res.st.regs = true := rfl
private theorem mtPres7  : regFilePreserved [.x6, .x28] mtSym7.res.st.regs = true := rfl
private theorem mtPres10 : regFilePreserved [] mtSym10.res.st.regs = true := rfl

private theorem mtMemNil0  : mtSym0.res.st.mem  = [] := rfl
private theorem mtMemNil2  : mtSym2.res.st.mem  = [] := rfl
private theorem mtMemNil4  : mtSym4.res.st.mem  = [] := rfl
private theorem mtMemNil7  : mtSym7.res.st.mem  = [] := rfl
private theorem mtMemNil10 : mtSym10.res.st.mem = [] := rfl

/-- One inner bit iteration (`6` steps, `CODE_mt_dec[4..9]`). -/
private theorem mt_bit_step {image : Image} {R : Word} (hcode : CodeAt image R CODE_mt_dec)
    (w b : Nat) (hw : w < 4) (hb : b < 64) (s : MachineState)
    (hpc : s.pc = R + 16#64)
    (h5 : s.getReg .x5 = mtAcc (64 * w + b))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + b))
    (h28 : s.getReg .x28 = mtMaskWords.getD w 0#64 >>> b)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (0xfff970 + 64 * w + 64)) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if b + 1 < 64 then R + 16#64 else R + 40#64) ∧
      t.getReg .x5 = mtAcc (64 * w + b + 1) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + (b + 1)) ∧
      t.getReg .x28 = mtMaskWords.getD w 0#64 >>> (b + 1) ∧
      t.getByte (BitVec.ofNat 64 (0xfff970 + 64 * w + b)) = (mtAcc (64 * w + b + 1)).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfff970 + 64 * w + b) → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x28, .x30] s t := by
  have hst4 := symRun_reloc mtSym4 mtIndep4 (CodeAt.sub hcode 4 2 (by decide)) s
    hpc (by simp [Result.obligs, mtSym4.res, Oblig.all])
  set s1 := mtSym4.res.st.toState s (mtSym4.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x30] s s1 := SymState.regsPreserved mtPres4 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mtMemNil4 s _
  have hs1pc : s1.pc = R + 24#64 := by
    rw [hs1, SymState.toState_pc]; simp only [mtSym4.res, E.eval]; bv_omega
  have hbit : (mtMaskWords.getD w 0#64 >>> b) &&& 1#64 = mtBit (64 * w + b) := by
    unfold mtBit
    rw [show (64 * w + b) / 64 = w by omega, show (64 * w + b) % 64 = b by omega]
  have hs1_5 : s1.getReg .x5 = mtAcc (64 * w + b + 1) := by
    rw [hs1, SymState.toState_getReg]
    simp only [mtSym4.res, RegFile.get, E.eval, BinOp.eval, h5, h28, hbit, mtAcc]
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + b) := (hreg1 .x6 (by decide)).trans h6
  -- 6: sb x5, 0(x6)
  have hf6 : fetch image s1 = some (.base (.SB .x6 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x00530023#32 rfl s1 (by rw [hs1pc])]; rfl
  have ha6 : s1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfff970 + 64 * w + b) := by
    rw [hs1_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv6 : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [ha6]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst6 := Steps.of_sb hf6 hv6
  set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x5).truncate 8)).setPC (s1.pc + 4#64) with hs2
  have hs2pc : s2.pc = R + BitVec.ofNat 64 (4 * 7) := by
    show s1.pc + 4#64 = _; rw [hs1pc, BitVec.add_assoc]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun _ => rfl
  have hs2_b : s2.getByte (BitVec.ofNat 64 (0xfff970 + 64 * w + b)) = (mtAcc (64 * w + b + 1)).truncate 8 := by
    rw [hs2]; change (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x5).truncate 8)).getByte _ = _
    rw [ha6, getByte_setByte_eq, hs1_5]
  have hs2_bne : ∀ a, a ≠ BitVec.ofNat 64 (0xfff970 + 64 * w + b) → s2.getByte a = s1.getByte a := fun a ha => by
    rw [hs2]; change (s1.setByte (s1.getReg .x6 + signExtend12 0#12) _).getByte a = _
    rw [ha6, getByte_setByte_ne _ _ _ _ ha]
  have hs2_out : ∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a ha => by
    rw [hs2]; change (s1.setByte (s1.getReg .x6 + signExtend12 0#12) _).getMem a = _
    rw [ha6, getMem_setByte_ne _ _ _ _ (fun h => by
      have h' := congrArg BitVec.toNat h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
  -- 7..9: srli x28, x28, 1; addi x6, x6, 1; bltu x6, x29, -20
  have hst7 := symRun_reloc mtSym7 mtIndep7 (CodeAt.sub hcode 7 3 (by decide)) s2 hs2pc
    (by simp [Result.obligs, mtSym7.res, Oblig.all])
  set t := mtSym7.res.st.toState s2 (mtSym7.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with ht
  have hreg7 : RegsPreserved [.x6, .x28] s2 t := SymState.regsPreserved mtPres7 s2 _
  have hmem7 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil mtMemNil7 s2 _
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + b) := hs1_6
  have hs2_28 : s2.getReg .x28 = mtMaskWords.getD w 0#64 >>> b := (hreg1 .x28 (by decide)).trans h28
  have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 (0xfff970 + 64 * w + 64) := (hreg1 .x29 (by decide)).trans h29
  refine ⟨t, Steps.of_eq ((hst4.trans hst6).trans hst7) (by simp [mtSym4.res, mtSym7.res]) (by simp [mtSym4.res, mtSym7.res]),
    ?_, (hreg7 .x5 (by decide)).trans hs1_5, ?_, ?_,
    (getByte_of_memEq hmem7 _).trans hs2_b,
    fun a ha => (getByte_of_memEq hmem7 a).trans ((hs2_bne a ha).trans (getByte_of_memEq hmem1 a)),
    fun a ha => (hmem7 a).trans ((hs2_out a ha).trans (hmem1 a)),
    hreg1.trans hreg7 (by decide) (by decide)⟩
  · rw [ht, SymState.toState_pc]
    simp only [mtSym7.res, E.eval, CmpOp.eval, BinOp.eval, hs2_6, hs2_29, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff970 + 64 * w + b + 1)) (BitVec.ofNat 64 (0xfff970 + 64 * w + 64)) = decide (b + 1 < 64) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : b + 1 < 64
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [mtSym7.res, RegFile.get, E.eval, BinOp.eval, hs2_6, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [mtSym7.res, RegFile.get, E.eval, BinOp.eval, hs2_28]
    exact ushr_succ _ b

/-- Inner loop over remaining `n + 1` bits of word `w`. -/
private theorem mt_word_bits {image : Image} {R : Word} (hcode : CodeAt image R CODE_mt_dec)
    (w : Nat) (hw : w < 4) :
    ∀ n b (s : MachineState), b + n + 1 = 64 →
      s.pc = R + 16#64 →
      s.getReg .x5 = mtAcc (64 * w + b) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + b) →
      s.getReg .x28 = mtMaskWords.getD w 0#64 >>> b →
      s.getReg .x29 = BitVec.ofNat 64 (0xfff970 + 64 * w + 64) →
      (∀ j < 64 * w + b, s.getByte (BitVec.ofNat 64 (0xfff970 + j)) = (mtAcc (j + 1)).truncate 8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧
        t.pc = R + 40#64 ∧
        t.getReg .x5 = mtAcc (64 * (w + 1)) ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * (w + 1)) ∧
        (∀ j < 64 * (w + 1), t.getByte (BitVec.ofNat 64 (0xfff970 + j)) = (mtAcc (j + 1)).truncate 8) ∧
        (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x28, .x30] s t := by
  intro n
  induction n with
  | zero =>
    intro b s hbn hpc h5 h6 h28 h29 hdone
    obtain ⟨t, hst, htpc, ht5, ht6, _, htb, htbne, htout, hreg⟩ :=
      mt_bit_step hcode w b hw (by omega) s hpc h5 h6 h28 h29
    refine ⟨t, hst, by rw [htpc, if_neg (by omega)], by rw [ht5]; congr 1; omega,
      by rw [ht6]; congr 1; omega, fun j hj => ?_, htout, hreg⟩
    by_cases hjb : j = 64 * w + b
    · rw [hjb, ← Nat.add_assoc]; exact htb
    · rw [htbne _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hdone j (by omega)
  | succ n ih =>
    intro b s hbn hpc h5 h6 h28 h29 hdone
    obtain ⟨t1, hst1, ht1pc, ht15, ht16, ht128, ht1b, ht1bne, ht1out, hreg1⟩ :=
      mt_bit_step hcode w b hw (by omega) s hpc h5 h6 h28 h29
    obtain ⟨t, hst, htpc, ht5, ht6, htdone, htout, hreg⟩ :=
      ih (b + 1) t1 (by omega) (by rw [ht1pc, if_pos (by omega)])
        ht15 ht16 ht128 ((hreg1 .x29 (by decide)).trans h29)
        (fun j hj => by
          by_cases hjb : j = 64 * w + b
          · rw [hjb, ← Nat.add_assoc]; exact ht1b
          · rw [ht1bne _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hdone j (by omega))
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht5, ht6, htdone,
      fun a ha => (htout a ha).trans (ht1out a ha),
      hreg1.trans hreg (by decide) (by decide)⟩

/-- One outer word iteration (`388` steps, `CODE_mt_dec[1..10]`). -/
private theorem mt_word_step {image : Image} {R : Word} (hcode : CodeAt image R CODE_mt_dec)
    (w : Nat) (hw : w < 4) (s : MachineState)
    (hpc : s.pc = R + 4#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffdb0 + 8 * w))
    (h5 : s.getReg .x5 = mtAcc (64 * w))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w))
    (h7 : s.getReg .x7 = 0xfffa70#64)
    (hsrc : s.getMem (BitVec.ofNat 64 (0xfffdb0 + 8 * w)) = mtMaskWords.getD w 0#64)
    (hdone : ∀ j < 64 * w, s.getByte (BitVec.ofNat 64 (0xfff970 + j)) = (mtAcc (j + 1)).truncate 8) :
    ∃ t, Steps image s 388 388 t ∧
      t.pc = (if w + 1 < 4 then R + 4#64 else R + 44#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffdb0 + 8 * (w + 1)) ∧
      t.getReg .x5 = mtAcc (64 * (w + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * (w + 1)) ∧
      (∀ j < 64 * (w + 1), t.getByte (BitVec.ofNat 64 (0xfff970 + j)) = (mtAcc (j + 1)).truncate 8) ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x28, .x29, .x30] s t := by
  have hf1 : fetch image s = some (.base (.LD .x28 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 0x00013e03#32 rfl s (by rw [hpc])]; rfl
  obtain ⟨s1, hst1, hs1pc, hs1_28, hs1_ne, hs1_mem⟩ := ld_step (by decide) hf1 h2 (by omega) (by omega)
  have hs1pc' : s1.pc = R + BitVec.ofNat 64 (4 * 2) := by rw [hs1pc, hpc, BitVec.add_assoc]; rfl
  have hst2 := symRun_reloc mtSym2 mtIndep2 (CodeAt.sub hcode 2 2 (by decide)) s1 hs1pc'
    (by simp [Result.obligs, mtSym2.res, Oblig.all])
  set s2 := mtSym2.res.st.toState s1 (mtSym2.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x2, .x29] s1 s2 := SymState.regsPreserved mtPres2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mtMemNil2 s1 _
  have hs2pc : s2.pc = R + 16#64 := by rw [hs2, SymState.toState_pc]; simp only [mtSym2.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffdb0 + 8 * (w + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [mtSym2.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), h2, bv_ofNat_add]
    congr 1
  have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 (0xfff970 + 64 * w + 64) := by
    rw [hs2, SymState.toState_getReg]
    simp only [mtSym2.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x6 (by decide), h6, bv_ofNat_add]
  have hs2_5 : s2.getReg .x5 = mtAcc (64 * w + 0) := by
    rw [hreg2 .x5 (by decide), hs1_ne .x5 (by decide), h5, Nat.add_zero]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * w + 0) := by
    rw [hreg2 .x6 (by decide), hs1_ne .x6 (by decide), h6, Nat.add_zero]
  have hs2_28 : s2.getReg .x28 = mtMaskWords.getD w 0#64 >>> 0 := by
    rw [hreg2 .x28 (by decide), hs1_28, hsrc]; simp
  obtain ⟨s3, hst3, hs3pc, hs3_5, hs3_6, hs3_done, hs3_out, hreg3⟩ :=
    mt_word_bits hcode w hw 63 0 s2 rfl hs2pc hs2_5 hs2_6 hs2_28 hs2_29
      (fun j hj => by rw [getByte_of_memEq hmem2, getByte_of_memEq hs1_mem]; exact hdone j (by omega))
  have hs3_7 : s3.getReg .x7 = 0xfffa70#64 := by
    rw [hreg3 .x7 (by decide), hreg2 .x7 (by decide), hs1_ne .x7 (by decide), h7]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xfffdb0 + 8 * (w + 1)) := (hreg3 .x2 (by decide)).trans hs2_2
  have hst10 := symRun_reloc mtSym10 mtIndep10 (CodeAt.sub hcode 10 1 (by decide)) s3
    hs3pc (by simp [Result.obligs, mtSym10.res, Oblig.all])
  set t := mtSym10.res.st.toState s3 (mtSym10.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with ht
  have hreg10 : RegsPreserved [] s3 t := SymState.regsPreserved mtPres10 s3 _
  have hmem10 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil mtMemNil10 s3 _
  have hreg1' : RegsPreserved [.x28] s s1 := fun r hr => hs1_ne r (by intro he; subst he; exact hr (by simp))
  refine ⟨t, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst10)
    (by simp [mtSym2.res, mtSym10.res]) (by simp [mtSym2.res, mtSym10.res]),
    ?_, (hreg10 .x2 (by decide)).trans hs3_2, (hreg10 .x5 (by decide)).trans hs3_5, (hreg10 .x6 (by decide)).trans hs3_6,
    fun j hj => (getByte_of_memEq hmem10 _).trans (hs3_done j hj),
    fun a ha => (hmem10 a).trans ((hs3_out a ha).trans ((hmem2 a).trans (hs1_mem a))),
    fun r hr => by
      have h2' : r ≠ .x2 := fun h => hr (by subst h; decide)
      have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h6' : r ≠ .x6 := fun h => hr (by subst h; decide)
      have h28' : r ≠ .x28 := fun h => hr (by subst h; decide)
      have h29' : r ≠ .x29 := fun h => hr (by subst h; decide)
      have h30' : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hreg10 r (by simp), hreg3 r (by simp [h5', h6', h28', h30']),
        hreg2 r (by simp [h2', h29']), hreg1' r (by simp [h28'])]⟩
  rw [ht, SymState.toState_pc]
  simp only [mtSym10.res, E.eval, CmpOp.eval, BinOp.eval, hs3_6, hs3_7]
  have hult : BitVec.ult (BitVec.ofNat 64 (0xfff970 + 64 * (w + 1))) 0xfffa70#64 = decide (w + 1 < 4) := by
    unfold BitVec.ult
    rw [bv_ofNat_toNat_of_lt (by omega), show (0xfffa70#64 : Word).toNat = 0xfffa70 from rfl]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  by_cases hc : w + 1 < 4
  · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
  · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega

private theorem word_of_bytes (s : MachineState) (i : Nat) (hi : i < 32)
    (hb : ∀ j < 256, s.getByte (BitVec.ofNat 64 (0xfff970 + j)) = mtOutByte j) :
    s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = BitVec.ofNat 64 (CodeW.Dig.M.tabWord i) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  set b := bit / 8; set r := bit % 8
  have hb8 : b < 8 := by omega
  have hr8 : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s 0xfff970#64 (by decide) i b hb8 (by
    rw [show (0xfff970#64 : Word).toNat = 0xfff970 from rfl]; omega)
  have hadd : (0xfff970#64 : Word) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0xfff970 + 8 * i) :=
    bv_ofNat_add _ _
  rw [hadd, show (0xfff970#64 : Word).toNat = 0xfff970 from rfl, hb (8 * i + b) (by omega),
    mtOutByte_eq_tabWord i hi b hb8] at h1
  have h2 := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD, extractByte_getLsbD] at h2
  simp only [hr8, decide_true, Bool.true_and, show b * 8 + r = bit by omega] at h2
  exact h2.symm

/-- Full `CODE_mt_dec` spec (`1,554` steps): unpacks 32-byte `mtMask` at `0xfffdb0` into
`MidTabAt` at `0xfff970 .. 0xfffa70`, advancing `sp -> 0xfffdd0`, `x6 -> 0xfffa70`, and
preserving all memory outside `[0xfff970, 0xfffa70)`. -/
theorem mt_dec_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_mt_dec)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = 0xfffdb0#64)
    (ht1 : s.getReg .x6 = 0xfff970#64)
    (ht2 : s.getReg .x7 = 0xfffa70#64)
    (hsrc : ∀ w < 4, s.getMem (BitVec.ofNat 64 (0xfffdb0 + 8 * w)) = mtMaskWords.getD w 0#64) :
    ∃ t, Steps image s 1554 1554 t ∧
      t.pc = R + 48#64 ∧
      t.getReg .x2 = 0xfffdd0#64 ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x28, .x29, .x30] s t := by
  have hst0 := symRun_reloc mtSym0 mtIndep0 (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, mtSym0.res, Oblig.all])
  set s0 := mtSym0.res.st.toState s (mtSym0.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs0
  have hreg0 : RegsPreserved [.x5] s s0 := SymState.regsPreserved mtPres0 s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil mtMemNil0 s _
  have hs0pc : s0.pc = R + 4#64 := by rw [hs0, SymState.toState_pc]; simp only [mtSym0.res, E.eval]; bv_omega
  have hs0_5 : s0.getReg .x5 = mtAcc (64 * 0) := by rw [hs0, SymState.toState_getReg]; rfl
  have hs0_2 : s0.getReg .x2 = BitVec.ofNat 64 (0xfffdb0 + 8 * 0) := (hreg0 .x2 (by decide)).trans hsp
  have hs0_6 : s0.getReg .x6 = BitVec.ofNat 64 (0xfff970 + 64 * 0) := (hreg0 .x6 (by decide)).trans ht1
  have hs0_7 : s0.getReg .x7 = 0xfffa70#64 := (hreg0 .x7 (by decide)).trans ht2
  have hsrc_ge : ∀ w < 4, 0xfffa70 ≤ (BitVec.ofNat 64 (0xfffdb0 + 8 * w)).toNat := fun w hw => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  -- 4 outer iterations
  obtain ⟨s1, hst1, hp1, h2_1, h5_1, h6_1, hd1, ho1, hr1⟩ :=
    mt_word_step hcode 0 (by decide) s0 hs0pc hs0_2 hs0_5 hs0_6 hs0_7
      ((hmem0 _).trans (hsrc 0 (by decide))) (fun j hj => absurd hj (Nat.not_lt_zero j))
  obtain ⟨s2, hst2, hp2, h2_2, h5_2, h6_2, hd2, ho2, hr2⟩ :=
    mt_word_step hcode 1 (by decide) s1 (by rw [hp1]; rfl) h2_1 h5_1 h6_1
      ((hr1 .x7 (by decide)).trans hs0_7)
      ((ho1 _ (.inr (hsrc_ge 1 (by decide)))).trans ((hmem0 _).trans (hsrc 1 (by decide)))) hd1
  obtain ⟨s3, hst3, hp3, h2_3, h5_3, h6_3, hd3, ho3, hr3⟩ :=
    mt_word_step hcode 2 (by decide) s2 (by rw [hp2]; rfl) h2_2 h5_2 h6_2
      ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hs0_7))
      ((ho2 _ (.inr (hsrc_ge 2 (by decide)))).trans ((ho1 _ (.inr (hsrc_ge 2 (by decide)))).trans ((hmem0 _).trans (hsrc 2 (by decide))))) hd2
  obtain ⟨s4, hst4, hp4, h2_4, h5_4, h6_4, hd4, ho4, hr4⟩ :=
    mt_word_step hcode 3 (by decide) s3 (by rw [hp3]; rfl) h2_3 h5_3 h6_3
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hs0_7)))
      ((ho3 _ (.inr (hsrc_ge 3 (by decide)))).trans ((ho2 _ (.inr (hsrc_ge 3 (by decide)))).trans ((ho1 _ (.inr (hsrc_ge 3 (by decide)))).trans ((hmem0 _).trans (hsrc 3 (by decide)))))) hd3
  -- 11: sb x0, -1(x6)
  have hs4pc : s4.pc = R + 44#64 := by rw [hp4]; rfl
  have hf11 : fetch image s4 = some (.base (.SB .x6 .x0 0xfff#12)) := by
    rw [CodeAt.fetch_at hcode 11 0xfe030fa3#32 rfl s4 (by rw [hs4pc])]; rfl
  have ha11 : s4.getReg .x6 + signExtend12 0xfff#12 = BitVec.ofNat 64 (0xfff970 + 255) := by
    rw [h6_4]; decide
  have hv11 : accessValid (s4.getReg .x6 + signExtend12 0xfff#12) 1 = true := by
    rw [ha11]; decide
  have hst11 := Steps.of_sb hf11 hv11
  set t := (s4.setByte (s4.getReg .x6 + signExtend12 0xfff#12) ((s4.getReg .x0).truncate 8)).setPC (s4.pc + 4#64) with ht
  have htb : ∀ j < 256, t.getByte (BitVec.ofNat 64 (0xfff970 + j)) = mtOutByte j := fun j hj => by
    rw [ht]; change (s4.setByte (s4.getReg .x6 + signExtend12 0xfff#12) ((s4.getReg .x0).truncate 8)).getByte _ = _
    rw [ha11]
    by_cases h255 : j = 255
    · rw [h255, getByte_setByte_eq]; unfold mtOutByte; simp; rfl
    · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega))]
      unfold mtOutByte; rw [if_neg h255]; exact hd4 j hj
  have ht_out : ∀ a : Word, a.toNat < 0xfff970 ∨ 0xfffa70 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha => by
    have hs4t : t.getMem a = s4.getMem a := by
      rw [ht]; change (s4.setByte (s4.getReg .x6 + signExtend12 0xfff#12) _).getMem a = _
      rw [ha11, getMem_setByte_ne _ _ _ _ (fun h => by
        have h' := congrArg BitVec.toNat h
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
    exact hs4t.trans ((ho4 a ha).trans ((ho3 a ha).trans ((ho2 a ha).trans ((ho1 a ha).trans (hmem0 a)))))
  have hreg_all : RegsPreserved [.x2, .x5, .x6, .x28, .x29, .x30] s t := fun r hr => by
    have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
    change s4.getReg r = s.getReg r
    rw [hr4 r hr, hr3 r hr, hr2 r hr, hr1 r hr, hreg0 r (by simp [h5'])]
  refine ⟨t, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst11)
    (by simp [mtSym0.res]) (by simp [mtSym0.res]),
    by show s4.pc + 4#64 = _; rw [hs4pc, BitVec.add_assoc]; rfl,
    h2_4, h6_4, fun i hi => word_of_bytes t i hi htb, ht_out, hreg_all⟩

end ShrincsGolfCandidate.S2769.Machine.MtDec
