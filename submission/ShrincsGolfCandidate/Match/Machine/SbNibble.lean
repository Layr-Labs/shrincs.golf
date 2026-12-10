import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# In-place nibble unpacker for `RO_SB` (last 18 words / 144 bytes of `roBytes`)

All 144 bytes of `RO_SB` (`0xffff70 .. 0x1000000`) lie in `0 .. 10`, so each pair of adjacent bytes
packs into a single byte `lo | (hi <<< 4)` stored at `0xffffb8 .. 0x1000000` (72 bytes).
At iteration `k ∈ 0 .. 71`, the unpacker reads `0xffffb8 + k` and writes `0xffff70 + 2 * k` and
`0xffff70 + 2 * k + 1`. Because `2 * k + 1 < 72 + k` for all `k < 71` (and at `k = 71`, `src[71]`
is read before `dst[142..143]` are written), the forward in-place expansion never clobbers any
unread packed byte.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SbNibble

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Relocatable 9-instruction in-place nibble unpacker (`36 B`, `577` cycles). -/
def CODE_sb_nib : List (BitVec 32) := [
  0x010002b7#32, 0x00014383#32, 0x00f3fe13#32, 0x01c30023#32, 0x0043d393#32, 0x007300a3#32,
  0x00110113#32, 0x00230313#32, 0xfe5362e3#32]

/-- The 72 packed nibble bytes for `roWords[160..177]`. -/
def sbNibbles : List Byte := [
  144#8, 104#8, 64#8, 101#8, 135#8, 104#8, 64#8, 68#8, 118#8, 136#8, 6#8, 68#8, 102#8, 136#8, 5#8, 68#8, 100#8, 135#8, 64#8, 137#8, 6#8, 84#8, 118#8, 136#8,
  6#8, 68#8, 118#8, 136#8, 6#8, 68#8, 102#8, 136#8, 5#8, 68#8, 100#8, 135#8, 64#8, 137#8, 6#8, 84#8, 118#8, 136#8, 6#8, 68#8, 100#8, 135#8, 104#8, 64#8,
  100#8, 134#8, 88#8, 64#8, 100#8, 135#8, 64#8, 148#8, 104#8, 64#8, 101#8, 135#8, 104#8, 64#8, 100#8, 135#8, 104#8, 64#8, 100#8, 134#8, 88#8, 64#8, 100#8, 135#8]

/-- Unpacked byte `j < 144` of `RO_SB`. -/
def sbByte (j : Nat) : Byte :=
  let b := sbNibbles.getD (j / 2) 0#8
  if j % 2 = 0 then b &&& 15#8 else b >>> 4

theorem sbByte_eq_roWord : ∀ i < 18, ∀ b < 8,
    sbByte (8 * i + b) = extractByte (roWords.getD (160 + i) 0) b := by decide +kernel

private theorem lo_nib_eq (b : BitVec 8) :
    ((b.zeroExtend 64) &&& 15#64).truncate 8 = b &&& 15#8 := by
  revert b; decide

private theorem hi_nib_eq (b : BitVec 8) :
    ((b.zeroExtend 64) >>> 4).truncate 8 = b >>> 4 := by
  revert b; decide

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private def nibBlk0 : List (BitVec 32) := (CODE_sb_nib.drop 0).take 1
private def nibBlk2 : List (BitVec 32) := (CODE_sb_nib.drop 2).take 1
private def nibBlk4 : List (BitVec 32) := (CODE_sb_nib.drop 4).take 1
private def nibBlk6 : List (BitVec 32) := (CODE_sb_nib.drop 6).take 3

shrincs_block nibSym0 := symRun {} nibBlk0 0x1000#64 2
shrincs_block nibSym2 := symRun {} nibBlk2 0x1000#64 2
shrincs_block nibSym4 := symRun {} nibBlk4 0x1000#64 2
shrincs_block nibSym6 := symRun {} nibBlk6 0x1000#64 4

private theorem nibIndep0 : allPcIndep nibBlk0 = true := rfl
private theorem nibIndep2 : allPcIndep nibBlk2 = true := rfl
private theorem nibIndep4 : allPcIndep nibBlk4 = true := rfl
private theorem nibIndep6 : allPcIndep nibBlk6 = true := rfl
private theorem nibPres0 : regFilePreserved [.x5] nibSym0.res.st.regs = true := rfl
private theorem nibPres2 : regFilePreserved [.x28] nibSym2.res.st.regs = true := rfl
private theorem nibPres4 : regFilePreserved [.x7] nibSym4.res.st.regs = true := rfl
private theorem nibPres6 : regFilePreserved [.x2, .x6] nibSym6.res.st.regs = true := rfl
private theorem nibMemNil0 : nibSym0.res.st.mem = [] := rfl
private theorem nibMemNil2 : nibSym2.res.st.mem = [] := rfl
private theorem nibMemNil4 : nibSym4.res.st.mem = [] := rfl
private theorem nibMemNil6 : nibSym6.res.st.mem = [] := rfl

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

/-- One iteration `k < 72` of the nibble unpacker (`8` steps). -/
private theorem nib_iter {image : Image} {R : Word} (hcode : CodeAt image R CODE_sb_nib)
    (k : Nat) (hk : k < 72) (s : MachineState) (hpc : s.pc = R + 4#64)
    (h5 : s.getReg .x5 = 0x1000000#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + k))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * k))
    (hb : s.getByte (BitVec.ofNat 64 (0xffffb8 + k)) = sbNibbles.getD k 0#8) :
    ∃ t, Steps image s 8 8 t ∧
      t.pc = (if k + 1 < 72 then R + 4#64 else R + 36#64) ∧
      t.getReg .x5 = 0x1000000#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + (k + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * (k + 1)) ∧
      t.getByte (BitVec.ofNat 64 (0xffff70 + 2 * k)) = sbByte (2 * k) ∧
      t.getByte (BitVec.ofNat 64 (0xffff70 + (2 * k + 1))) = sbByte (2 * k + 1) ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xffff70 + 2 * k) →
        a ≠ BitVec.ofNat 64 (0xffff70 + (2 * k + 1)) → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x7, .x28] s t := by
  -- 1: lbu t2, 0(sp)
  have hf1 : fetch image s = some (.base (.LBU .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 0x00014383#32 rfl s (by rw [hpc])]; rfl
  have ha1 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xffffb8 + k) := by
    rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv1 : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [ha1]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst1 := Steps.of_lbu hf1 hv1
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = (sbNibbles.getD k 0#8).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1, hb]
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 2: andi t3, t2, 15
  have hst2 := symRun_reloc nibSym2 nibIndep2 (CodeAt.sub hcode 2 1 (by decide)) s1 hs1pc
    (by simp [Result.obligs, nibSym2.res, Oblig.all])
  set s2 := nibSym2.res.st.toState s1 (nibSym2.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved nibPres2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil nibMemNil2 s1 _
  have hs2pc : s2.pc = R + 12#64 := by
    rw [hs2, SymState.toState_pc]; simp only [nibSym2.res, E.eval]; bv_omega
  have hs2_28 : s2.getReg .x28 = (sbNibbles.getD k 0#8).zeroExtend 64 &&& 15#64 := by
    rw [hs2, SymState.toState_getReg]; simp only [nibSym2.res, RegFile.get, E.eval, BinOp.eval, hs1_7]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * k) := by
    rw [hreg2 .x6 (by decide), hs1_ne .x6 (by decide), h6]
  -- 3: sb t3, 0(t1)
  have hf3 : fetch image s2 = some (.base (.SB .x6 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x01c30023#32 rfl s2 (by rw [hs2pc])]; rfl
  have ha3 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xffff70 + 2 * k) := by
    rw [hs2_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv3 : accessValid (s2.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [ha3]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst3 := Steps.of_sb hf3 hv3
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).setPC (s2.pc + 4#64) with hs3
  have hs3pc : s3.pc = R + BitVec.ofNat 64 (4 * 4) := by
    show s2.pc + 4#64 = _; rw [hs2pc, BitVec.add_assoc]; rfl
  have hs3_reg : ∀ r, s3.getReg r = s2.getReg r := fun r => rfl
  have hs3_b0 : s3.getByte (BitVec.ofNat 64 (0xffff70 + 2 * k)) = sbByte (2 * k) := by
    rw [hs3]; change (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).getByte _ = _
    rw [ha3, getByte_setByte_eq, hs2_28, lo_nib_eq]
    unfold sbByte; simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hs3_bne : ∀ a, a ≠ BitVec.ofNat 64 (0xffff70 + 2 * k) → s3.getByte a = s2.getByte a := fun a ha => by
    rw [hs3]; change (s2.setByte (s2.getReg .x6 + signExtend12 0#12) _).getByte a = _
    rw [ha3, getByte_setByte_ne _ _ _ _ ha]
  have hs3_mlo : ∀ a : Word, a.toNat < 0xffff70 → s3.getMem a = s2.getMem a := fun a ha => by
    rw [hs3]; change (s2.setByte (s2.getReg .x6 + signExtend12 0#12) _).getMem a = _
    rw [ha3, getMem_setByte_ne _ _ _ _ (fun h => by
      have h' := congrArg BitVec.toNat h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
  -- 4: srli t2, t2, 4
  have hst4 := symRun_reloc nibSym4 nibIndep4 (CodeAt.sub hcode 4 1 (by decide)) s3 hs3pc
    (by simp [Result.obligs, nibSym4.res, Oblig.all])
  set s4 := nibSym4.res.st.toState s3 (nibSym4.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs4
  have hreg4 : RegsPreserved [.x7] s3 s4 := SymState.regsPreserved nibPres4 s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil nibMemNil4 s3 _
  have hs4pc : s4.pc = R + 20#64 := by
    rw [hs4, SymState.toState_pc]; simp only [nibSym4.res, E.eval]; bv_omega
  have hs4_7 : s4.getReg .x7 = (sbNibbles.getD k 0#8).zeroExtend 64 >>> 4 := by
    rw [hs4, SymState.toState_getReg]
    simp only [nibSym4.res, RegFile.get, E.eval, BinOp.eval, hs3_reg .x7, hreg2 .x7 (by decide), hs1_7]; rfl
  have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * k) := by
    rw [hreg4 .x6 (by decide), hs3_reg .x6, hs2_6]
  -- 5: sb t2, 1(t1)
  have hf5 : fetch image s4 = some (.base (.SB .x6 .x7 1#12)) := by
    rw [CodeAt.fetch_at hcode 5 0x007300a3#32 rfl s4 (by rw [hs4pc])]; rfl
  have ha5 : s4.getReg .x6 + signExtend12 1#12 = BitVec.ofNat 64 (0xffff70 + (2 * k + 1)) := by
    rw [hs4_6, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hv5 : accessValid (s4.getReg .x6 + signExtend12 1#12) 1 = true := by
    rw [ha5]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst5 := Steps.of_sb hf5 hv5
  set s5 := (s4.setByte (s4.getReg .x6 + signExtend12 1#12) ((s4.getReg .x7).truncate 8)).setPC (s4.pc + 4#64) with hs5
  have hs5pc : s5.pc = R + BitVec.ofNat 64 (4 * 6) := by
    show s4.pc + 4#64 = _; rw [hs4pc, BitVec.add_assoc]; rfl
  have hs5_reg : ∀ r, s5.getReg r = s4.getReg r := fun r => rfl
  have hs5_b1 : s5.getByte (BitVec.ofNat 64 (0xffff70 + (2 * k + 1))) = sbByte (2 * k + 1) := by
    rw [hs5]; change (s4.setByte (s4.getReg .x6 + signExtend12 1#12) ((s4.getReg .x7).truncate 8)).getByte _ = _
    rw [ha5, getByte_setByte_eq, hs4_7, hi_nib_eq]
    unfold sbByte
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [hdiv, hmod]
  have hs5_bne : ∀ a, a ≠ BitVec.ofNat 64 (0xffff70 + (2 * k + 1)) → s5.getByte a = s4.getByte a := fun a ha => by
    rw [hs5]; change (s4.setByte (s4.getReg .x6 + signExtend12 1#12) _).getByte a = _
    rw [ha5, getByte_setByte_ne _ _ _ _ ha]
  have hs5_mlo : ∀ a : Word, a.toNat < 0xffff70 → s5.getMem a = s4.getMem a := fun a ha => by
    rw [hs5]; change (s4.setByte (s4.getReg .x6 + signExtend12 1#12) _).getMem a = _
    rw [ha5, getMem_setByte_ne _ _ _ _ (fun h => by
      have h' := congrArg BitVec.toNat h
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h'; omega)]
  -- 6..8: addi sp, sp, 1; addi t1, t1, 2; bltu t1, t0, nib_lp
  have hst6 := symRun_reloc nibSym6 nibIndep6 (CodeAt.sub hcode 6 3 (by decide)) s5 hs5pc
    (by simp [Result.obligs, nibSym6.res, Oblig.all])
  set t := nibSym6.res.st.toState s5 (nibSym6.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with ht
  have hreg6 : RegsPreserved [.x2, .x6] s5 t := SymState.regsPreserved nibPres6 s5 _
  have hmem6 : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil nibMemNil6 s5 _
  have hs5_5 : s5.getReg .x5 = 0x1000000#64 := by
    rw [hs5_reg, hreg4 .x5 (by decide), hs3_reg, hreg2 .x5 (by decide), hs1_ne .x5 (by decide), h5]
  have hs5_2 : s5.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + k) := by
    rw [hs5_reg, hreg4 .x2 (by decide), hs3_reg, hreg2 .x2 (by decide), hs1_ne .x2 (by decide), h2]
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * k) := by
    rw [hs5_reg, hs4_6]
  refine ⟨t, Steps.of_eq (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6)
    (by simp [nibSym2.res, nibSym4.res, nibSym6.res]) (by simp [nibSym2.res, nibSym4.res, nibSym6.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [nibSym6.res, E.eval, CmpOp.eval, BinOp.eval, hs5_5, hs5_6, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xffff70 + 2 * k + 2)) 0x1000000#64 = decide (k + 1 < 72) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), show (0x1000000#64 : Word).toNat = 0x1000000 from rfl]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : k + 1 < 72
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hreg6 .x5 (by decide), hs5_5]
  · rw [ht, SymState.toState_getReg]
    simp only [nibSym6.res, RegFile.get, E.eval, BinOp.eval, hs5_2, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [nibSym6.res, RegFile.get, E.eval, BinOp.eval, hs5_6, bv_ofNat_add]
    congr 1
  · rw [getByte_of_memEq hmem6, hs5_bne _ (ofNat_ne (by omega) (by omega) (by omega)),
      getByte_of_memEq hmem4, hs3_b0]
  · rw [getByte_of_memEq hmem6, hs5_b1]
  · intro a ha0 ha1
    rw [getByte_of_memEq hmem6, hs5_bne a ha1, getByte_of_memEq hmem4, hs3_bne a ha0,
      getByte_of_memEq hmem2, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmem6 a, hs5_mlo a ha, hmem4 a, hs3_mlo a ha, hmem2 a, hs1_mem a]
  · intro r hr
    have h7 : r ≠ .x7 := fun h => hr (by rw [h]; simp)
    have h28 : r ≠ .x28 := fun h => hr (by rw [h]; simp)
    rw [hreg6 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs5_reg, hreg4 r (by simpa using h7), hs3_reg, hreg2 r (by simpa using h28), hs1_ne r h7]

/-- Loop over iterations `k .. 71` (`8 * (n + 1)` steps). -/
private theorem nib_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_sb_nib) :
    ∀ n k (s : MachineState), k + n = 71 → s.pc = R + 4#64 →
      s.getReg .x5 = 0x1000000#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + k) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * k) →
      (∀ j < 2 * k, s.getByte (BitVec.ofNat 64 (0xffff70 + j)) = sbByte j) →
      (∀ j, k ≤ j → j < 72 → s.getByte (BitVec.ofNat 64 (0xffffb8 + j)) = sbNibbles.getD j 0#8) →
      ∃ t, Steps image s (8 * (n + 1)) (8 * (n + 1)) t ∧
        t.pc = R + 36#64 ∧
        t.getReg .x5 = 0x1000000#64 ∧
        t.getReg .x2 = 0x1000000#64 ∧
        t.getReg .x6 = 0x1000000#64 ∧
        (∀ j < 144, t.getByte (BitVec.ofNat 64 (0xffff70 + j)) = sbByte j) ∧
        (∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x6, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro k s hkn hpc h5 h2 h6 hdone hsrc
    obtain rfl : k = 71 := by omega
    obtain ⟨t, hst, htpc, ht5, ht2, ht6, htb0, htb1, htbne, hmlo, hreg⟩ :=
      nib_iter hcode 71 (by decide) s hpc h5 h2 h6 (hsrc 71 le_rfl (by decide))
    refine ⟨t, hst, by rw [htpc]; rfl, ht5, ht2, ht6, ?_, hmlo, hreg⟩
    intro j hj
    by_cases h142 : j = 142
    · rw [h142]; exact htb0
    · by_cases h143 : j = 143
      · rw [h143]; exact htb1
      · rw [htbne _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))]
        exact hdone j (by omega)
  | succ n ih =>
    intro k s hkn hpc h5 h2 h6 hdone hsrc
    obtain ⟨t1, hst1, ht1pc, ht15, ht12, ht16, ht1b0, ht1b1, ht1bne, ht1mlo, hreg1⟩ :=
      nib_iter hcode k (by omega) s hpc h5 h2 h6 (hsrc k le_rfl (by omega))
    have ht1pc' : t1.pc = R + 4#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht5, ht2, ht6, htdone, htmlo, hreg⟩ := ih (k + 1) t1 (by omega) ht1pc' ht15 ht12 ht16
      (fun j hj => by
        by_cases hj0 : j = 2 * k
        · rw [hj0]; exact ht1b0
        · by_cases hj1 : j = 2 * k + 1
          · rw [hj1]; exact ht1b1
          · rw [ht1bne _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))]
            exact hdone j (by omega))
      (fun j h1 h2 => by
        rw [ht1bne _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))]
        exact hsrc j (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht5, ht2, ht6, htdone,
      fun a ha => (htmlo a ha).trans (ht1mlo a ha),
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩

private theorem word_of_bytes (s : MachineState) (i : Nat) (hi : i < 18)
    (hb : ∀ j < 144, s.getByte (BitVec.ofNat 64 (0xffff70 + j)) = sbByte j) :
    s.getMem (BitVec.ofNat 64 (0xffff70 + 8 * i)) = roWords.getD (160 + i) 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  set b := bit / 8; set r := bit % 8
  have hb8 : b < 8 := by omega
  have hr8 : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s 0xffff70#64 (by decide) i b hb8 (by
    rw [show (0xffff70#64 : Word).toNat = 0xffff70 from rfl]; omega)
  have hadd : (0xffff70#64 : Word) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0xffff70 + 8 * i) :=
    bv_ofNat_add _ _
  rw [hadd, show (0xffff70#64 : Word).toNat = 0xffff70 from rfl, hb (8 * i + b) (by omega),
    sbByte_eq_roWord i hi b hb8] at h1
  have h2 := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD, extractByte_getLsbD] at h2
  simp only [hr8, decide_true, Bool.true_and, show b * 8 + r = bit by omega] at h2
  exact h2.symm

/-- Full in-place `RO_SB` nibble unpacker from entry `R` to `R + 36` (`577` steps). -/
theorem sb_nib_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_sb_nib)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 0xffffb8)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 0xffff70)
    (hnib : ∀ k < 72, s.getByte (BitVec.ofNat 64 (0xffffb8 + k)) = sbNibbles.getD k 0#8) :
    ∃ t, Steps image s 577 577 t ∧
      t.pc = R + 36#64 ∧
      t.getReg .x5 = 0x1000000#64 ∧
      t.getReg .x2 = 0x1000000#64 ∧
      t.getReg .x6 = 0x1000000#64 ∧
      (∀ i < 18, t.getMem (BitVec.ofNat 64 (0xffff70 + 8 * i)) = roWords.getD (160 + i) 0) ∧
      (∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  have hst0 := symRun_reloc nibSym0 nibIndep0 (CodeAt.sub hcode 0 1 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, nibSym0.res, Oblig.all])
  set s1 := nibSym0.res.st.toState s (nibSym0.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved nibPres0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nibMemNil0 s _
  have hs1pc : s1.pc = R + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [nibSym0.res, E.eval]; bv_omega
  have hs1_5 : s1.getReg .x5 = 0x1000000#64 := by
    rw [hs1, SymState.toState_getReg]; simp [nibSym0.res, RegFile.get, E.eval]
  obtain ⟨t, hstL, htpc, ht5, ht2, ht6, htb, htmlo, hregL⟩ := nib_loop hcode 71 0 s1 rfl hs1pc hs1_5
    (by rw [hreg0 .x2 (by decide), hsp])
    (by rw [hreg0 .x6 (by decide), ht1])
    (fun j hj => absurd hj (Nat.not_lt_zero j))
    (fun j _ hj => by rw [getByte_of_memEq hmem0]; exact hnib j hj)
  refine ⟨t, Steps.of_eq (hst0.trans hstL) (by simp [nibSym0.res]) (by simp [nibSym0.res]),
    htpc, ht5, ht2, ht6, fun i hi => word_of_bytes t i hi htb,
    fun a ha => (htmlo a ha).trans (hmem0 a),
    hreg0.trans hregL (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.SbNibble
