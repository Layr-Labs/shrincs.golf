import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Bgs4-S1 RV64IM Table Initialization & 120-Bit Counter Codec Proofs (`TablesAndCtrs.lean`)

Verified specs (zero dependency on `Codebook` or `Scheme`):
1. `initTables_spec`: populates `ADDR_CCAP[0..6]` (`[2,4,4,4,4,4,5]`) and `ADDR_HT_PARAMS[0..3]`
   (shared identically between `signImage` and `verifyImage`).
2. `packCtrs_spec`: packs `ADDR_CTRS[0..4]` (`26 + 23 + 23 + 24 + 24 = 120` bits) into
   `LAYOUT_SIG + OFF_CTR .. LAYOUT_SIG + OFF_CTR + 14` (`signImage`).
3. `unpackCtrs_spec`: unpacks `LAYOUT_SIG + OFF_CTR .. LAYOUT_SIG + OFF_CTR + 14` into
   `ADDR_CTRS[0..4]` with ZERO mutation of signature memory (`verifyImage`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ============================================================================
    SECTION 1: `init_tables` (`93` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[2, 4, 4, 4, 4, 4, 5]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds all 10 layer parameters. -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let base := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem base = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (base + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (base + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (base + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (base + 32#64) = BitVec.ofNat 64 (htL0 l) ∧
    s.getMem (base + 40#64) = BitVec.ofNat 64 (htL1 l) ∧
    s.getMem (base + 48#64) = BitVec.ofNat 64 (htW l ^ htL0 l) ∧
    s.getMem (base + 56#64) = BitVec.ofNat 64 (htW l ^ htL1 l) ∧
    s.getMem (base + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (base + 72#64) = BitVec.ofNat 64 (htSigBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

private def itBlkCcapBase : List (BitVec 32) := (initTablesCode.drop 0).take 2
private def itBlkHt : List (BitVec 32) := (initTablesCode.drop 16).take 76

set_option maxRecDepth 8000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 32000 in
shrincs_block itSymHt := symRun {} itBlkHt 0x1000#64 96

private theorem itIndepCcapBase : allPcIndep itBlkCcapBase = true := rfl
set_option maxRecDepth 16000 in
private theorem itIndepHt : allPcIndep itBlkHt = true := rfl

private theorem itPresCcapBase : regFilePreserved initTablesClob itSymCcapBase.res.st.regs = true := rfl
private theorem itMemNilCcapBase : itSymCcapBase.res.st.mem = [] := rfl
private theorem itPresHt : regFilePreserved initTablesClob itSymHt.res.st.regs = true := rfl
/-- Single step for `addi x6, x0, imm` (`li t1, imm`). -/
private theorem Steps.of_li_x6 {image : Image} {s : MachineState} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI .x6 .x0 imm))) :
    Steps image s 1 1 ((s.setReg .x6 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI .x6 .x0 imm)) =
      some ((s.setReg .x6 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg]
  exact Steps.step hf hs (Steps.refl _)

/-- Helper: step a `li t1, val; sb t1, off(t0)` pair writing byte `val` at `ADDR_CCAP + off`. -/
private theorem step_ccap_pair {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (idx : Nat) (val : Nat) (off : BitVec 12) (wLi wSb : BitVec 32)
    (hwLi : initTablesCode[idx]? = some wLi)
    (hwSb : initTablesCode[idx + 1]? = some wSb)
    (hdLi : decodeInstruction wLi = some (.base (.ADDI .x6 .x0 (BitVec.ofNat 12 val))))
    (hdSb : decodeInstruction wSb = some (.base (.SB .x5 .x6 off)))
    (hval : val < 128) (hoff : off.toNat < 8)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (hx5 : s.getReg .x5 = ADDR_CCAP) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      t.getReg .x5 = ADDR_CCAP ∧
      RegsPreserved initTablesClob s t ∧
      t.getByte (ADDR_CCAP + signExtend12 off) = BitVec.ofNat 8 val ∧
      (∀ a : Word, a ≠ ADDR_CCAP + signExtend12 off → t.getByte a = s.getByte a) ∧
      MemEqOutside [(0x1320, 0x1328)] s t := by
  have hfLi : fetch image s = some (.base (.ADDI .x6 .x0 (BitVec.ofNat 12 val))) := by
    rw [CodeAt.fetch_at hcode idx wLi hwLi s hpc, hdLi]
  have hst1 := Steps.of_li_x6 hfLi
  set s1 := (s.setReg .x6 (signExtend12 (BitVec.ofNat 12 val))).setPC (s.pc + 4#64)
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  have hfSb : fetch image s1 = some (.base (.SB .x5 .x6 off)) := by
    rw [CodeAt.fetch_at hcode (idx + 1) wSb hwSb s1 hpc1, hdSb]
  have hs1x5 : s1.getReg .x5 = ADDR_CCAP := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x6 .x5 _ (by decide), hx5]
  have hs1x6 : s1.getReg .x6 = signExtend12 (BitVec.ofNat 12 val) := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hse_off : (signExtend12 off).toNat = off.toNat := by
    unfold signExtend12
    rw [BitVec.toNat_signExtend]
    have hmsb : off.msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false (by omega)]
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have haddr_nat : (ADDR_CCAP + signExtend12 off).toNat = 0x1320 + off.toNat := by
    rw [BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide, hse_off]
    exact Nat.mod_eq_of_lt (by omega)
  have hv : accessValid (s1.getReg .x5 + signExtend12 off) 1 = true := by
    rw [hs1x5]
    exact accessValid_of_nat _ 1 (by rw [haddr_nat]; simp [MEMORY_BYTES]; omega) (by omega)
  have hst2 := Steps.of_sb hfSb hv
  set t := (s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC (s1.pc + 4#64)
  have htrunc : (signExtend12 (BitVec.ofNat 12 val)).truncate 8 = BitVec.ofNat 8 val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, signExtend12, BitVec.toNat_signExtend,
      BitVec.toNat_ofNat]
    have hmsb : (BitVec.ofNat 12 val).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : val < 2 ^ 12),
          decide_eq_false (by omega)]
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega : val < 2 ^ 12), Nat.mod_eq_of_lt (by omega : val < 2 ^ 64)]
  refine ⟨t, Steps.of_eq (hst1.trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.pc + 4#64 = _
    rw [hpc1, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · dsimp only [t]
    rw [MachineState.getReg_setPC]
    exact hs1x5
  · have hr1 : RegsPreserved initTablesClob s s1 :=
      (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hr2 : RegsPreserved initTablesClob s1 t :=
      (setByte_regsPreserved initTablesClob s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hr1.trans hr2 (fun _ h => h) (fun _ h => h)
  · dsimp only [t]
    have hgb : ((s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC
        (s1.pc + 4#64)).getByte (ADDR_CCAP + signExtend12 off) =
        (s1.setByte (ADDR_CCAP + signExtend12 off) ((s1.getReg .x6).truncate 8)).getByte
          (ADDR_CCAP + signExtend12 off) := by
      unfold MachineState.getByte; rw [MachineState.getMem_setPC, hs1x5]
    rw [hgb, getByte_setByte_eq, hs1x6, htrunc]
  · intro a hne
    dsimp only [t]
    have hgb : ((s1.setByte (s1.getReg .x5 + signExtend12 off) ((s1.getReg .x6).truncate 8)).setPC
        (s1.pc + 4#64)).getByte a =
        (s1.setByte (ADDR_CCAP + signExtend12 off) ((s1.getReg .x6).truncate 8)).getByte a := by
      unfold MachineState.getByte; rw [MachineState.getMem_setPC, hs1x5]
    rw [hgb, getByte_setByte_ne _ _ _ _ hne]
    unfold MachineState.getByte
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro a ha
    have h1 := ha (0x1320, 0x1328) (by simp)
    dsimp only [t]
    rw [MachineState.getMem_setPC, hs1x5]
    rw [getMem_setByte_ne]
    · dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    · intro heq
      have htn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, haddr_nat] at htn
      simp at h1; omega

/-- Lookup of a closed address in a symbolic memory whose keys are closed and values constant. -/
private def lookC : SymMem → Word → Option Word
  | [], _ => none
  | (⟨none, k⟩, .c v) :: ws, a => if a = k then some v else lookC ws a
  | (⟨none, k⟩, _) :: ws, a => if a = k then none else lookC ws a
  | (⟨some _, _⟩, _) :: _, _ => none

private theorem lookC_sound (s : MachineState) : ∀ (L : SymMem) (a v : Word), lookC L a = some v →
    memEval s L a = v
  | [], _, _, h => by simp [lookC] at h
  | (⟨none, k⟩, e) :: ws, a, v, h => by
    simp only [memEval, Addr.eval]
    by_cases hk : a = k
    · cases e <;> simp [lookC, hk] at h ⊢
      exact h
    · simp only [hk, if_false]
      cases e <;> simp only [lookC, if_neg hk] at h <;> exact lookC_sound s ws a v h
  | (⟨some _, _⟩, _) :: _, _, _, h => by simp [lookC] at h

/-- All keys closed and inside `[lo, hi)`. -/
private def keysIn (lo hi : Nat) : SymMem → Bool
  | [] => true
  | (⟨none, k⟩, _) :: ws => decide (lo ≤ k.toNat ∧ k.toNat < hi) && keysIn lo hi ws
  | (⟨some _, _⟩, _) :: _ => false

private theorem memEval_out (s : MachineState) (lo hi : Nat) : ∀ (L : SymMem) (a : Word),
    keysIn lo hi L = true → (a.toNat < lo ∨ hi ≤ a.toNat) → memEval s L a = s.getMem a
  | [], _, _, _ => rfl
  | (⟨none, k⟩, e) :: ws, a, h, ha => by
    simp only [keysIn, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [memEval, Addr.eval]
    have hk : ¬ a = k := by rintro rfl; omega
    simp only [hk, if_false]
    exact memEval_out s lo hi ws a h.2 ha
  | (⟨some _, _⟩, _) :: _, _, h, _ => by simp [keysIn] at h

set_option maxRecDepth 16000 in
private theorem itKeysHt : keysIn 0x2c00 0x2e00 itSymHt.res.st.mem = true := by decide

private theorem itOblHt (s : MachineState) : itSymHt.res.obligs s := by
  simp [Result.obligs, itSymHt.res, Oblig.all]

private theorem itOutHt (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c00, 0x2e00)] s (itSymHt.res.st.toState s pc) := by
  intro a ha
  have h1 := ha (0x2c00, 0x2e00) (by simp)
  rw [SymState.toState_getMem]
  exact memEval_out s 0x2c00 0x2e00 _ a itKeysHt (by omega)

/-- The ten parameters of layer `l` as closed lookups in the HT block's final memory. -/
private def htRow (l : Nat) : List Nat :=
  [htHeight l, htL l, htW l, htV l, htL0 l, htL1 l, htW l ^ htL0 l, htW l ^ htL1 l, htMaxCtr l, htSigBase l]

set_option maxRecDepth 32000 in
private theorem itLookHt : ∀ l < 4, ∀ k < 10,
    lookC itSymHt.res.st.mem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * k)) =
      some (BitVec.ofNat 64 ((htRow l).getD k 0)) := by
  decide

private theorem itValsHt (s : MachineState) (pc : Word) : HtParamsTableAt (itSymHt.res.st.toState s pc) := by
  intro l hl
  have hv : ∀ k < 10, (itSymHt.res.st.toState s pc).getMem
      (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * k)) =
      BitVec.ofNat 64 ((htRow l).getD k 0) := fun k hk => by
    rw [SymState.toState_getMem]; exact lookC_sound s _ _ _ (itLookHt l hl k hk)
  exact ⟨by simpa [htRow] using hv 0 (by omega), by simpa [htRow] using hv 1 (by omega),
    by simpa [htRow] using hv 2 (by omega), by simpa [htRow] using hv 3 (by omega),
    by simpa [htRow] using hv 4 (by omega), by simpa [htRow] using hv 5 (by omega),
    by simpa [htRow] using hv 6 (by omega), by simpa [htRow] using hv 7 (by omega),
    by simpa [htRow] using hv 8 (by omega), by simpa [htRow] using hv 9 (by omega)⟩

set_option maxRecDepth 8000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 93 138 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubHt : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) itBlkHt := CodeAt.sub hcode 16 76 (by decide)
  have hret_code : initTablesCode[92]? = some 0x00008067#32 := rfl
  -- Step 0: load ADDR_CCAP into x5
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..7: write C_CAP[0..6] = [2, 4, 4, 4, 4, 4, 5]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1⟩ := step_ccap_pair hcode 2 2 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2⟩ := step_ccap_pair hcode 4 4 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3⟩ := step_ccap_pair hcode 6 4 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4⟩ := step_ccap_pair hcode 8 4 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5⟩ := step_ccap_pair hcode 10 4 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_pair hcode 12 4 5#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5
  obtain ⟨s7, hst7, hs7_pc, hs7_x5, hr7, hb6, hbne7, hm7⟩ := step_ccap_pair hcode 14 5 6#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s6 hs6_pc hs6_x5
  have hccap7 : CCapTableAt s7 := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbne7 _ (by decide), hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide), hbne2 _ (by decide)]; exact hb0
    · rw [hbne7 _ (by decide), hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide)]; exact hb1
    · rw [hbne7 _ (by decide), hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide)]; exact hb2
    · rw [hbne7 _ (by decide), hbne6 _ (by decide), hbne5 _ (by decide)]; exact hb3
    · rw [hbne7 _ (by decide), hbne6 _ (by decide)]; exact hb4
    · rw [hbne7 _ (by decide)]; exact hb5
    · exact hb6
  -- Step 8: write HT_PARAMS[0..3] (one straight-line block)
  have hstHt := symRun_reloc itSymHt itIndepHt hsubHt s7 hs7_pc (itOblHt s7)
  set s8 := itSymHt.res.st.toState s7 (itSymHt.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 92) := by
    simp only [s8, SymState.toState_pc, itSymHt.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x130#64
  have hstRet := Steps.of_ret hcode 92 hret_code s8 hs8_pc
  set t := s8.setPC (s8.getReg .x1 &&& ~~~1#64)
  have hsteps_all : Steps image s 93 138 t :=
    Steps.of_eq (((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstHt).trans hstRet) rfl rfl
  have hregs_s8 : RegsPreserved initTablesClob s s8 :=
    (((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      hr7 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresHt s7 _) (fun _ h => h) (fun _ h => h)
  have hm_lift_ccap : ∀ {u v : MachineState}, MemEqOutside [(0x1320, 0x1328)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x1320, 0x1328) (by simp [initTablesMem]))
  have hm_lift_ht : ∀ {u v : MachineState}, MemEqOutside [(0x2c00, 0x2e00)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x2c00, 0x2e00) (by simp [initTablesMem]))
  have hm_s7_s8 : MemEqOutside [(0x2c00, 0x2e00)] s7 s8 := itOutHt s7 _
  have hm_all : MemEqOutside initTablesMem s t :=
    ((((((((hm0.trans (hm_lift_ccap hm1)).trans (hm_lift_ccap hm2)).trans (hm_lift_ccap hm3)).trans
      (hm_lift_ccap hm4)).trans (hm_lift_ccap hm5)).trans (hm_lift_ccap hm6)).trans
      (hm_lift_ccap hm7)).trans (hm_lift_ht hm_s7_s8)).trans (setPC_memEqOutside initTablesMem s8 _)
  refine ⟨t, hsteps_all, ?_, ?_, ?_,
    hregs_s8.trans (setPC_regsPreserved [] s8 _) (fun _ h => h) (by simp), hm_all⟩
  · change s8.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s8 .x1 (by decide)]
  · intro j hj
    have hbyte_eq : t.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s7.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
      unfold MachineState.getByte
      rw [MachineState.getMem_setPC]
      congr 1
      apply hm_s7_s8
      intro r hr; simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbyte_eq]; exact hccap7 j hj
  · intro l hl
    simpa only [t, MachineState.getMem_setPC] using itValsHt s7 _ l hl
/-! ============================================================================
    SECTION 2: Pure 120-Bit Counter Bit-Packing (`pack_ctrs` & `unpack_ctrs`)
    ============================================================================ -/

/-- Canonical 120-bit little-endian packing of the 5 counters `(26, 23, 23, 24, 24)` bits. -/
def packCtrs120 (cFts c0 c1 c2 c3 : Nat) : BitVec 120 :=
  BitVec.ofNat 120 (
    (cFts % 2 ^ 26) +
    (c0 % 2 ^ 23) * 2 ^ 26 +
    (c1 % 2 ^ 23) * 2 ^ 49 +
    (c2 % 2 ^ 24) * 2 ^ 72 +
    (c3 % 2 ^ 24) * 2 ^ 96)

theorem packCtrs120_lo64 (cFts c0 c1 c2 c3 : Nat)
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) :
    (packCtrs120 cFts c0 c1 c2 c3).extractLsb' 0 64 =
      ((0#64 ||| BitVec.ofNat 64 cFts) ||| (BitVec.ofNat 64 c0 <<< 26)) ||| (BitVec.ofNat 64 c1 <<< 49) := by
  have hlt1 : cFts + c0 * 2 ^ 26 < 2 ^ 49 := by omega
  have h1_lt : c1 < 2 ^ 23 := h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or, BitVec.getLsbD_shiftLeft,
    packCtrs120, BitVec.getLsbD_ofNat, show i < 120 by omega]
  rw [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]
  have hsplit : cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 + (c2 % 2 ^ 24) * 2 ^ 72 + (c3 % 2 ^ 24) * 2 ^ 96 =
      (cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49) + ((c2 % 2 ^ 24) + (c3 % 2 ^ 24) * 2 ^ 24) * 2 ^ 72 := by ring
  rw [hsplit]
  have hsum_lo : cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 < 2 ^ 72 := by omega
  rw [← nat_lor_eq_add_of_shift hsum_lo, Nat.testBit_or,
      Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ (72 ≤ i)), Bool.false_and, Bool.or_false]
  rw [← nat_lor_eq_add_of_shift hlt1, ← nat_lor_eq_add_of_shift hf, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hcf_hi : ∀ k, 26 ≤ k → Nat.testBit cFts k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) hk))
  have hc0_hi : ∀ k, 23 ≤ k → Nat.testBit c0 k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) hk))
  by_cases h26 : i < 26
  · simp [h26, show ¬ (26 ≤ i) by omega, show ¬ (49 ≤ i) by omega]
  · by_cases h49 : i < 49
    · simp [h26, h49, show 26 ≤ i by omega, show ¬ (49 ≤ i) by omega,
            hcf_hi i (by omega), show i - 26 < 64 by omega]
    · simp [h26, h49, show 26 ≤ i by omega, show 49 ≤ i by omega,
            hcf_hi i (by omega), hc0_hi (i - 26) (by omega), show i - 49 < 64 by omega]

theorem packCtrs120_hi56 (cFts c0 c1 c2 c3 : Nat)
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 24) (h3 : c3 < 2 ^ 24) :
    ((packCtrs120 cFts c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 =
      ((0#64 ||| (BitVec.ofNat 64 c1 >>> 15)) ||| (BitVec.ofNat 64 c2 <<< 8)) ||| (BitVec.ofNat 64 c3 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, packCtrs120, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have hhi_re : cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 96 =
      (cFts + c0 * 2 ^ 26 + (c1 % 2 ^ 15) * 2 ^ 49) +
      ((c1 / 2 ^ 15) + c2 * 2 ^ 8 + c3 * 2 ^ 32) * 2 ^ 64 := by
    have hc1 : c1 = c1 % 2 ^ 15 + (c1 / 2 ^ 15) * 2 ^ 15 := (Nat.mod_add_div' c1 (2 ^ 15)).symm
    calc cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 96
        = cFts + c0 * 2 ^ 26 + (c1 % 2 ^ 15 + (c1 / 2 ^ 15) * 2 ^ 15) * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 96 := by rw [← hc1]
      _ = (cFts + c0 * 2 ^ 26 + (c1 % 2 ^ 15) * 2 ^ 49) +
          ((c1 / 2 ^ 15) + c2 * 2 ^ 8 + c3 * 2 ^ 32) * 2 ^ 64 := by ring
  have hlo64 : cFts + c0 * 2 ^ 26 + (c1 % 2 ^ 15) * 2 ^ 49 < 2 ^ 64 := by
    have hm : c1 % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by decide)
    omega
  have hc1_div : c1 / 2 ^ 15 < 2 ^ 8 := by omega
  have hhi8 : c1 / 2 ^ 15 + c2 * 2 ^ 8 < 2 ^ 32 := by omega
  by_cases h56 : i < 56
  · simp only [h56, decide_true, Bool.true_and, show 64 + i < 120 by omega]
    have hlo_tb : Nat.testBit (cFts + c0 * 2 ^ 26 + (c1 % 2 ^ 15) * 2 ^ 49) (64 + i) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo64 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hhi_re, ← nat_lor_eq_add_of_shift hlo64, Nat.testBit_or, hlo_tb,
        Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega : 64 ≤ 64 + i), Bool.true_and,
        show 64 + i - 64 = i by omega]
    rw [← nat_lor_eq_add_of_shift hhi8, ← nat_lor_eq_add_of_shift hc1_div, Nat.testBit_or, Nat.testBit_or,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
    by_cases h8 : i < 8
    · simp [h8, show ¬ (8 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show 15 + i < 64 by omega,
            show i + 15 = 15 + i by omega]
    · by_cases h32 : i < 32
      · have hc1_hi : c1 < 2 ^ (15 + i) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hc1_hi' : c1 < 2 ^ (i + 15) := by rwa [Nat.add_comm]
        simp [h8, h32, show 8 ≤ i by omega, show ¬ (32 ≤ i) by omega,
              Nat.testBit_lt_two_pow hc1_hi',
              Nat.testBit_lt_two_pow hc1_hi, show i - 8 < 64 by omega]
      · have hc1_hi : c1 < 2 ^ (15 + i) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hc1_hi' : c1 < 2 ^ (i + 15) := by rwa [Nat.add_comm]
        have hc2_hi : c2 < 2 ^ (i - 8) := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
        simp [h8, h32, show 8 ≤ i by omega, show 32 ≤ i by omega,
              Nat.testBit_lt_two_pow hc1_hi',
              Nat.testBit_lt_two_pow hc1_hi, Nat.testBit_lt_two_pow hc2_hi,
              show i - 32 < 64 by omega]
  · simp only [h56, decide_false, Bool.false_and]
    have hc1_hi : c1 < 2 ^ (15 + i) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hc2_hi : c2 < 2 ^ (i - 8) := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hc3_hi : c3 < 2 ^ (i - 32) := lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega))
    have ht1 : (decide (15 + i < 64) && c1.testBit (15 + i)) = false := by
      rw [Nat.testBit_lt_two_pow hc1_hi]; simp
    have ht2 : c2.testBit (i - 8) = false := Nat.testBit_lt_two_pow hc2_hi
    have ht3 : c3.testBit (i - 32) = false := Nat.testBit_lt_two_pow hc3_hi
    simp [ht1, ht2, ht3]

/-! ### 2.1 `pack_ctrs` (`21` insns, `21` steps, `signImage`)

Straight-line: the 15 counter bytes at `3063 .. 3077` are byte 7 of the doubleword at 3056 (`sb`),
the whole doubleword at 3064 (`sd`, bits 8..71) and the low six bytes of the doubleword at 3072
(`sw` + `sh`, bits 72..119):

    lui t0,1; addi t0,t0,848 (ADDR_CTRS); ld t1,0(t0); ld t2,8(t0); ld t3,16(t0); addi t4,t0,-1880 (3064)
    sb t1,-1(t4)
    srli t1,t1,8; slli t2,t2,18; or t1,t1,t2; slli t3,t3,41; or t1,t1,t3; sd t1,0(t4)
    ld t2,24(t0); ld t3,32(t0); slli t3,t3,24; or t2,t2,t3; sw t2,8(t4); srli t2,t2,32; sh t2,12(t4)
    ret -/

def packCtrsClob : List Reg := [.x5, .x6, .x7, .x28, .x29]

private def pcBlk : List (BitVec 32) := (packCtrsCode.drop 0).take 20

set_option maxRecDepth 16000 in
shrincs_block pcSym := symRun {} pcBlk 0x1000#64 32

set_option maxRecDepth 16000 in
private theorem pcIndep : allPcIndep pcBlk = true := rfl

private theorem pcPres : regFilePreserved packCtrsClob pcSym.res.st.regs = true := rfl

private theorem nat_testBit_hi {c k b : Nat} (hc : c < 2 ^ b) (hk : b ≤ k) : c.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hk))

/-- Bit `n` of the packed 120-bit counter word. -/
theorem packCtrs120_bit (cFts c0 c1 c2 c3 : Nat)
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 24) (h3 : c3 < 2 ^ 24)
    (n : Nat) (hn : n < 120) :
    (packCtrs120 cFts c0 c1 c2 c3).getLsbD n =
      (if n < 26 then cFts.testBit n else if n < 49 then c0.testBit (n - 26)
       else if n < 72 then c1.testBit (n - 49) else if n < 96 then c2.testBit (n - 72)
       else c3.testBit (n - 96)) := by
  unfold packCtrs120
  rw [BitVec.getLsbD_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  simp only [hn, decide_true, Bool.true_and]
  have hA3 : c2 + c3 * 2 ^ 24 < 2 ^ 48 := by omega
  have hA2 : c1 + (c2 + c3 * 2 ^ 24) * 2 ^ 23 < 2 ^ 71 := by omega
  have hA1 : c0 + (c1 + (c2 + c3 * 2 ^ 24) * 2 ^ 23) * 2 ^ 23 < 2 ^ 94 := by omega
  have hsum : cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 96 =
      cFts + (c0 + (c1 + (c2 + c3 * 2 ^ 24) * 2 ^ 23) * 2 ^ 23) * 2 ^ 26 := by ring
  rw [hsum, ← nat_lor_eq_add_of_shift hf, ← nat_lor_eq_add_of_shift h0, ← nat_lor_eq_add_of_shift h1,
    ← nat_lor_eq_add_of_shift h2]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases a26 : n < 26
  · simp [a26, show ¬ (26 ≤ n) by omega]
  · by_cases a49 : n < 49
    · simp [a26, a49, show 26 ≤ n by omega, show ¬ (23 ≤ n - 26) by omega, nat_testBit_hi hf (show 26 ≤ n by omega)]
    · by_cases a72 : n < 72
      · simp [a26, a49, a72, show 26 ≤ n by omega, show 23 ≤ n - 26 by omega, show ¬ (23 ≤ n - 26 - 23) by omega,
          nat_testBit_hi hf (show 26 ≤ n by omega), nat_testBit_hi h0 (show 23 ≤ n - 26 by omega),
          show n - 26 - 23 = n - 49 by omega, show ¬ (23 ≤ n - 49) by omega]
      · by_cases a96 : n < 96
        · simp [a26, a49, a72, a96, show 26 ≤ n by omega, show 23 ≤ n - 26 by omega,
            show 23 ≤ n - 26 - 23 by omega, show ¬ (24 ≤ n - 26 - 23 - 23) by omega,
            nat_testBit_hi hf (show 26 ≤ n by omega), nat_testBit_hi h0 (show 23 ≤ n - 26 by omega),
            nat_testBit_hi h1 (show 23 ≤ n - 26 - 23 by omega), show n - 26 - 23 - 23 = n - 72 by omega, show ¬ (24 ≤ n - 72) by omega]
        · simp [a26, a49, a72, a96, show 26 ≤ n by omega, show 23 ≤ n - 26 by omega,
            show 23 ≤ n - 26 - 23 by omega, show 24 ≤ n - 26 - 23 - 23 by omega,
            nat_testBit_hi hf (show 26 ≤ n by omega), nat_testBit_hi h0 (show 23 ≤ n - 26 by omega),
            nat_testBit_hi h1 (show 23 ≤ n - 26 - 23 by omega), nat_testBit_hi h2 (show 24 ≤ n - 26 - 23 - 23 by omega),
            show n - 26 - 23 - 23 - 24 = n - 96 by omega]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
theorem packCtrs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base packCtrsCode)
    (cFts c0 c1 c2 c3 : Nat)
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 24) (h3 : c3 < 2 ^ 24)
    (s : MachineState) (hpc : s.pc = base)
    (hmF : s.getMem ADDR_CTRS = BitVec.ofNat 64 cFts)
    (hm0 : s.getMem (ADDR_CTRS + 8#64) = BitVec.ofNat 64 c0)
    (hm1 : s.getMem (ADDR_CTRS + 16#64) = BitVec.ofNat 64 c1)
    (hm2 : s.getMem (ADDR_CTRS + 24#64) = BitVec.ofNat 64 c2)
    (hm3 : s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 c3) :
    ∃ t : MachineState,
      Steps image s 21 21 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved packCtrsClob s t ∧
      (∀ j < 15, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
        (packCtrs120 cFts c0 c1 c2 c3).extractLsb' (8 * j) 8) ∧
      (∀ a : Word, (a.toNat < LAYOUT_SIG + OFF_CTR ∨ LAYOUT_SIG + OFF_CTR + 15 ≤ a.toNat) →
        t.getByte a = s.getByte a) := by
  have hret_code : packCtrsCode[20]? = some 0x00008067#32 := rfl
  have hsub : CodeAt image base pcBlk := by simpa [pcBlk] using CodeAt.sub hcode 0 20 (by decide)
  have hobl : pcSym.res.obligs s := by
    simp [Result.obligs, pcSym.res, Oblig.all]
  have hst := symRun_reloc pcSym pcIndep hsub s hpc hobl
  set s1 := pcSym.res.st.toState s (pcSym.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [s1, SymState.toState_pc, pcSym.res, E.eval]; exact bv_reloc_pc0 base 0x50#64
  have hstRet := Steps.of_ret hcode 20 hret_code s1 hs1_pc
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  have hregs : RegsPreserved packCtrsClob s s1 := SymState.regsPreserved pcPres s _
  have eF : s.getMem 0x1350#64 = BitVec.ofNat 64 cFts := hmF
  have e0 : s.getMem 0x1358#64 = BitVec.ofNat 64 c0 := hm0
  have e1 : s.getMem 0x1360#64 = BitVec.ofNat 64 c1 := hm1
  have e2 : s.getMem 0x1368#64 = BitVec.ofNat 64 c2 := hm2
  have e3 : s.getMem 0x1370#64 = BitVec.ofNat 64 c3 := hm3
  have hbit := packCtrs120_bit cFts c0 c1 c2 c3 hf h0 h1 h2 h3
  -- the three doublewords the routine writes
  have hW0 : ∀ n < 64, (s1.getMem 3056#64).getLsbD n =
      if 56 ≤ n then (packCtrs120 cFts c0 c1 c2 c3).getLsbD (n - 56) else (s.getMem 3056#64).getLsbD n := by
    intro n hn
    simp only [s1, SymState.toState_getMem, pcSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      StoreKind.merge, eF]
    simp only [show (3056#64 : Word) = 3072#64 ↔ False by decide, show (3056#64 : Word) = 3064#64 ↔ False by decide,
      if_false, if_true]
    rw [replaceByte_getLsbD _ _ _ (by decide) n hn]
    by_cases h56 : 56 ≤ n
    · rw [hbit (n - 56) (by omega)]
      simp [h56, show n < 7 * 8 + 8 by omega, BitVec.getLsbD_ofNat, show n - 7 * 8 = n - 56 by omega,
        show n - 56 < 26 by omega, show n - 56 < 8 by omega, show n - 56 < 64 by omega]
      rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [show n - 56 < 8 by omega]
    · simp [h56, show ¬ (7 * 8 ≤ n) by omega]
  have hW1 : ∀ n < 64, (s1.getMem 3064#64).getLsbD n = (packCtrs120 cFts c0 c1 c2 c3).getLsbD (8 + n) := by
    intro n hn
    simp only [s1, SymState.toState_getMem, pcSym.res, memEval, Addr.eval, E.eval, BinOp.eval, eF, e0, e1]
    simp only [show (3064#64 : Word) = 3072#64 ↔ False by decide, if_false, if_true]
    rw [hbit (8 + n) (by omega)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      show (8#64 : Word).toNat % 64 = 8 from rfl, show (18#64 : Word).toNat % 64 = 18 from rfl,
      show (41#64 : Word).toNat % 64 = 41 from rfl]
    by_cases a18 : n < 18
    · simp [hn, a18, show ¬ (41 ≤ n) by omega, show ¬ (18 ≤ n) by omega, show 8 + n < 26 by omega, show 8 + n < 64 by omega, show n + 8 = 8 + n by omega]
    · by_cases a41 : n < 41
      · simp [hn, a18, a41, show ¬ (41 ≤ n) by omega, show ¬ (8 + n < 26) by omega, show 8 + n < 49 by omega,
          nat_testBit_hi hf (show 26 ≤ 8 + n by omega), nat_testBit_hi hf (show 26 ≤ n + 8 by omega),
          show n - 18 < 64 by omega, show 8 + n - 26 = n - 18 by omega]
      · simp [hn, a18, a41, show ¬ (8 + n < 26) by omega, show ¬ (8 + n < 49) by omega, show 8 + n < 72 by omega,
          nat_testBit_hi hf (show 26 ≤ 8 + n by omega), nat_testBit_hi hf (show 26 ≤ n + 8 by omega),
          nat_testBit_hi h0 (show 23 ≤ n - 18 by omega),
          show n - 41 < 64 by omega, show n - 18 < 64 by omega, show 8 + n - 49 = n - 41 by omega]
  have hW2 : ∀ n < 64, (s1.getMem 3072#64).getLsbD n =
      if n < 48 then (packCtrs120 cFts c0 c1 c2 c3).getLsbD (72 + n) else (s.getMem 3072#64).getLsbD n := by
    intro n hn
    simp only [s1, SymState.toState_getMem, pcSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      StoreKind.merge, e2, e3, if_true]
    rw [replaceHalfword_getLsbD _ _ _ (by decide) n hn, replaceWord32_getLsbD _ _ _ (by decide) n hn]
    by_cases a32 : n < 32
    · rw [hbit (72 + n) (by omega)]
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, show (24#64 : Word).toNat % 64 = 24 from rfl]
      by_cases a24 : n < 24
      · simp [a32, a24, show n < 48 by omega, show 72 + n < 96 by omega, show ¬ (72 + n < 72) by omega, show ¬ (72 + n < 26) by omega, show ¬ (72 + n < 49) by omega,
          show ¬ (2 * 16 ≤ n) by omega, show n < 0 * 32 + 32 by omega, show n < 64 by omega,
          show 72 + n - 72 = n by omega]
      · simp [a32, a24, show n < 48 by omega, show ¬ (72 + n < 96) by omega, show ¬ (72 + n < 72) by omega, show ¬ (72 + n < 26) by omega, show ¬ (72 + n < 49) by omega,
          show ¬ (2 * 16 ≤ n) by omega, show n < 0 * 32 + 32 by omega, show n < 64 by omega,
          nat_testBit_hi h2 (show 24 ≤ n by omega), show 72 + n - 96 = n - 24 by omega, show n - 24 < 64 by omega]
    · by_cases a48 : n < 48
      · rw [hbit (72 + n) (by omega)]
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
          show (24#64 : Word).toNat % 64 = 24 from rfl, show (32#64 : Word).toNat % 64 = 32 from rfl]
        simp [a32, a48, show 2 * 16 ≤ n by omega, show n < 2 * 16 + 16 by omega, show n - 2 * 16 < 16 by omega,
          show ¬ (72 + n < 96) by omega, show ¬ (72 + n < 72) by omega, show ¬ (72 + n < 26) by omega, show ¬ (72 + n < 49) by omega, show ¬ (n < 24) by omega,
          show 32 + (n - 2 * 16) = n by omega, show n < 64 by omega, show 24 ≤ n by omega,
          nat_testBit_hi h2 (show 24 ≤ n by omega), show 72 + n - 96 = n - 24 by omega, show n - 24 < 64 by omega]
      · simp [a32, a48, show ¬ (n < 2 * 16 + 16) by omega, show ¬ (n < 0 * 32 + 32) by omega]
  -- other doublewords are unchanged
  have hW_other : ∀ w : Word, w ≠ 3056#64 → w ≠ 3064#64 → w ≠ 3072#64 → s1.getMem w = s.getMem w := by
    intro w n0 n1 n2
    simp only [s1, SymState.toState_getMem, pcSym.res, memEval, Addr.eval, E.eval, n0, n1, n2, if_false]
  have hgt : ∀ a, t.getByte a = s1.getByte a := fun a => by
    unfold MachineState.getByte; rw [MachineState.getMem_setPC]
  refine ⟨t, Steps.of_eq (hst.trans hstRet) rfl rfl, ?_, hregs.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp), ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro j hj
    rw [hgt]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    unfold LAYOUT_SIG OFF_CTR
    by_cases j0 : j = 0
    · subst j0
      have h := getByte_aligned_eq s1 3056#64 (by decide) 0 7 (by decide) (by decide)
      rw [show (3056#64 : Word).toNat + (8 * 0 + 7) = 80 + 2983 + 0 from rfl,
        show (3056#64 : Word) + BitVec.ofNat 64 (8 * 0) = 3056#64 from rfl] at h
      rw [h, extractByte_getLsbD, hW0 (7 * 8 + k) (by omega)]
      simp [hk, show 56 ≤ 7 * 8 + k by omega, show 7 * 8 + k - 56 = k by omega]
    · by_cases j9 : j < 9
      · have h := getByte_aligned_eq s1 3064#64 (by decide) 0 (j - 1) (by omega) (by simp only [show (3064#64 : Word).toNat = 3064 from rfl]; omega)
        rw [show (3064#64 : Word).toNat + (8 * 0 + (j - 1)) = 80 + 2983 + j by
              rw [show (3064#64 : Word).toNat = 3064 from rfl]; omega,
          show (3064#64 : Word) + BitVec.ofNat 64 (8 * 0) = 3064#64 from rfl] at h
        rw [h, extractByte_getLsbD, hW1 ((j - 1) * 8 + k) (by omega)]
        simp [hk, show 8 + ((j - 1) * 8 + k) = 8 * j + k by omega]
      · have h := getByte_aligned_eq s1 3072#64 (by decide) 0 (j - 9) (by omega) (by simp only [show (3072#64 : Word).toNat = 3072 from rfl]; omega)
        rw [show (3072#64 : Word).toNat + (8 * 0 + (j - 9)) = 80 + 2983 + j by
              rw [show (3072#64 : Word).toNat = 3072 from rfl]; omega,
          show (3072#64 : Word) + BitVec.ofNat 64 (8 * 0) = 3072#64 from rfl] at h
        rw [h, extractByte_getLsbD, hW2 ((j - 9) * 8 + k) (by omega)]
        simp [hk, show (j - 9) * 8 + k < 48 by omega, show 72 + ((j - 9) * 8 + k) = 8 * j + k by omega]
  · intro a ha
    rw [hgt]
    unfold LAYOUT_SIG OFF_CTR at ha
    unfold MachineState.getByte
    have hal := alignToDword_toNat a
    by_cases w0 : alignToDword a = 3056#64
    · have hbo : byteOffset a < 7 := by
        have : (alignToDword a).toNat = 3056 := by rw [w0]; rfl
        rw [byteOffset_eq]; omega
      rw [w0]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [extractByte_getLsbD, extractByte_getLsbD, hW0 _ (by omega)]
      simp [show ¬ (56 ≤ byteOffset a * 8 + k) by omega]
    · by_cases w2 : alignToDword a = 3072#64
      · have hbo : 6 ≤ byteOffset a := by
          have : (alignToDword a).toNat = 3072 := by rw [w2]; rfl
          rw [byteOffset_eq]; omega
        have hbo8 : byteOffset a < 8 := by rw [byteOffset_eq]; omega
        rw [w2]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [extractByte_getLsbD, extractByte_getLsbD, hW2 _ (by omega)]
        simp [show ¬ (byteOffset a * 8 + k < 48) by omega]
      · have w1 : alignToDword a ≠ 3064#64 := by
          intro h
          have : (alignToDword a).toNat = 3064 := by rw [h]; rfl
          omega
        rw [hW_other _ w0 w1 w2]

/-! ### 2.2 `unpack_ctrs` (`32` insns, `32` steps, `verifyImage`, ZERO mutation of SIG)

The 15 counter bytes lie at `3063 .. 3077`: byte 0 is the top byte of the doubleword at 3056, bytes 1-8 are
the doubleword at 3064 and bytes 9-14 are the low six bytes of the doubleword at 3072. Three loads
(`lbu`, `ld`, `ld`) and five ALU instructions assemble the low 64 bits and the high 56 bits of the
120-bit value, which the store block then splits into the five counters. -/

def unpackCtrsClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]
def unpackCtrsMem : List (Nat × Nat) := [(0x1350, 0x1378)]

private def ucBlkLoad : List (BitVec 32) := (unpackCtrsCode.drop 0).take 11
private def ucBlkStore : List (BitVec 32) := (unpackCtrsCode.drop 11).take 20

set_option maxRecDepth 16000 in
shrincs_block ucSymLoad := symRun {} ucBlkLoad 0x1000#64 16
set_option maxRecDepth 16000 in
shrincs_block ucSymStore := symRun {} ucBlkStore 0x1000#64 32

set_option maxRecDepth 16000 in
private theorem ucIndepLoad : allPcIndep ucBlkLoad = true := rfl
set_option maxRecDepth 16000 in
private theorem ucIndepStore : allPcIndep ucBlkStore = true := rfl

private theorem ucPresLoad : regFilePreserved unpackCtrsClob ucSymLoad.res.st.regs = true := rfl
private theorem ucMemNilLoad : ucSymLoad.res.st.mem = [] := rfl
private theorem ucPresStore : regFilePreserved [.x5, .x28, .x29] ucSymStore.res.st.regs = true := rfl

/-- Bit `k` of an aligned doubleword is bit `k % 8` of its byte `k / 8`. -/
private theorem uc_mem_bit (s : MachineState) (A : Nat) (hA : A % 8 = 0) (hlt : A + 8 < 2 ^ 64)
    (k : Nat) (hk : k < 64) :
    (s.getMem (BitVec.ofNat 64 A)).getLsbD k = (s.getByte (BitVec.ofNat 64 (A + k / 8))).getLsbD (k % 8) := by
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hal : (BitVec.ofNat 64 A).toNat % 8 = 0 := by rw [hAn]; exact hA
  have h := getByte_aligned_eq s (BitVec.ofNat 64 A) hal 0 (k / 8) (by omega) (by rw [hAn]; omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  rw [hAn] at h
  rw [h, extractByte_getLsbD]
  simp [Nat.mod_lt k (by decide : 8 > 0), show k / 8 * 8 + k % 8 = k by omega]

/-- Bit `r` of counter byte `j` is bit `8 j + r` of the 120-bit value. -/
private theorem uc_byte_bit (s : MachineState) (v120 : BitVec 120)
    (hbytes : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8)
    (j r : Nat) (hj : j < 15) (hr : r < 8) :
    (s.getByte (BitVec.ofNat 64 (3063 + j))).getLsbD r = v120.getLsbD (8 * j + r) := by
  have h := hbytes j hj
  unfold LAYOUT_SIG OFF_CTR at h
  rw [show 80 + 2983 + j = 3063 + j by omega] at h
  rw [h, BitVec.getLsbD_extractLsb']
  simp [hr]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem unpackCtrs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base unpackCtrsCode)
    (v120 : BitVec 120)
    (s : MachineState) (hpc : s.pc = base)
    (hbytes : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8) :
    ∃ t : MachineState,
      Steps image s 32 32 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unpackCtrsClob s t ∧
      t.getMem ADDR_CTRS = (v120.extractLsb' 0 26).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 8#64) = (v120.extractLsb' 26 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 16#64) = (v120.extractLsb' 49 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 24#64) = (v120.extractLsb' 72 24).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 32#64) = (v120.extractLsb' 96 24).zeroExtend 64 ∧
      MemEqOutside unpackCtrsMem s t := by
  have hret_code : unpackCtrsCode[31]? = some 0x00008067#32 := rfl
  have hsubLoad : CodeAt image base ucBlkLoad := by simpa [ucBlkLoad] using CodeAt.sub hcode 0 11 (by decide)
  have hsubStore : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) ucBlkStore := CodeAt.sub hcode 11 20 (by decide)
  have hoblLoad : ucSymLoad.res.obligs s := by
    simp [Result.obligs, ucSymLoad.res, Oblig.all]
  have hstLoad := symRun_reloc ucSymLoad ucIndepLoad hsubLoad s hpc hoblLoad
  set s4 := ucSymLoad.res.st.toState s (ucSymLoad.res.pc.eval s + (base - 0x1000#64))
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s4, SymState.toState_pc, ucSymLoad.res, E.eval]; exact bv_reloc_pc0 base 0x2c#64
  have hs4_mem : ∀ a, s4.getMem a = s.getMem a := SymState.memEq_of_nil ucMemNilLoad s _
  have hm0 := uc_mem_bit s 3056 (by decide) (by decide)
  have hm1 := uc_mem_bit s 3064 (by decide) (by decide)
  have hm2 := uc_mem_bit s 3072 (by decide) (by decide)
  have hb := uc_byte_bit s v120 hbytes
  have hs4_x6 : s4.getReg .x6 = v120.extractLsb' 0 64 := by
    simp only [s4, SymState.toState_getReg, ucSymLoad.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
      LoadKind.fromWord]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', extractByte_getLsbD, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have e := hm0 (56 + i) (by omega)
      rw [show (56 + i) / 8 = 7 by omega, show (56 + i) % 8 = i by omega] at e
      have e2 := hb 0 i (by decide) h8
      simp only [show (3056 : Nat) + 7 = 3063 + 0 by rfl] at e
      simp [h8, show 7 * 8 + i = 56 + i by omega, show i < 64 by omega]
      rw [show (3056#64 : Word) = BitVec.ofNat 64 3056 from rfl, e, e2]; simp
    · have e := hm1 (i - 8) (by omega)
      rw [show 3064 + (i - 8) / 8 = 3063 + (1 + (i - 8) / 8) by omega] at e
      have e2 := hb (1 + (i - 8) / 8) ((i - 8) % 8) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 8 * (1 + (i - 8) / 8) + (i - 8) % 8 = i by omega] at e2
      simp [h8, show 8 ≤ i by omega, show i < 64 by omega]
      rw [show (3064#64 : Word) = BitVec.ofNat 64 3064 from rfl, e, e2]
  have hs4_x7 : s4.getReg .x7 = (v120.extractLsb' 64 56).zeroExtend 64 := by
    simp only [s4, SymState.toState_getReg, ucSymLoad.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
      LoadKind.fromWord]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp only [show (56#64 : Word).toNat % 64 = 56 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (16#64 : Word).toNat % 64 = 16 from rfl]
    by_cases h8 : i < 8
    · have e := hm1 (56 + i) (by omega)
      rw [show 3064 + (56 + i) / 8 = 3063 + 8 by omega, show (56 + i) % 8 = i by omega] at e
      have e2 := hb 8 i (by decide) h8
      have e3 : (s.getMem 3064#64).getLsbD (56 + i) = v120.getLsbD (64 + i) := by
        rw [show (3064#64 : Word) = BitVec.ofNat 64 3064 from rfl, e, e2]
      rw [e3]
      simp [hi, show 8 + i < 16 by omega, show i < 56 by omega]
    · have e4 : (s.getMem 3064#64).getLsbD (56 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      rw [e4]
      by_cases h56 : i < 56
      · have e := hm2 (i - 8) (by omega)
        rw [show 3072 + (i - 8) / 8 = 3063 + (9 + (i - 8) / 8) by omega] at e
        have e2 := hb (9 + (i - 8) / 8) ((i - 8) % 8) (by omega) (Nat.mod_lt _ (by decide))
        rw [show 8 * (9 + (i - 8) / 8) + (i - 8) % 8 = 64 + i by omega] at e2
        have e3 : (s.getMem 3072#64).getLsbD (8 + i - 16) = v120.getLsbD (64 + i) := by
          rw [show 8 + i - 16 = i - 8 by omega, show (3072#64 : Word) = BitVec.ofNat 64 3072 from rfl, e, e2]
        rw [e3]
        simp [hi, h56, show 8 + i < 64 by omega, show ¬ (8 + i < 16) by omega]
      · simp [hi, h56, show ¬ (8 + i < 64) by omega]
  have hoblStore : ucSymStore.res.obligs s4 := by
    simp [Result.obligs, ucSymStore.res, Oblig.all]
  have hstStore := symRun_reloc ucSymStore ucIndepStore hsubStore s4 hs4_pc hoblStore
  set s5 := ucSymStore.res.st.toState s4 (ucSymStore.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [s5, SymState.toState_pc, ucSymStore.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0x50#64
  have hstRet := Steps.of_ret hcode 31 hret_code s5 hs5_pc
  set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
  have hregs_s5 : RegsPreserved unpackCtrsClob s s5 :=
    (SymState.regsPreserved ucPresLoad s _).trans (SymState.regsPreserved ucPresStore s4 _) (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((hstLoad.trans hstStore).trans hstRet) rfl rfl,
    ?_, hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
  · -- ctrFts = bits [0..26) = (lo64 <<< 38) >>> 38
    rw [show t.getMem ADDR_CTRS = s5.getMem ADDR_CTRS from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x6]
    have hne : ∀ c : Word, c ≠ 0x1350#64 → (0x1350#64 == c) = false := fun c h => beq_false_of_ne h.symm
    simp only [hne 0x1370#64 (by decide), hne 0x1368#64 (by decide), hne 0x1360#64 (by decide),
      hne 0x1358#64 (by decide), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h26 : i < 26
    · simp [h26, show 38 + i < 64 by omega, show 38 ≤ 38 + i by omega, show 38 + i - 38 = i by omega]
    · simp [h26, show ¬ (38 + i < 64) by omega]
  · -- ctrHt[0] = bits [26..49) = (lo64 <<< 15) >>> 41
    rw [show t.getMem (ADDR_CTRS + 8#64) = s5.getMem (ADDR_CTRS + 8#64) from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x6]
    have hne : ∀ c : Word, c ≠ 0x1358#64 → (0x1358#64 == c) = false := fun c h => beq_false_of_ne h.symm
    simp only [show (0x1350#64 : Word) + 8#64 = 0x1358#64 from rfl,
      hne 0x1370#64 (by decide), hne 0x1368#64 (by decide), hne 0x1360#64 (by decide),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show 41 + i < 64 by omega, show 15 ≤ 41 + i by omega, show 41 + i - 15 = 26 + i by omega,
            show 41 + i - 15 < 64 by omega]
    · simp [h23, show ¬ (41 + i < 64) by omega]
  · -- ctrHt[1] = bits [49..72) = (lo64 >>> 49) ||| (((hi56 <<< 56) >>> 56) <<< 15)
    rw [show t.getMem (ADDR_CTRS + 16#64) = s5.getMem (ADDR_CTRS + 16#64) from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x6, hs4_x7]
    have hne : ∀ c : Word, c ≠ 0x1360#64 → (0x1360#64 == c) = false := fun c h => beq_false_of_ne h.symm
    simp only [show (0x1350#64 : Word) + 16#64 = 0x1360#64 from rfl,
      hne 0x1370#64 (by decide), hne 0x1368#64 (by decide),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hL : ((v120.extractLsb' 0 64 >>> 49) ||| ((((v120.extractLsb' 64 56).zeroExtend 64 <<< 56) >>> 56) <<< 15)).getLsbD i =
        ((v120.extractLsb' 49 23).zeroExtend 64).getLsbD i := by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        hi, decide_true, Bool.true_and]
      by_cases h15 : i < 15
      · simp [h15, show i < 23 by omega, show ¬ (15 ≤ i) by omega, show 49 + i < 64 by omega]
      · by_cases h23 : i < 23
        · have h1 : ¬ (49 + i < 64) := by omega
          have h2 : i - 15 < 64 := by omega
          have h3 : 56 + (i - 15) < 64 := by omega
          have h4 : i - 15 + 56 < 64 := by omega
          have h5 : ¬ (56 + (i - 15) < 56) := by omega
          have h6 : ¬ (i - 15 + 56 < 56) := by omega
          have h7 : 56 + (i - 15) - 56 = i - 15 := by omega
          have h8 : i - 15 + 56 - 56 = i - 15 := by omega
          have h9 : i - 15 < 56 := by omega
          have h10 : 64 + (i - 15) = 49 + i := by omega
          have h11 : 49 + i < 120 := by omega
          have h12 : 15 ≤ i := by omega
          simp [h15, h23, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
        · simp [h15, h23, show ¬ (49 + i < 64) by omega, show ¬ (56 + (i - 15) < 64) by omega,
                show ¬ (i - 15 + 56 < 64) by omega]
    exact hL
  · -- ctrHt[2] = bits [72..96) = (hi56 <<< 32) >>> 40
    rw [show t.getMem (ADDR_CTRS + 24#64) = s5.getMem (ADDR_CTRS + 24#64) from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x7]
    have hne : ∀ c : Word, c ≠ 0x1368#64 → (0x1368#64 == c) = false := fun c h => beq_false_of_ne h.symm
    simp only [show (0x1350#64 : Word) + 24#64 = 0x1368#64 from rfl,
      hne 0x1370#64 (by decide), ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h24 : i < 24
    · simp [h24, show 40 + i < 64 by omega, show 32 ≤ 40 + i by omega,
            show 40 + i - 32 = 8 + i by omega, show 8 + i < 56 by omega,
            show 64 + (8 + i) = 72 + i by omega]
    · simp [h24, show ¬ (40 + i < 64) by omega]
  · -- ctrHt[3] = bits [96..120) = (hi56 <<< 8) >>> 40
    rw [show t.getMem (ADDR_CTRS + 32#64) = s5.getMem (ADDR_CTRS + 32#64) from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x7]
    simp only [show (0x1350#64 : Word) + 32#64 = 0x1370#64 from rfl, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h24 : i < 24
    · simp [h24, show 40 + i < 64 by omega, show 8 ≤ 40 + i by omega,
            show 40 + i - 8 = 32 + i by omega, show 32 + i < 56 by omega, show 32 + i < 64 by omega,
            show 64 + (32 + i) = 96 + i by omega]
    · simp [h24, show ¬ (40 + i < 64) by omega]
  · intro a ha
    have h1 := ha (0x1350, 0x1378) (by simp [unpackCtrsMem])
    rw [show t.getMem a = s5.getMem a from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval]
    have hne : ∀ c : Word, 0x1350 ≤ c.toNat → c.toNat < 0x1378 → a ≠ c := fun c hlo hhi h => by
      rw [h] at h1; omega
    simp only [hne 0x1370#64 (by decide) (by decide), hne 0x1368#64 (by decide) (by decide),
      hne 0x1360#64 (by decide) (by decide), hne 0x1358#64 (by decide) (by decide),
      hne 0x1350#64 (by decide) (by decide), ↓reduceIte]
    exact hs4_mem a

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
