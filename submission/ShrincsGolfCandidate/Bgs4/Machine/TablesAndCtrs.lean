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
def CCapBytesAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- The guard capacities and the narrow-node high-bit tables (`TABB`/`TABM`), both written by `init_tables`. -/
def CCapTableAt (s : MachineState) : Prop := CCapBytesAt s ∧ TabsAt s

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
def initTablesMem0 : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

/-- Memory ranges modified by `init_tables` (incl. the high-bit tables `TABB`, `TABM`). -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00), (0x2a40, 0x2bb8)]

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
private theorem initTablesCore_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 92 137 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 92) ∧
      CCapBytesAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem0 s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubHt : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) itBlkHt := CodeAt.sub hcode 16 76 (by decide)
  -- Step 0: load ADDR_CCAP into x5
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem0 s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..7: write C_CAP[0..6] = [2, 4, 4, 4, 4, 4, 5]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1⟩ := step_ccap_pair hcode 2 2 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2⟩ := step_ccap_pair hcode 4 4 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3⟩ := step_ccap_pair hcode 6 4 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4⟩ := step_ccap_pair hcode 8 4 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5⟩ := step_ccap_pair hcode 10 4 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_pair hcode 12 4 5#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5
  obtain ⟨s7, hst7, hs7_pc, hs7_x5, hr7, hb6, hbne7, hm7⟩ := step_ccap_pair hcode 14 5 6#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s6 hs6_pc hs6_x5
  have hccap7 : CCapBytesAt s7 := by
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
  set t := s8
  have hsteps_all : Steps image s 92 137 t :=
    Steps.of_eq ((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstHt) rfl rfl
  have hregs_s8 : RegsPreserved initTablesClob s s8 :=
    (((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      hr7 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresHt s7 _) (fun _ h => h) (fun _ h => h)
  have hm_lift_ccap : ∀ {u v : MachineState}, MemEqOutside [(0x1320, 0x1328)] u v → MemEqOutside initTablesMem0 u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x1320, 0x1328) (by simp [initTablesMem0]))
  have hm_lift_ht : ∀ {u v : MachineState}, MemEqOutside [(0x2c00, 0x2e00)] u v → MemEqOutside initTablesMem0 u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x2c00, 0x2e00) (by simp [initTablesMem0]))
  have hm_s7_s8 : MemEqOutside [(0x2c00, 0x2e00)] s7 s8 := itOutHt s7 _
  have hm_all : MemEqOutside initTablesMem0 s t :=
    ((((((((hm0.trans (hm_lift_ccap hm1)).trans (hm_lift_ccap hm2)).trans (hm_lift_ccap hm3)).trans
      (hm_lift_ccap hm4)).trans (hm_lift_ccap hm5)).trans (hm_lift_ccap hm6)).trans
      (hm_lift_ccap hm7)).trans (hm_lift_ht hm_s7_s8))
  refine ⟨t, hsteps_all, hs8_pc, ?_, ?_, hregs_s8, hm_all⟩
  · intro j hj
    have hbyte_eq : t.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s7.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
      unfold MachineState.getByte
      congr 1
      apply hm_s7_s8
      intro r hr; simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbyte_eq]; exact hccap7 j hj
  · intro l hl
    exact itValsHt s7 _ l hl

/-! ### 1b. `TABINIT`: the high-bit tables `TABB` (`0x2a40`) and `TABM` (`0x2b00`) -/

private def tiBlk : List (BitVec 32) := tabInitCode.take 399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
shrincs_block tiSym := symRun {} tiBlk 0x1000#64 420

set_option maxRecDepth 100000 in
private theorem tiIndep : allPcIndep tiBlk = true := rfl
set_option maxRecDepth 100000 in
private theorem tiPres : regFilePreserved [.x5, .x6] tiSym.res.st.regs = true := rfl

set_option maxRecDepth 100000 in
private theorem tiKeys : keysIn 0x2a40 0x2bb8 tiSym.res.st.mem = true := by decide

private theorem tiObl (s : MachineState) : tiSym.res.obligs s := by
  simp [Result.obligs, tiSym.res, Oblig.all]

/-- Table byte `k` (value `v`), read from the dword holding it in `TABINIT`'s final memory. -/
private def tiByteOk (base : Nat) (tab : Nat → Nat) (k : Nat) : Bool :=
  match lookC tiSym.res.st.mem (BitVec.ofNat 64 (base + 8 * (k / 8))) with
  | some w => extractByte w (k % 8) == BitVec.ofNat 8 (tab k)
  | none => false

set_option maxRecDepth 200000 in
private theorem tiLook : ∀ k < TOTAL_NODES, tiByteOk 10816 tabB k = true ∧ tiByteOk 11008 tabM k = true := by
  unfold TOTAL_NODES; decide +kernel

private theorem tiByte (s : MachineState) (pc : Word) (base : Nat) (hb8 : base % 8 = 0) (hbase : base < 2 ^ 40)
    (k : Nat) (hk : k < TOTAL_NODES) (tab : Nat → Nat)
    (hl0 : tiByteOk base tab k = true) :
    (tiSym.res.st.toState s pc).getByte (BitVec.ofNat 64 (base + k)) = BitVec.ofNat 8 (tab k) := by
  unfold tiByteOk at hl0
  cases hlk : lookC tiSym.res.st.mem (BitVec.ofNat 64 (base + 8 * (k / 8))) with
  | none => rw [hlk] at hl0; cases hl0
  | some w =>
    rw [hlk] at hl0
    have hl : extractByte w (k % 8) = BitVec.ofNat 8 (tab k) := by simpa using hl0
    have hsrc : (BitVec.ofNat 64 base).toNat = base := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hga := getByte_aligned_eq (tiSym.res.st.toState s pc) (BitVec.ofNat 64 base) (by rw [hsrc]; exact hb8)
      (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by rw [hsrc]; unfold TOTAL_NODES at hk; omega)
    rw [hsrc, show 8 * (k / 8) + k % 8 = k by omega] at hga
    rw [hga, ← hl]
    congr 1
    rw [SymState.toState_getMem, show BitVec.ofNat 64 base + BitVec.ofNat 64 (8 * (k / 8)) =
      BitVec.ofNat 64 (base + 8 * (k / 8)) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    exact lookC_sound _ _ _ _ hlk

set_option maxRecDepth 100000 in
theorem tabInit_spec {image : Image} {base : Word}
    (hcode : CodeAt image base tabInitCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 400 400 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      TabsAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside [(0x2a40, 0x2bb8)] s t := by
  have hsub : CodeAt image base tiBlk := by simpa [tiBlk] using CodeAt.sub hcode 0 399 (by decide)
  have hret_code : tabInitCode[399]? = some 0x00008067#32 := rfl
  have hst := symRun_reloc tiSym tiIndep hsub s hpc (tiObl s)
  set s1 := tiSym.res.st.toState s (tiSym.res.pc.eval s + (base - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 399) := by
    simp only [s1, SymState.toState_pc, tiSym.res, E.eval]; exact bv_reloc_pc0 base 0x63c#64
  have hstRet := Steps.of_ret hcode 399 hret_code s1 hpc1
  have hregs1 : RegsPreserved initTablesClob s s1 :=
    (SymState.regsPreserved tiPres s _).mono (by decide)
  refine ⟨_, Steps.of_eq (hst.trans hstRet) rfl rfl, ?_, ?_,
    hregs1.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp), ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs1 .x1 (by decide)]
  · intro k hk
    obtain ⟨hB, hM⟩ := tiLook k hk
    refine ⟨?_, ?_⟩
    · unfold MachineState.getByte; rw [MachineState.getMem_setPC]
      exact tiByte s _ 10816 (by decide) (by decide) k hk _ hB
    · unfold MachineState.getByte; rw [MachineState.getMem_setPC]
      exact tiByte s _ 11008 (by decide) (by decide) k hk _ hM
  · intro a ha
    have h1 := ha (0x2a40, 0x2bb8) (by simp)
    rw [MachineState.getMem_setPC, SymState.toState_getMem]
    exact memEval_out s 0x2a40 0x2bb8 _ a tiKeys (by omega)

private theorem htParams_of_memEq {u t : MachineState} (h : HtParamsTableAt u)
    (hm : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → t.getMem a = u.getMem a) : HtParamsTableAt t := by
  intro l hl
  have hr : ∀ c : Nat, c < 128 →
      t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 c) =
        u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 c) := by
    intro c hc
    have hv : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 c).toNat = 0x2c00 + 128 * l + c := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    exact hm _ (by rw [hv]; omega) (by rw [hv]; omega)
  have hr0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = u.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have := hr 0 (by omega); simpa using this
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h l hl
  exact ⟨hr0.trans h0, (hr 8 (by omega)).trans h1, (hr 16 (by omega)).trans h2, (hr 24 (by omega)).trans h3,
    (hr 32 (by omega)).trans h4, (hr 40 (by omega)).trans h5, (hr 48 (by omega)).trans h6,
    (hr 56 (by omega)).trans h7, (hr 64 (by omega)).trans h8, (hr 72 (by omega)).trans h9⟩

set_option maxRecDepth 8000 in
theorem initTables_spec {image : Image} {base tabBase : Word}
    (hcode : CodeAt image base initTablesCode)
    (hjmp : ∀ u : MachineState, u.pc = base + BitVec.ofNat 64 (4 * 92) → Steps image u 1 1 (u.setPC tabBase))
    (htab : CodeAt image tabBase tabInitCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 493 538 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  obtain ⟨u, hstU, hpcU, hccU, hhtU, hrU, hmU⟩ := initTablesCore_spec hcode s hpc
  have hstJ := hjmp u hpcU
  obtain ⟨t, hstT, hpcT, htabT, hrT, hmT⟩ := tabInit_spec htab (u.setPC tabBase) rfl
  have hmUT : ∀ a : Word, (a.toNat < 0x2a40 ∨ 0x2bb8 ≤ a.toNat) → t.getMem a = u.getMem a := fun a ha => by
    rw [hmT a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha), MachineState.getMem_setPC]
  refine ⟨t, Steps.of_eq ((hstU.trans hstJ).trans hstT) rfl rfl, ?_, ⟨?_, htabT⟩, ?_, ?_, ?_⟩
  · rw [hpcT, MachineState.getReg_setPC, hrU .x1 (by decide)]
  · intro j hj
    have := hccU j hj
    unfold MachineState.getByte at this ⊢
    have hlt : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat < 0x2a40 := by
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmUT _ (Or.inl hlt)]
    exact this
  · exact htParams_of_memEq hhtU (fun a h1 _ => hmUT a (Or.inr (by omega)))
  · exact hrU.trans ((setPC_regsPreserved [] u tabBase).trans hrT (by simp) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  · intro a ha
    rw [hmUT a (ha (0x2a40, 0x2bb8) (by simp [initTablesMem]))]
    exact hmU a (fun r hr => ha r (by
      unfold initTablesMem0 at hr; unfold initTablesMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp))

/-! ============================================================================
    SECTION 2: Pure 120-Bit Counter Bit-Packing (`pack_ctrs` & `unpack_ctrs`)
    ============================================================================ -/

/-- Canonical 120-bit little-endian packing of the 5 counters (`26, 23, 23, 23, 23` bits) behind the
    two high bits `lo2 < 4` that share the first counter byte: `lo2 + 4 * (cF + c0·2²⁶ + …)`. -/
def packCtrs120 (lo2 cFts c0 c1 c2 c3 : Nat) : BitVec 120 :=
  BitVec.ofNat 120 (lo2 + 4 * (cFts + c0 * 2 ^ 26 + c1 * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 95))

private theorem testBit_amp {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik]
    simp [show ¬ (k ≤ i) by omega]
  · rw [if_neg hik]
    have : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, show k ≤ i by omega]

theorem packCtrs120_bit (lo2 cF c0 c1 c2 c3 i : Nat) (hlo : lo2 < 4)
    (hf : cF < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) (h3 : c3 < 2 ^ 23) (hi : i < 120) :
    (packCtrs120 lo2 cF c0 c1 c2 c3).getLsbD i =
      if i < 2 then lo2.testBit i
      else if i < 28 then cF.testBit (i - 2)
      else if i < 51 then c0.testBit (i - 28)
      else if i < 74 then c1.testBit (i - 51)
      else if i < 97 then c2.testBit (i - 74)
      else c3.testBit (i - 97) := by
  have hEq : lo2 + 4 * (cF + c0 * 2 ^ 26 + c1 * 2 ^ 49 + c2 * 2 ^ 72 + c3 * 2 ^ 95) =
      lo2 + (cF + (c0 + (c1 + (c2 + c3 * 2 ^ 23) * 2 ^ 23) * 2 ^ 23) * 2 ^ 26) * 2 ^ 2 := by ring
  rw [packCtrs120, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hEq]
  simp only [hi, decide_true, Bool.true_and]
  rw [testBit_amp (by omega : lo2 < 2 ^ 2)]
  split_ifs with ha hb hc hd he
  · rfl
  · rw [testBit_amp hf, if_pos (by omega)]
  · rw [testBit_amp hf, if_neg (by omega), testBit_amp h0, if_pos (by omega)]; congr 1 <;> omega
  · rw [testBit_amp hf, if_neg (by omega), testBit_amp h0, if_neg (by omega), testBit_amp h1, if_pos (by omega)]
    congr 1 <;> omega
  · rw [testBit_amp hf, if_neg (by omega), testBit_amp h0, if_neg (by omega), testBit_amp h1, if_neg (by omega),
      testBit_amp h2, if_pos (by omega)]; congr 1 <;> omega
  · rw [testBit_amp hf, if_neg (by omega), testBit_amp h0, if_neg (by omega), testBit_amp h1, if_neg (by omega),
      testBit_amp h2, if_neg (by omega)]; congr 1 <;> omega

/-- The two low bits of the packed field are the two high bits `lo2` it was packed behind. -/
theorem packCtrs120_lo_bit (b : BitVec 8) (cF c0 c1 c2 c3 : Nat)
    (hf : cF < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) (h3 : c3 < 2 ^ 23)
    (k : Nat) (hk : k < 2) :
    ((packCtrs120 (b.toNat % 4) cF c0 c1 c2 c3).extractLsb' 0 8).getLsbD k = b.getLsbD k := by
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add,
    packCtrs120_bit _ _ _ _ _ _ k (Nat.mod_lt _ (by decide)) hf h0 h1 h2 h3 (by omega), if_pos hk]
  simp only [show k < 8 by omega, decide_true, Bool.true_and]
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
  simp [hk, BitVec.getLsbD]

private theorem testBit_hi {c n k : Nat} (hc : c < 2 ^ n) (hk : n ≤ k) : c.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hk))

theorem packCtrs120_lo64 (b : BitVec 8) (cF c0 c1 c2 c3 : Nat)
    (hf : cF < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) (h3 : c3 < 2 ^ 23) :
    (packCtrs120 (b.toNat % 4) cF c0 c1 c2 c3).extractLsb' 0 64 =
      (((BitVec.ofNat 64 cF <<< 2 ||| BitVec.ofNat 64 c0 <<< 28) ||| BitVec.ofNat 64 c1 <<< 51) |||
        (b.zeroExtend 64 &&& 3#64)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add,
    packCtrs120_bit _ _ _ _ _ _ i (Nat.mod_lt _ (by decide)) hf h0 h1 h2 h3 (by omega)]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  have h3b : Nat.testBit 3 i = decide (i < 2) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h
    · rfl
    · rfl
    · rw [testBit_hi (n := 2) (by decide) h]; simp; omega
  rw [h3b]
  by_cases ha : i < 2
  · rw [if_pos ha]
    have hlo : (b.toNat % 4).testBit i = b.getLsbD i := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]; simp [ha, BitVec.getLsbD]
    simp [hlo, ha, show i < 8 by omega, show ¬ (2 ≤ i) by omega, show ¬ (28 ≤ i) by omega, show ¬ (51 ≤ i) by omega]
  · rw [if_neg ha]
    by_cases hb : i < 28
    · rw [if_pos hb]
      simp [ha, show 2 ≤ i by omega, show i < 28 by omega, show i < 51 by omega, show i - 2 < 64 by omega]
    · rw [if_neg hb]
      by_cases hc : i < 51
      · rw [if_pos hc]
        simp [ha, show 2 ≤ i by omega, show ¬ i < 28 by omega, show i < 51 by omega,
          testBit_hi hf (show 26 ≤ i - 2 by omega), show i - 28 < 64 by omega]
      · rw [if_neg hc, if_pos (by omega : i < 74)]
        simp [ha, show 2 ≤ i by omega, show ¬ i < 28 by omega, show ¬ i < 51 by omega,
          testBit_hi hf (show 26 ≤ i - 2 by omega), testBit_hi h0 (show 23 ≤ i - 28 by omega),
          show i - 51 < 64 by omega]

theorem packCtrs120_hi56 (lo2 cF c0 c1 c2 c3 : Nat) (hlo : lo2 < 4)
    (hf : cF < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) (h3 : c3 < 2 ^ 23) :
    ((packCtrs120 lo2 cF c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 =
      ((BitVec.ofNat 64 c1 >>> 13 ||| BitVec.ofNat 64 c2 <<< 10) ||| BitVec.ofNat 64 c3 <<< 33) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat]
  by_cases h56 : i < 56
  · simp only [h56, decide_true, Bool.true_and]
    rw [packCtrs120_bit _ _ _ _ _ _ (64 + i) hlo hf h0 h1 h2 h3 (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases hb : 64 + i < 74
    · rw [if_pos hb]
      simp [show i < 10 by omega, show i < 33 by omega, show 13 + i < 64 by omega,
        show 64 + i - 51 = 13 + i by omega, show i + 13 = 13 + i by omega]
    · rw [if_neg hb]
      by_cases hc : 64 + i < 97
      · rw [if_pos hc]
        simp [show ¬ i < 10 by omega, show i < 33 by omega, show i - 10 < 64 by omega,
          show 64 + i - 74 = i - 10 by omega, testBit_hi h1 (show 23 ≤ 13 + i by omega)]
      · rw [if_neg hc]
        simp [show ¬ i < 10 by omega, show ¬ i < 33 by omega, show i - 33 < 64 by omega,
          show 64 + i - 97 = i - 33 by omega, testBit_hi h1 (show 23 ≤ 13 + i by omega),
          testBit_hi h2 (show 23 ≤ i - 10 by omega)]
  · simp only [h56, decide_false, Bool.false_and]
    simp [show ¬ i < 10 by omega, show ¬ i < 33 by omega, testBit_hi h1 (show 23 ≤ 13 + i by omega),
      testBit_hi h2 (show 23 ≤ i - 10 by omega), testBit_hi h3 (show 23 ≤ i - 33 by omega)]

/-! ### 2.1 `pack_ctrs` (`35` insns, `103` steps, `signImage`) -/

def packCtrsClob : List Reg := [.x5, .x6, .x7, .x28, .x29]

private def pcBlkSetup : List (BitVec 32) := (packCtrsCode.drop 0).take 19
private def pcBlkSetupB : List (BitVec 32) := (packCtrsCode.drop 20).take 3
private def pcBlkL0Post : List (BitVec 32) := (packCtrsCode.drop 24).take 4
private def pcBlkMid : List (BitVec 32) := (packCtrsCode.drop 28).take 1
private def pcBlkL1Post : List (BitVec 32) := (packCtrsCode.drop 30).take 4

set_option maxRecDepth 16000 in
shrincs_block pcSymSetup := symRun {} pcBlkSetup 0x1000#64 32
set_option maxRecDepth 16000 in
shrincs_block pcSymSetupB := symRun {} pcBlkSetupB 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block pcSymL0Post := symRun {} pcBlkL0Post 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block pcSymMid := symRun {} pcBlkMid 0x1000#64 4
set_option maxRecDepth 16000 in
shrincs_block pcSymL1Post := symRun {} pcBlkL1Post 0x1000#64 8

set_option maxRecDepth 16000 in
private theorem pcIndepSetup : allPcIndep pcBlkSetup = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepSetupB : allPcIndep pcBlkSetupB = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepL0Post : allPcIndep pcBlkL0Post = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepMid : allPcIndep pcBlkMid = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepL1Post : allPcIndep pcBlkL1Post = true := rfl

private theorem pcPresSetup : regFilePreserved packCtrsClob pcSymSetup.res.st.regs = true := rfl
private theorem pcMemNilSetup : pcSymSetup.res.st.mem = [] := rfl
private theorem pcPresSetupB : regFilePreserved [.x6, .x28] pcSymSetupB.res.st.regs = true := rfl
private theorem pcMemNilSetupB : pcSymSetupB.res.st.mem = [] := rfl
private theorem decode_lbu_x28_x5_0 : decodeInstruction 0x0002ce03#32 = some (.base (.LBU .x28 .x5 0#12)) := rfl
private theorem pcPresL0Post : regFilePreserved [.x5, .x6, .x28] pcSymL0Post.res.st.regs = true := rfl
private theorem pcMemNilL0Post : pcSymL0Post.res.st.mem = [] := rfl
private theorem pcPresMid : regFilePreserved [.x28] pcSymMid.res.st.regs = true := rfl
private theorem pcMemNilMid : pcSymMid.res.st.mem = [] := rfl
private theorem pcPresL1Post : regFilePreserved [.x5, .x7, .x28] pcSymL1Post.res.st.regs = true := rfl
private theorem pcMemNilL1Post : pcSymL1Post.res.st.mem = [] := rfl

private theorem decode_sb_x5_x6_0 : decodeInstruction 0x00628023#32 = some (.base (.SB .x5 .x6 0#12)) := rfl
private theorem decode_sb_x5_x7_0_pc : decodeInstruction 0x00728023#32 = some (.base (.SB .x5 .x7 0#12)) := rfl

private theorem bv_shr_shr (v : Word) (a b : Nat) : (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1; omega

set_option maxRecDepth 16000 in
private theorem packCtrs_loop0 {image : Image} {base : Word}
    (hcode : CodeAt image base packCtrsCode)
    (hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) pcBlkL0Post) :
    ∀ (rem : Nat) (ptr : Nat) (val : Word) (s : MachineState),
      1 ≤ rem → rem ≤ 8 → ptr + rem ≤ 0x1000 →
      s.pc = base + BitVec.ofNat 64 (4 * 23) →
      s.getReg .x5 = BitVec.ofNat 64 ptr →
      s.getReg .x6 = val →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      ∃ t : MachineState,
        Steps image s (5 * rem) (5 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
        t.getReg .x5 = BitVec.ofNat 64 (ptr + rem) ∧
        RegsPreserved [.x5, .x6, .x28] s t ∧
        (∀ j < rem, t.getByte (BitVec.ofNat 64 (ptr + j)) = (val >>> (8 * j)).truncate 8) ∧
        (∀ a : Word, (a.toNat < ptr ∨ ptr + rem ≤ a.toNat) → t.getByte a = s.getByte a) := by
  have hsb_code : packCtrsCode[23]? = some 0x00628023#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro ptr val s _ hrem hptr hpc hx5 hx6 hx28
    have hfsb : fetch image s = some (.base (.SB .x5 .x6 0#12)) := by
      rw [CodeAt.fetch_at hcode 23 _ hsb_code s hpc, decode_sb_x5_x6_0]
    have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 ptr := by
      rw [hx5]; simp [signExtend12]
    have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptr < 2 ^ 64)]
        simp [MEMORY_BYTES]; omega) (by omega)
    have hstSb := Steps.of_sb hfsb hv
    set s1 := (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x6).truncate 8)).setPC (s.pc + 4#64)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 24) := by
      change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstPost : Steps image s1 4 4 _ := symRun_reloc pcSymL0Post pcIndepL0Post hsubPost s1 hs1_pc trivial
    set s2 := pcSymL0Post.res.st.toState s1
      (pcSymL0Post.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 ptr := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx5
    have hs1_x6 : s1.getReg .x6 = val := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx6
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (rem' + 1) := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx28
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (ptr + 1) := by
      simp only [s2, SymState.toState_getReg, pcSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x5]
      exact bv_ofNat_add ptr 1
    have hs2_x6 : s2.getReg .x6 = val >>> 8 := by
      simp only [s2, SymState.toState_getReg, pcSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x6]; rfl
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 rem' := by
      simp only [s2, SymState.toState_getReg, pcSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x28]
      exact bv_ofNat_add_neg1 (by omega)
    have hs2_byte_eq : s2.getByte (BitVec.ofNat 64 ptr) = val.truncate 8 := by
      have hm : s2.getByte (BitVec.ofNat 64 ptr) =
          (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x6).truncate 8)).getByte (BitVec.ofNat 64 ptr) := by
        unfold MachineState.getByte
        rw [SymState.memEq_of_nil pcMemNilL0Post s1 _]
        dsimp only [s1]; rw [MachineState.getMem_setPC]
      rw [hm, haddr, getByte_setByte_eq, hx6]
    have hs2_byte_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 ptr → s2.getByte a = s.getByte a := by
      intro a hne
      have hm : s2.getByte a =
          (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x6).truncate 8)).getByte a := by
        unfold MachineState.getByte
        rw [SymState.memEq_of_nil pcMemNilL0Post s1 _]
        dsimp only [s1]; rw [MachineState.getMem_setPC]
      rw [hm, haddr, getByte_setByte_ne _ _ _ _ hne]
    have hr01 : RegsPreserved [] s s1 :=
      (setByte_regsPreserved [] s _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
    have hr_step : RegsPreserved [.x5, .x6, .x28] s s2 :=
      hr01.trans (SymState.regsPreserved pcPresL0Post s1 _) (by simp) (fun _ h => h)
    cases rem' with
    | zero =>
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [s2, SymState.toState_pc, pcSymL0Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28]
        have h0 : BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0#64 := rfl
        rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0x10#64
      refine ⟨s2, Steps.of_eq (hstSb.trans hstPost) rfl rfl, hs2_pc, hs2_x5, hr_step, ?_, ?_⟩
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs2_byte_eq
      · intro a ha; apply hs2_byte_ne; intro heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (rem'' + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at this; simp at this
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 23) := by
        simp only [s2, SymState.toState_pc, pcSymL0Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28]
        rw [bv_ofNat_add_neg1 (by omega)]
        have hbne : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := bne_iff_ne.mpr hne0
        rw [hbne]; simp only [↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) (0xfffffffffffffffc#64)
      obtain ⟨t, hstTail, htpc, htx5, hrtail, htbytes, htne⟩ :=
        ih (ptr + 1) (val >>> 8) s2 (by omega) (by omega) (by omega) hs2_pc hs2_x5 hs2_x6 hs2_x28
      refine ⟨t, Steps.of_eq ((hstSb.trans hstPost).trans hstTail) (by omega) (by omega),
        htpc, by rw [htx5]; congr 1; omega, hr_step.trans hrtail (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          have h1 := htne (BitVec.ofNat 64 ptr) (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; left; omega)
          simpa using h1.trans hs2_byte_eq
        | succ j' =>
          have h1 := htbytes j' (by omega)
          rw [show ptr + 1 + j' = ptr + (j' + 1) by omega] at h1
          rw [h1, bv_shr_shr]
          congr 2; omega
      · intro a ha
        rw [htne a (by omega)]
        apply hs2_byte_ne; intro heq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega

set_option maxRecDepth 16000 in
private theorem packCtrs_loop1 {image : Image} {base : Word}
    (hcode : CodeAt image base packCtrsCode)
    (hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) pcBlkL1Post) :
    ∀ (rem : Nat) (ptr : Nat) (val : Word) (s : MachineState),
      1 ≤ rem → rem ≤ 7 → ptr + rem ≤ 0x1000 →
      s.pc = base + BitVec.ofNat 64 (4 * 29) →
      s.getReg .x5 = BitVec.ofNat 64 ptr →
      s.getReg .x7 = val →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      ∃ t : MachineState,
        Steps image s (5 * rem) (5 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 34) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        (∀ j < rem, t.getByte (BitVec.ofNat 64 (ptr + j)) = (val >>> (8 * j)).truncate 8) ∧
        (∀ a : Word, (a.toNat < ptr ∨ ptr + rem ≤ a.toNat) → t.getByte a = s.getByte a) := by
  have hsb_code : packCtrsCode[29]? = some 0x00728023#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro ptr val s _ hrem hptr hpc hx5 hx7 hx28
    have hfsb : fetch image s = some (.base (.SB .x5 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 29 _ hsb_code s hpc, decode_sb_x5_x7_0_pc]
    have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 ptr := by
      rw [hx5]; simp [signExtend12]
    have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptr < 2 ^ 64)]
        simp [MEMORY_BYTES]; omega) (by omega)
    have hstSb := Steps.of_sb hfsb hv
    set s1 := (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x7).truncate 8)).setPC (s.pc + 4#64)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 30) := by
      change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstPost : Steps image s1 4 4 _ := symRun_reloc pcSymL1Post pcIndepL1Post hsubPost s1 hs1_pc trivial
    set s2 := pcSymL1Post.res.st.toState s1
      (pcSymL1Post.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 ptr := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx5
    have hs1_x7 : s1.getReg .x7 = val := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx7
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (rem' + 1) := by dsimp only [s1]; rw [MachineState.getReg_setPC]; exact hx28
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (ptr + 1) := by
      simp only [s2, SymState.toState_getReg, pcSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x5]
      exact bv_ofNat_add ptr 1
    have hs2_x7 : s2.getReg .x7 = val >>> 8 := by
      simp only [s2, SymState.toState_getReg, pcSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x7]; rfl
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 rem' := by
      simp only [s2, SymState.toState_getReg, pcSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x28]
      exact bv_ofNat_add_neg1 (by omega)
    have hs2_byte_eq : s2.getByte (BitVec.ofNat 64 ptr) = val.truncate 8 := by
      have hm : s2.getByte (BitVec.ofNat 64 ptr) =
          (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x7).truncate 8)).getByte (BitVec.ofNat 64 ptr) := by
        unfold MachineState.getByte
        rw [SymState.memEq_of_nil pcMemNilL1Post s1 _]
        dsimp only [s1]; rw [MachineState.getMem_setPC]
      rw [hm, haddr, getByte_setByte_eq, hx7]
    have hs2_byte_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 ptr → s2.getByte a = s.getByte a := by
      intro a hne
      have hm : s2.getByte a =
          (s.setByte (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x7).truncate 8)).getByte a := by
        unfold MachineState.getByte
        rw [SymState.memEq_of_nil pcMemNilL1Post s1 _]
        dsimp only [s1]; rw [MachineState.getMem_setPC]
      rw [hm, haddr, getByte_setByte_ne _ _ _ _ hne]
    have hr01 : RegsPreserved [] s s1 :=
      (setByte_regsPreserved [] s _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
    have hr_step : RegsPreserved [.x5, .x7, .x28] s s2 :=
      hr01.trans (SymState.regsPreserved pcPresL1Post s1 _) (by simp) (fun _ h => h)
    cases rem' with
    | zero =>
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 34) := by
        simp only [s2, SymState.toState_pc, pcSymL1Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28]
        have h0 : BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0#64 := rfl
        rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0x10#64
      refine ⟨s2, Steps.of_eq (hstSb.trans hstPost) rfl rfl, hs2_pc, hr_step, ?_, ?_⟩
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs2_byte_eq
      · intro a ha; apply hs2_byte_ne; intro heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (rem'' + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at this; simp at this
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s2, SymState.toState_pc, pcSymL1Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28]
        rw [bv_ofNat_add_neg1 (by omega)]
        have hbne : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := bne_iff_ne.mpr hne0
        rw [hbne]; simp only [↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) (0xfffffffffffffffc#64)
      obtain ⟨t, hstTail, htpc, hrtail, htbytes, htne⟩ :=
        ih (ptr + 1) (val >>> 8) s2 (by omega) (by omega) (by omega) hs2_pc hs2_x5 hs2_x7 hs2_x28
      refine ⟨t, Steps.of_eq ((hstSb.trans hstPost).trans hstTail) (by omega) (by omega),
        htpc, hr_step.trans hrtail (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          have h1 := htne (BitVec.ofNat 64 ptr) (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; left; omega)
          simpa using h1.trans hs2_byte_eq
        | succ j' =>
          have h1 := htbytes j' (by omega)
          rw [show ptr + 1 + j' = ptr + (j' + 1) by omega] at h1
          rw [h1, bv_shr_shr]
          congr 2; omega
      · intro a ha
        rw [htne a (by omega)]
        apply hs2_byte_ne; intro heq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega

set_option maxRecDepth 16000 in
theorem packCtrs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base packCtrsCode)
    (cFts c0 c1 c2 c3 : Nat)
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23) (h3 : c3 < 2 ^ 23)
    (s : MachineState) (hpc : s.pc = base)
    (hmF : s.getMem ADDR_CTRS = BitVec.ofNat 64 cFts)
    (hm0 : s.getMem (ADDR_CTRS + 8#64) = BitVec.ofNat 64 c0)
    (hm1 : s.getMem (ADDR_CTRS + 16#64) = BitVec.ofNat 64 c1)
    (hm2 : s.getMem (ADDR_CTRS + 24#64) = BitVec.ofNat 64 c2)
    (hm3 : s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 c3) :
    ∃ t : MachineState,
      Steps image s 100 100 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved packCtrsClob s t ∧
      (∀ j < 15, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
        (packCtrs120 ((s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR))).toNat % 4) cFts c0 c1 c2 c3).extractLsb' (8 * j) 8) ∧
      (∀ a : Word, (a.toNat < LAYOUT_SIG + OFF_CTR ∨ LAYOUT_SIG + OFF_CTR + 15 ≤ a.toNat) →
        t.getByte a = s.getByte a) := by
  have hret_code : packCtrsCode[34]? = some 0x00008067#32 := rfl
  have hlbu_code : packCtrsCode[19]? = some 0x0002ce03#32 := rfl
  have hsubSetup : CodeAt image base pcBlkSetup := by simpa [pcBlkSetup] using CodeAt.sub hcode 0 19 (by decide)
  have hsubSetupB : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) pcBlkSetupB := CodeAt.sub hcode 20 3 (by decide)
  have hsubL0Post : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) pcBlkL0Post := CodeAt.sub hcode 24 4 (by decide)
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) pcBlkMid := CodeAt.sub hcode 28 1 (by decide)
  have hsubL1Post : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) pcBlkL1Post := CodeAt.sub hcode 30 4 (by decide)
  have hoblSetup : pcSymSetup.res.obligs s := by
    simp [Result.obligs, pcSymSetup.res, Oblig.all]
  have hstSetup := symRun_reloc pcSymSetup pcIndepSetup hsubSetup s hpc hoblSetup
  set s0 := pcSymSetup.res.st.toState s (pcSymSetup.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [s0, SymState.toState_pc, pcSymSetup.res, E.eval]; exact bv_reloc_pc0 base 0x4c#64
  have hs0_x5 : s0.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR) := by
    simp [s0, pcSymSetup.res, RegFile.get, E.eval, LAYOUT_SIG, OFF_CTR]
  have hs0_x6 : s0.getReg .x6 =
      ((BitVec.ofNat 64 cFts <<< 2 ||| BitVec.ofNat 64 c0 <<< 28) ||| BitVec.ofNat 64 c1 <<< 51) := by
    simp only [s0, SymState.toState_getReg, pcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
    simpa [ADDR_CTRS] using congrArg id (by rw [show (0x1350#64 : Word) = ADDR_CTRS from rfl,
      show (0x1358#64 : Word) = ADDR_CTRS + 8#64 from rfl,
      show (0x1360#64 : Word) = ADDR_CTRS + 16#64 from rfl, hmF, hm0, hm1] :
      ((s.getMem 0x1350#64 <<< 2 ||| s.getMem 0x1358#64 <<< 28) ||| s.getMem 0x1360#64 <<< 51) =
      ((BitVec.ofNat 64 cFts <<< 2 ||| BitVec.ofNat 64 c0 <<< 28) ||| BitVec.ofNat 64 c1 <<< 51))
  have hs0_x7 : s0.getReg .x7 = ((BitVec.ofNat 64 c1 >>> 13 ||| BitVec.ofNat 64 c2 <<< 10) ||| BitVec.ofNat 64 c3 <<< 33) := by
    simp only [s0, SymState.toState_getReg, pcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
    simpa [ADDR_CTRS] using congrArg id (by rw [show (0x1360#64 : Word) = ADDR_CTRS + 16#64 from rfl,
      show (0x1368#64 : Word) = ADDR_CTRS + 24#64 from rfl,
      show (0x1370#64 : Word) = ADDR_CTRS + 32#64 from rfl, hm1, hm2, hm3] :
      ((s.getMem 0x1360#64 >>> 13 ||| s.getMem 0x1368#64 <<< 10) ||| s.getMem 0x1370#64 <<< 33) =
      ((BitVec.ofNat 64 c1 >>> 13 ||| BitVec.ofNat 64 c2 <<< 10) ||| BitVec.ofNat 64 c3 <<< 33))
  -- lbu t3, 0(t0)
  have hflbu : fetch image s0 = some (.base (.LBU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 19 _ hlbu_code s0 hs0_pc, decode_lbu_x28_x5_0]
  have haddr : s0.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR) := by
    rw [hs0_x5]; simp [signExtend12]
  have hv : accessValid (s0.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr]; exact accessValid_of_nat _ 1 (by simp [LAYOUT_SIG, OFF_CTR, MEMORY_BYTES]) (by omega)
  have hstLbu := Steps.of_lbu hflbu hv
  set s0b := (s0.setReg .x28 ((s0.getByte (s0.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s0.pc + 4#64)
  have hs0b_pc : s0b.pc = base + BitVec.ofNat 64 (4 * 20) := by
    change s0.pc + 4#64 = _; rw [hs0_pc, BitVec.add_assoc]; rfl
  set b0 := s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR))
  have hs0b_x28 : s0b.getReg .x28 = b0.zeroExtend 64 := by
    dsimp only [s0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    unfold MachineState.getByte; rw [SymState.memEq_of_nil pcMemNilSetup s _]; rfl
  have hs0b_x6 : s0b.getReg .x6 = s0.getReg .x6 := by
    dsimp only [s0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s0 .x28 .x6 _ (by decide)]
  have hs0b_x7 : s0b.getReg .x7 = s0.getReg .x7 := by
    dsimp only [s0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s0 .x28 .x7 _ (by decide)]
  have hs0b_x5 : s0b.getReg .x5 = s0.getReg .x5 := by
    dsimp only [s0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s0 .x28 .x5 _ (by decide)]
  -- setup B: t3 &= 3; t1 |= t3; t3 := 8
  have hstSetupB := symRun_reloc pcSymSetupB pcIndepSetupB hsubSetupB s0b hs0b_pc trivial
  set s1 := pcSymSetupB.res.st.toState s0b (pcSymSetupB.res.pc.eval s0b + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s1, SymState.toState_pc, pcSymSetupB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0xc#64
  have hrB : RegsPreserved [.x6, .x28] s0b s1 := SymState.regsPreserved pcPresSetupB s0b _
  have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR) := by
    rw [hrB .x5 (by decide), hs0b_x5, hs0_x5]
  have hs1_x6 : s1.getReg .x6 = (packCtrs120 (b0.toNat % 4) cFts c0 c1 c2 c3).extractLsb' 0 64 := by
    rw [packCtrs120_lo64 b0 cFts c0 c1 c2 c3 hf h0 h1 h2 h3]
    simp only [s1, SymState.toState_getReg, pcSymSetupB.res, RegFile.get, E.eval, BinOp.eval, hs0b_x6, hs0b_x28, hs0_x6]
  have hs1_x7 : s1.getReg .x7 = ((packCtrs120 (b0.toNat % 4) cFts c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 := by
    rw [packCtrs120_hi56 _ cFts c0 c1 c2 c3 (Nat.mod_lt _ (by decide)) hf h0 h1 h2 h3, hrB .x7 (by decide), hs0b_x7, hs0_x7]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 8 := by
    simp [s1, pcSymSetupB.res, RegFile.get, E.eval]
  have hstSetup' : Steps image s 23 23 s1 := Steps.of_eq ((hstSetup.trans hstLbu).trans hstSetupB) rfl rfl
  have hmemS1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil pcMemNilSetupB s0b _]; dsimp only [s0b]
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.memEq_of_nil pcMemNilSetup s _]
  obtain ⟨s2, hstL0, hs2_pc, hs2_x5, hrL0, hbL0, hbneL0⟩ :=
    packCtrs_loop0 hcode hsubL0Post 8 (LAYOUT_SIG + OFF_CTR) _ s1 (by decide) (by decide)
      (by decide) hs1_pc hs1_x5 hs1_x6 hs1_x28
  have hstMid := symRun_reloc pcSymMid pcIndepMid hsubMid s2 hs2_pc trivial
  set s3 := pcSymMid.res.st.toState s2 (pcSymMid.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
    simp only [s3, SymState.toState_pc, pcSymMid.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 4#64
  have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8) := by
    rw [SymState.regsPreserved pcPresMid s2 _ .x5 (by decide), hs2_x5]
  have hs3_x7 : s3.getReg .x7 = ((packCtrs120 (b0.toNat % 4) cFts c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 := by
    rw [SymState.regsPreserved pcPresMid s2 _ .x7 (by decide), hrL0 .x7 (by decide), hs1_x7]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 7 := by
    simp [s3, pcSymMid.res, RegFile.get, E.eval]
  obtain ⟨s4, hstL1, hs4_pc, hrL1, hbL1, hbneL1⟩ :=
    packCtrs_loop1 hcode hsubL1Post 7 (LAYOUT_SIG + OFF_CTR + 8) _ s3 (by decide) (by decide)
      (by decide) hs3_pc hs3_x5 hs3_x7 hs3_x28
  have hstRet := Steps.of_ret hcode 34 hret_code s4 hs4_pc
  set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  have hrLbu : RegsPreserved [.x28] s0 s0b :=
    (setReg_regsPreserved (by decide) s0 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_s1 : RegsPreserved packCtrsClob s s1 :=
    (((SymState.regsPreserved pcPresSetup s _).trans hrLbu (fun _ h => h) (by decide)).trans hrB (fun _ h => h) (by decide))
  have hregs_s4 : RegsPreserved packCtrsClob s s4 :=
    ((hregs_s1.trans hrL0 (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved pcPresMid s2 _) (fun _ h => h) (by decide)).trans hrL1 (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((hstSetup'.trans hstL0).trans hstMid).trans hstL1).trans hstRet) rfl rfl,
    ?_, hregs_s4.trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp), ?_, ?_⟩
  · change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s4 .x1 (by decide)]
  · intro j hj
    have hgt : t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
        s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) := by
      unfold MachineState.getByte; rw [MachineState.getMem_setPC]
    rw [hgt]
    by_cases hj8 : j < 8
    · rw [hbneL1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_CTR]; omega)]; left; omega)]
      have hmid : s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
          s2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) := by
        unfold MachineState.getByte; rw [SymState.memEq_of_nil pcMemNilMid s2 _]
      rw [hmid, hbL0 j hj8]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_extractLsb', hk, show 8 * j + k < 64 by omega, show k + 8 * j = 8 * j + k by omega]
    · have hj7 : j - 8 < 7 := by omega
      have haddr : LAYOUT_SIG + OFF_CTR + j = LAYOUT_SIG + OFF_CTR + 8 + (j - 8) := by omega
      rw [haddr, hbL1 (j - 8) hj7]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_extractLsb', hk, show 8 * (j - 8) + k < 56 by omega,
        show 8 * (j - 8) + k < 64 by omega, show 64 + (8 * (j - 8) + k) = 8 * j + k by omega,
        show k + 8 * (j - 8) = 8 * (j - 8) + k by omega]
  · intro a ha
    have hgt : t.getByte a = s4.getByte a := by unfold MachineState.getByte; rw [MachineState.getMem_setPC]
    rw [hgt, hbneL1 a (by omega)]
    have hmid : s3.getByte a = s2.getByte a := by unfold MachineState.getByte; rw [SymState.memEq_of_nil pcMemNilMid s2 _]
    rw [hmid, hbneL0 a (by omega)]
    unfold MachineState.getByte; rw [hmemS1]

/-! ### 2.2 `unpack_ctrs` (`41` insns, `119` steps, `verifyImage`, ZERO mutation of SIG) -/

def unpackCtrsClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]
def unpackCtrsMem : List (Nat × Nat) := [(0x1350, 0x1378)]

private def ucBlkInit0 : List (BitVec 32) := (unpackCtrsCode.drop 0).take 5
private def ucBlkL0Post : List (BitVec 32) := (unpackCtrsCode.drop 6).take 5
private def ucBlkInit1 : List (BitVec 32) := (unpackCtrsCode.drop 11).take 3
private def ucBlkL1Post : List (BitVec 32) := (unpackCtrsCode.drop 15).take 5
private def ucBlkStore : List (BitVec 32) := (unpackCtrsCode.drop 20).take 20

set_option maxRecDepth 16000 in
shrincs_block ucSymInit0 := symRun {} ucBlkInit0 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block ucSymL0Post := symRun {} ucBlkL0Post 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block ucSymInit1 := symRun {} ucBlkInit1 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block ucSymL1Post := symRun {} ucBlkL1Post 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block ucSymStore := symRun {} ucBlkStore 0x1000#64 32

set_option maxRecDepth 16000 in
private theorem ucIndepInit0 : allPcIndep ucBlkInit0 = true := rfl
set_option maxRecDepth 16000 in
private theorem ucIndepL0Post : allPcIndep ucBlkL0Post = true := rfl
set_option maxRecDepth 16000 in
private theorem ucIndepInit1 : allPcIndep ucBlkInit1 = true := rfl
set_option maxRecDepth 16000 in
private theorem ucIndepL1Post : allPcIndep ucBlkL1Post = true := rfl
set_option maxRecDepth 16000 in
private theorem ucIndepStore : allPcIndep ucBlkStore = true := rfl

private theorem ucPresInit0 : regFilePreserved unpackCtrsClob ucSymInit0.res.st.regs = true := rfl
private theorem ucMemNilInit0 : ucSymInit0.res.st.mem = [] := rfl
private theorem ucPresL0Post : regFilePreserved [.x5, .x6, .x28, .x30] ucSymL0Post.res.st.regs = true := rfl
private theorem ucMemNilL0Post : ucSymL0Post.res.st.mem = [] := rfl
private theorem ucPresInit1 : regFilePreserved [.x7, .x28, .x29] ucSymInit1.res.st.regs = true := rfl
private theorem ucMemNilInit1 : ucSymInit1.res.st.mem = [] := rfl
private theorem ucPresL1Post : regFilePreserved [.x5, .x7, .x28, .x30] ucSymL1Post.res.st.regs = true := rfl
private theorem ucMemNilL1Post : ucSymL1Post.res.st.mem = [] := rfl
private theorem ucPresStore : regFilePreserved [.x5, .x28, .x29] ucSymStore.res.st.regs = true := rfl

private theorem decode_lbu_x30_x5_0 : decodeInstruction 0x0002cf03#32 = some (.base (.LBU .x30 .x5 0#12)) := rfl

private theorem unpack_or_byte_acc (w : Word) (b : BitVec 8) (k : Nat) (hk : k < 8)
    (hhi : ∀ i, 8 * k ≤ i → i < 64 → w.getLsbD i = false) :
    ∀ i < 64, (w ||| (b.zeroExtend 64 <<< (8 * k))).getLsbD i =
      if i < 8 * k then w.getLsbD i
      else if i < 8 * (k + 1) then b.getLsbD (i - 8 * k)
      else false := by
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h1 : i < 8 * k
  · simp [h1, show ¬ (8 * k ≤ i) by omega]
  · rw [hhi i (by omega) hi, Bool.false_or]
    by_cases h2 : i < 8 * (k + 1)
    · simp [h1, h2, hi, show i - 8 * k < 64 by omega]
    · simp [h1, h2, hi, BitVec.getLsbD_of_ge b (i - 8 * k) (by omega)]

set_option maxRecDepth 16000 in
private theorem unpackCtrs_loop0 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackCtrsCode)
    (hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) ucBlkL0Post)
    (v120 : BitVec 120) :
    ∀ (rem : Nat) (k : Nat) (acc : Word) (s : MachineState),
      1 ≤ rem → k + rem = 8 →
      (∀ i, 8 * k ≤ i → i < 64 → acc.getLsbD i = false) →
      (∀ i < 8 * k, acc.getLsbD i = v120.getLsbD i) →
      (∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8) →
      s.pc = base + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + k) →
      s.getReg .x6 = acc →
      s.getReg .x28 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x29 = 64#64 →
      ∃ t : MachineState,
        Steps image s (6 * rem) (6 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8) ∧
        t.getReg .x6 = v120.extractLsb' 0 64 ∧
        RegsPreserved [.x5, .x6, .x28, .x30] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hlbu_code : unpackCtrsCode[5]? = some 0x0002cf03#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro k acc s _ hkr hacc_hi hacc_lo hbytes hpc hx5 hx6 hx28 hx29
    have hflbu : fetch image s = some (.base (.LBU .x30 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 5 _ hlbu_code s hpc, decode_lbu_x30_x5_0]
    have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + k) := by
      rw [hx5]; simp [signExtend12]
    have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_CTR]; omega)]
        simp [LAYOUT_SIG, OFF_CTR, MEMORY_BYTES]; omega) (by omega)
    have hstLbu := Steps.of_lbu hflbu hv
    set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstPost := symRun_reloc ucSymL0Post ucIndepL0Post hsubPost s1 hs1_pc trivial
    set s2 := ucSymL0Post.res.st.toState s1
      (ucSymL0Post.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + k) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x5 _ (by decide), hx5]
    have hs1_x6 : s1.getReg .x6 = acc := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x6 _ (by decide), hx6]
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (8 * k) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x28 _ (by decide), hx28]
    have hs1_x29 : s1.getReg .x29 = 64#64 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x29 _ (by decide), hx29]
    have hs1_x30 : s1.getReg .x30 = (v120.extractLsb' (8 * k) 8).zeroExtend 64 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hbytes k (by omega)]
    set acc' := acc ||| ((v120.extractLsb' (8 * k) 8).zeroExtend 64 <<< (8 * k))
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + (k + 1)) := by
      simp only [s2, SymState.toState_getReg, ucSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x5]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs2_x6 : s2.getReg .x6 = acc' := by
      simp only [s2, SymState.toState_getReg, ucSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x6, hs1_x30, hs1_x28]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [s2, SymState.toState_getReg, ucSymL0Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x28]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs2_x29 : s2.getReg .x29 = 64#64 := by
      rw [SymState.regsPreserved ucPresL0Post s1 _ .x29 (by decide), hs1_x29]
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil ucMemNilL0Post s1 _ a]
      dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hr_step : RegsPreserved [.x5, .x6, .x28, .x30] s s2 :=
      ((setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).trans
        (SymState.regsPreserved ucPresL0Post s1 _) (fun _ h => h) (fun _ h => h)
    have hacc'_lo : ∀ i < 8 * (k + 1), acc'.getLsbD i = v120.getLsbD i := by
      intro i hi
      rw [unpack_or_byte_acc acc _ k (by omega) hacc_hi i (by omega)]
      by_cases h1 : i < 8 * k
      · simp [h1, hacc_lo i h1]
      · simp [h1, hi, BitVec.getLsbD_extractLsb', show i - 8 * k < 8 by omega,
              show 8 * k + (i - 8 * k) = i by omega]
    have hacc'_hi : ∀ i, 8 * (k + 1) ≤ i → i < 64 → acc'.getLsbD i = false := by
      intro i hlo hhi
      rw [unpack_or_byte_acc acc _ k (by omega) hacc_hi i hhi]
      simp [show ¬ (i < 8 * k) by omega, show ¬ (i < 8 * (k + 1)) by omega]
    cases rem' with
    | zero =>
      have hk7 : k = 7 := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s2, SymState.toState_pc, ucSymL0Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28, hs1_x29, hk7]
        have hfalse : BitVec.slt (BitVec.ofNat 64 56 + 8#64) 64#64 = false := rfl
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0x14#64
      have hacc'_eq : acc' = v120.extractLsb' 0 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [hacc'_lo i (by omega), BitVec.getLsbD_extractLsb']; simp [hi]
      refine ⟨s2, Steps.of_eq (hstLbu.trans hstPost) rfl rfl, hs2_pc,
        by simpa [hk7] using hs2_x5, by simpa [hacc'_eq] using hs2_x6, hr_step, hs2_mem⟩
    | succ rem'' =>
      have hlt64 : 8 * (k + 1) < 64 := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 5) := by
        simp only [s2, SymState.toState_pc, ucSymL0Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28, hs1_x29]
        have hadd : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
          rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [hadd, show (64#64 : Word) = BitVec.ofNat 64 64 by rfl, bv_ofNat_slt (by omega) (by decide)]
        simp only [hlt64, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) (0xfffffffffffffffc#64)
      obtain ⟨t, hstTail, htpc, htx5, htx6, hrtail, htmem⟩ :=
        ih (k + 1) acc' s2 (by omega) (by omega) hacc'_hi hacc'_lo
          (fun j hj => by unfold MachineState.getByte; rw [hs2_mem]; exact hbytes j hj)
          hs2_pc hs2_x5 hs2_x6 hs2_x28 hs2_x29
      exact ⟨t, Steps.of_eq ((hstLbu.trans hstPost).trans hstTail)
        (by simp [ucSymL0Post.res]; omega) (by simp [ucSymL0Post.res]; omega),
        htpc, htx5, htx6, hr_step.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hs2_mem a)⟩

set_option maxRecDepth 16000 in
private theorem unpackCtrs_loop1 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackCtrsCode)
    (hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) ucBlkL1Post)
    (v120 : BitVec 120) :
    ∀ (rem : Nat) (k : Nat) (acc : Word) (s : MachineState),
      1 ≤ rem → k + rem = 7 →
      (∀ i, 8 * k ≤ i → i < 64 → acc.getLsbD i = false) →
      (∀ i < 8 * k, acc.getLsbD i = v120.getLsbD (64 + i)) →
      (∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8) →
      s.pc = base + BitVec.ofNat 64 (4 * 14) →
      s.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8 + k) →
      s.getReg .x7 = acc →
      s.getReg .x28 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x29 = 56#64 →
      ∃ t : MachineState,
        Steps image s (6 * rem) (6 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 20) ∧
        t.getReg .x7 = (v120.extractLsb' 64 56).zeroExtend 64 ∧
        RegsPreserved [.x5, .x7, .x28, .x30] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hlbu_code : unpackCtrsCode[14]? = some 0x0002cf03#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro k acc s _ hkr hacc_hi hacc_lo hbytes hpc hx5 hx7 hx28 hx29
    have hflbu : fetch image s = some (.base (.LBU .x30 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 _ hlbu_code s hpc, decode_lbu_x30_x5_0]
    have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8 + k) := by
      rw [hx5]; simp [signExtend12]
    have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_CTR]; omega)]
        simp [LAYOUT_SIG, OFF_CTR, MEMORY_BYTES]; omega) (by omega)
    have hstLbu := Steps.of_lbu hflbu hv
    set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstPost := symRun_reloc ucSymL1Post ucIndepL1Post hsubPost s1 hs1_pc trivial
    set s2 := ucSymL1Post.res.st.toState s1
      (ucSymL1Post.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8 + k) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x5 _ (by decide), hx5]
    have hs1_x7 : s1.getReg .x7 = acc := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x7 _ (by decide), hx7]
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (8 * k) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x28 _ (by decide), hx28]
    have hs1_x29 : s1.getReg .x29 = 56#64 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x30 .x29 _ (by decide), hx29]
    have hs1_x30 : s1.getReg .x30 = (v120.extractLsb' (8 * (8 + k)) 8).zeroExtend 64 := by
      dsimp only [s1]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
          show LAYOUT_SIG + OFF_CTR + 8 + k = LAYOUT_SIG + OFF_CTR + (8 + k) by omega, hbytes (8 + k) (by omega)]
    set acc' := acc ||| ((v120.extractLsb' (8 * (8 + k)) 8).zeroExtend 64 <<< (8 * k))
    have hs2_x5 : s2.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8 + (k + 1)) := by
      simp only [s2, SymState.toState_getReg, ucSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x5]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs2_x7 : s2.getReg .x7 = acc' := by
      simp only [s2, SymState.toState_getReg, ucSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x7, hs1_x30, hs1_x28]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [s2, SymState.toState_getReg, ucSymL1Post.res, RegFile.get, E.eval, BinOp.eval, hs1_x28]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs2_x29 : s2.getReg .x29 = 56#64 := by
      rw [SymState.regsPreserved ucPresL1Post s1 _ .x29 (by decide), hs1_x29]
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil ucMemNilL1Post s1 _ a]
      dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hr_step : RegsPreserved [.x5, .x7, .x28, .x30] s s2 :=
      ((setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)).trans
        (SymState.regsPreserved ucPresL1Post s1 _) (fun _ h => h) (fun _ h => h)
    have hacc'_lo : ∀ i < 8 * (k + 1), acc'.getLsbD i = v120.getLsbD (64 + i) := by
      intro i hi
      rw [unpack_or_byte_acc acc _ k (by omega) hacc_hi i (by omega)]
      by_cases h1 : i < 8 * k
      · simp [h1, hacc_lo i h1]
      · simp [h1, hi, BitVec.getLsbD_extractLsb', show i - 8 * k < 8 by omega,
              show 8 * (8 + k) + (i - 8 * k) = 64 + i by omega]
    have hacc'_hi : ∀ i, 8 * (k + 1) ≤ i → i < 64 → acc'.getLsbD i = false := by
      intro i hlo hhi
      rw [unpack_or_byte_acc acc _ k (by omega) hacc_hi i hhi]
      simp [show ¬ (i < 8 * k) by omega, show ¬ (i < 8 * (k + 1)) by omega]
    cases rem' with
    | zero =>
      have hk6 : k = 6 := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [s2, SymState.toState_pc, ucSymL1Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28, hs1_x29, hk6]
        have hfalse : BitVec.slt (BitVec.ofNat 64 48 + 8#64) 56#64 = false := rfl
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x14#64
      have hacc'_eq : acc' = (v120.extractLsb' 64 56).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        by_cases h56 : i < 56
        · simp [h56, hacc'_lo i (by omega)]
        · simp [h56, hacc'_hi i (by omega) hi]
      refine ⟨s2, Steps.of_eq (hstLbu.trans hstPost) rfl rfl, hs2_pc,
        by simpa [hacc'_eq] using hs2_x7, hr_step, hs2_mem⟩
    | succ rem'' =>
      have hlt56 : 8 * (k + 1) < 56 := by omega
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s2, SymState.toState_pc, ucSymL1Post.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x28, hs1_x29]
        have hadd : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
          rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [hadd, show (56#64 : Word) = BitVec.ofNat 64 56 by rfl, bv_ofNat_slt (by omega) (by decide)]
        simp only [hlt56, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (0xfffffffffffffffc#64)
      obtain ⟨t, hstTail, htpc, htx7, hrtail, htmem⟩ :=
        ih (k + 1) acc' s2 (by omega) (by omega) hacc'_hi hacc'_lo
          (fun j hj => by unfold MachineState.getByte; rw [hs2_mem]; exact hbytes j hj)
          hs2_pc hs2_x5 hs2_x7 hs2_x28 hs2_x29
      exact ⟨t, Steps.of_eq ((hstLbu.trans hstPost).trans hstTail)
        (by simp [ucSymL1Post.res]; omega) (by simp [ucSymL1Post.res]; omega),
        htpc, htx7, hr_step.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hs2_mem a)⟩

set_option maxRecDepth 16000 in
theorem unpackCtrs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base unpackCtrsCode)
    (v120 : BitVec 120)
    (s : MachineState) (hpc : s.pc = base)
    (hbytes : ∀ j < 15, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) = v120.extractLsb' (8 * j) 8) :
    ∃ t : MachineState,
      Steps image s 119 119 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved unpackCtrsClob s t ∧
      t.getMem ADDR_CTRS = (v120.extractLsb' 2 26).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 8#64) = (v120.extractLsb' 28 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 16#64) = (v120.extractLsb' 51 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 24#64) = (v120.extractLsb' 74 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 32#64) = (v120.extractLsb' 97 23).zeroExtend 64 ∧
      MemEqOutside unpackCtrsMem s t := by
  have hret_code : unpackCtrsCode[40]? = some 0x00008067#32 := rfl
  have hsubInit0 : CodeAt image base ucBlkInit0 := by simpa [ucBlkInit0] using CodeAt.sub hcode 0 5 (by decide)
  have hsubL0Post : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) ucBlkL0Post := CodeAt.sub hcode 6 5 (by decide)
  have hsubInit1 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) ucBlkInit1 := CodeAt.sub hcode 11 3 (by decide)
  have hsubL1Post : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) ucBlkL1Post := CodeAt.sub hcode 15 5 (by decide)
  have hsubStore : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) ucBlkStore := CodeAt.sub hcode 20 20 (by decide)
  have hstInit0 := symRun_reloc ucSymInit0 ucIndepInit0 hsubInit0 s hpc trivial
  set s1 := ucSymInit0.res.st.toState s (ucSymInit0.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    simp only [s1, SymState.toState_pc, ucSymInit0.res, E.eval]; exact bv_reloc_pc0 base 0x14#64
  have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 0) := by
    simp [s1, ucSymInit0.res, RegFile.get, E.eval, LAYOUT_SIG, OFF_CTR]
  have hs1_x6 : s1.getReg .x6 = 0#64 := by simp [s1, ucSymInit0.res, RegFile.get, E.eval]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (8 * 0) := by simp [s1, ucSymInit0.res, RegFile.get, E.eval]
  have hs1_x29 : s1.getReg .x29 = 64#64 := by simp [s1, ucSymInit0.res, RegFile.get, E.eval]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ucMemNilInit0 s _
  obtain ⟨s2, hstL0, hs2_pc, hs2_x5, hs2_x6, hrL0, hmL0⟩ :=
    unpackCtrs_loop0 hcode hsubL0Post v120 8 0 0#64 s1 (by decide) rfl
      (fun _ _ _ => by simp) (fun _ h => by omega)
      (fun j hj => by unfold MachineState.getByte; rw [hs1_mem]; exact hbytes j hj)
      hs1_pc hs1_x5 hs1_x6 hs1_x28 hs1_x29
  have hstInit1 := symRun_reloc ucSymInit1 ucIndepInit1 hsubInit1 s2 hs2_pc trivial
  set s3 := ucSymInit1.res.st.toState s2 (ucSymInit1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [s3, SymState.toState_pc, ucSymInit1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
  have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + 8 + 0) := by
    rw [SymState.regsPreserved ucPresInit1 s2 _ .x5 (by decide), hs2_x5]
  have hs3_x6 : s3.getReg .x6 = v120.extractLsb' 0 64 := by
    rw [SymState.regsPreserved ucPresInit1 s2 _ .x6 (by decide), hs2_x6]
  have hs3_x7 : s3.getReg .x7 = 0#64 := by simp [s3, ucSymInit1.res, RegFile.get, E.eval]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (8 * 0) := by simp [s3, ucSymInit1.res, RegFile.get, E.eval]
  have hs3_x29 : s3.getReg .x29 = 56#64 := by simp [s3, ucSymInit1.res, RegFile.get, E.eval]
  have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ucMemNilInit1 s2 _ a).trans ((hmL0 a).trans (hs1_mem a))
  obtain ⟨s4, hstL1, hs4_pc, hs4_x7, hrL1, hmL1⟩ :=
    unpackCtrs_loop1 hcode hsubL1Post v120 7 0 0#64 s3 (by decide) rfl
      (fun _ _ _ => by simp) (fun _ h => by omega)
      (fun j hj => by unfold MachineState.getByte; rw [hs3_mem]; exact hbytes j hj)
      hs3_pc hs3_x5 hs3_x7 hs3_x28 hs3_x29
  have hs4_x6 : s4.getReg .x6 = v120.extractLsb' 0 64 := by
    rw [hrL1 .x6 (by decide), hs3_x6]
  have hs4_mem : ∀ a, s4.getMem a = s.getMem a := fun a => (hmL1 a).trans (hs3_mem a)
  have hoblStore : ucSymStore.res.obligs s4 := by
    simp [Result.obligs, ucSymStore.res, Oblig.all]
  have hstStore := symRun_reloc ucSymStore ucIndepStore hsubStore s4 hs4_pc hoblStore
  set s5 := ucSymStore.res.st.toState s4 (ucSymStore.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [s5, SymState.toState_pc, ucSymStore.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x50#64
  have hstRet := Steps.of_ret hcode 40 hret_code s5 hs5_pc
  set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
  have hregs_s5 : RegsPreserved unpackCtrsClob s s5 :=
    ((((SymState.regsPreserved ucPresInit0 s _).trans hrL0 (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved ucPresInit1 s2 _) (fun _ h => h) (by decide)).trans
      hrL1 (fun _ h => h) (by decide)).trans (SymState.regsPreserved ucPresStore s4 _) (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq (((((hstInit0.trans hstL0).trans hstInit1).trans hstL1).trans hstStore).trans hstRet) rfl rfl,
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
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h26 : i < 26
    · simp [h26, show 38 + i < 64 by omega, show 36 ≤ 38 + i by omega, show 38 + i - 36 = 2 + i by omega,
            show 2 + i < 64 by omega]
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
    · simp [h23, show 41 + i < 64 by omega, show 13 ≤ 41 + i by omega, show 41 + i - 13 = 28 + i by omega,
            show 28 + i < 64 by omega]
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
    have hL : ((v120.extractLsb' 0 64 >>> 51) ||| ((((v120.extractLsb' 64 56).zeroExtend 64 <<< 54) >>> 54) <<< 13)).getLsbD i =
        ((v120.extractLsb' 51 23).zeroExtend 64).getLsbD i := by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        hi, decide_true, Bool.true_and]
      by_cases h13 : i < 13
      · simp [h13, show i < 23 by omega, show ¬ (13 ≤ i) by omega, show 51 + i < 64 by omega]
      · by_cases h23 : i < 23
        · have h1 : ¬ (51 + i < 64) := by omega
          have h2 : i - 13 < 64 := by omega
          have h3 : 54 + (i - 13) < 64 := by omega
          have h4 : i - 13 + 54 < 64 := by omega
          have h5 : ¬ (54 + (i - 13) < 54) := by omega
          have h6 : ¬ (i - 13 + 54 < 54) := by omega
          have h7 : 54 + (i - 13) - 54 = i - 13 := by omega
          have h8 : i - 13 + 54 - 54 = i - 13 := by omega
          have h9 : i - 13 < 56 := by omega
          have h10 : 64 + (i - 13) = 51 + i := by omega
          have h11 : 51 + i < 120 := by omega
          have h12 : 13 ≤ i := by omega
          simp [h13, h23, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
        · simp [h13, h23, show ¬ (51 + i < 64) by omega, show ¬ (54 + (i - 13) < 64) by omega,
                show ¬ (i - 13 + 54 < 64) by omega]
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
    by_cases h24 : i < 23
    · simp [h24, show 41 + i < 64 by omega, show 31 ≤ 41 + i by omega,
            show 41 + i - 31 = 10 + i by omega, show 10 + i < 56 by omega,
            show 64 + (10 + i) = 74 + i by omega]
    · simp [h24, show ¬ (41 + i < 64) by omega]
  · -- ctrHt[3] = bits [96..120) = (hi56 <<< 8) >>> 40
    rw [show t.getMem (ADDR_CTRS + 32#64) = s5.getMem (ADDR_CTRS + 32#64) from MachineState.getMem_setPC]
    simp only [s5, SymState.toState_getMem, ucSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_CTRS, hs4_x7]
    simp only [show (0x1350#64 : Word) + 32#64 = 0x1370#64 from rfl, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h24 : i < 23
    · simp [h24, show 41 + i < 64 by omega, show 8 ≤ 41 + i by omega,
            show 41 + i - 8 = 33 + i by omega, show 33 + i < 56 by omega, show 33 + i < 64 by omega,
            show 64 + (33 + i) = 97 + i by omega]
    · simp [h24, show ¬ (41 + i < 64) by omega]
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
