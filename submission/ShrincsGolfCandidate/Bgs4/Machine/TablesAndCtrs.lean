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
    SECTION 1: `init_tables` (`179` insns, shared between `sign` and `verify`)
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
def initTablesClob : List Reg := [.x5, .x6]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

private def itBlkCcapBase : List (BitVec 32) := (initTablesCode.drop 0).take 2
private def itBlkL0 : List (BitVec 32) := (initTablesCode.drop 16).take 42
private def itBlkL1 : List (BitVec 32) := (initTablesCode.drop 58).take 42
private def itBlkL2 : List (BitVec 32) := (initTablesCode.drop 100).take 42
private def itBlkL3 : List (BitVec 32) := (initTablesCode.drop 142).take 36

set_option maxRecDepth 8000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block itSymL0 := symRun {} itBlkL0 0x1000#64 64
set_option maxRecDepth 16000 in
shrincs_block itSymL1 := symRun {} itBlkL1 0x1000#64 64
set_option maxRecDepth 16000 in
shrincs_block itSymL2 := symRun {} itBlkL2 0x1000#64 64
set_option maxRecDepth 16000 in
shrincs_block itSymL3 := symRun {} itBlkL3 0x1000#64 64

private theorem itIndepCcapBase : allPcIndep itBlkCcapBase = true := rfl
set_option maxRecDepth 8000 in
private theorem itIndepL0 : allPcIndep itBlkL0 = true := rfl
set_option maxRecDepth 8000 in
private theorem itIndepL1 : allPcIndep itBlkL1 = true := rfl
set_option maxRecDepth 8000 in
private theorem itIndepL2 : allPcIndep itBlkL2 = true := rfl
set_option maxRecDepth 8000 in
private theorem itIndepL3 : allPcIndep itBlkL3 = true := rfl

private theorem itPresCcapBase : regFilePreserved initTablesClob itSymCcapBase.res.st.regs = true := rfl
private theorem itMemNilCcapBase : itSymCcapBase.res.st.mem = [] := rfl
private theorem itPresL0 : regFilePreserved initTablesClob itSymL0.res.st.regs = true := rfl
private theorem itPresL1 : regFilePreserved initTablesClob itSymL1.res.st.regs = true := rfl
private theorem itPresL2 : regFilePreserved initTablesClob itSymL2.res.st.regs = true := rfl
private theorem itPresL3 : regFilePreserved initTablesClob itSymL3.res.st.regs = true := rfl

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

/-- Helper for one HT-params block (`itSymL0..L3`). -/
private theorem initTables_ht_layer_mem {st : SymState} {l : Nat} (hl : l < 4)
    (hres_mem : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72] : List Nat),
      ∃ v : Word, (∀ s : MachineState,
        memEval s st.mem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) = v) ∧
      v = BitVec.ofNat 64 (match k with
        | 0 => htHeight l | 8 => htL l | 16 => htW l | 24 => htV l
        | 32 => htL0 l | 40 => htL1 l | 48 => htW l ^ htL0 l | 56 => htW l ^ htL1 l
        | 64 => htMaxCtr l | _ => htSigBase l))
    (s : MachineState) (pc : Word) :
    let t := st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (htL0 l) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (htL1 l) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW l ^ htL0 l) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW l ^ htL1 l) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (htSigBase l) := by
  have hk := fun k (h : k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72] : List Nat)) => hres_mem k h
  obtain ⟨v0, hv0, he0⟩ := hk 0 (by simp)
  obtain ⟨v8, hv8, he8⟩ := hk 8 (by simp)
  obtain ⟨v16, hv16, he16⟩ := hk 16 (by simp)
  obtain ⟨v24, hv24, he24⟩ := hk 24 (by simp)
  obtain ⟨v32, hv32, he32⟩ := hk 32 (by simp)
  obtain ⟨v40, hv40, he40⟩ := hk 40 (by simp)
  obtain ⟨v48, hv48, he48⟩ := hk 48 (by simp)
  obtain ⟨v56, hv56, he56⟩ := hk 56 (by simp)
  obtain ⟨v64, hv64, he64⟩ := hk 64 (by simp)
  obtain ⟨v72, hv72, he72⟩ := hk 72 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [SymState.toState_getMem] using (hv0 s).trans he0
  · simpa [SymState.toState_getMem] using (hv8 s).trans he8
  · simpa [SymState.toState_getMem] using (hv16 s).trans he16
  · simpa [SymState.toState_getMem] using (hv24 s).trans he24
  · simpa [SymState.toState_getMem] using (hv32 s).trans he32
  · simpa [SymState.toState_getMem] using (hv40 s).trans he40
  · simpa [SymState.toState_getMem] using (hv48 s).trans he48
  · simpa [SymState.toState_getMem] using (hv56 s).trans he56
  · simpa [SymState.toState_getMem] using (hv64 s).trans he64
  · simpa [SymState.toState_getMem] using (hv72 s).trans he72

private theorem itOblL0 (s : MachineState) : itSymL0.res.obligs s := by
  simp [Result.obligs, itSymL0.res, Oblig.all]
private theorem itOblL1 (s : MachineState) : itSymL1.res.obligs s := by
  simp [Result.obligs, itSymL1.res, Oblig.all]
private theorem itOblL2 (s : MachineState) : itSymL2.res.obligs s := by
  simp [Result.obligs, itSymL2.res, Oblig.all]
private theorem itOblL3 (s : MachineState) : itSymL3.res.obligs s := by
  simp [Result.obligs, itSymL3.res, Oblig.all]

private theorem itOutL0 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c00, 0x2c80)] s (itSymL0.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c00, 0x2c80) (by simp)
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c00 ≤ c.toNat → c.toNat < 0x2c80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c00#64 (by decide) (by decide), hne 0x2c08#64 (by decide) (by decide),
    hne 0x2c10#64 (by decide) (by decide), hne 0x2c18#64 (by decide) (by decide),
    hne 0x2c20#64 (by decide) (by decide), hne 0x2c28#64 (by decide) (by decide),
    hne 0x2c30#64 (by decide) (by decide), hne 0x2c38#64 (by decide) (by decide),
    hne 0x2c40#64 (by decide) (by decide), hne 0x2c48#64 (by decide) (by decide)]

private theorem itOutL1 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c80, 0x2d00)] s (itSymL1.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c80, 0x2d00) (by simp)
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c80 ≤ c.toNat → c.toNat < 0x2d00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c80#64 (by decide) (by decide), hne 0x2c88#64 (by decide) (by decide),
    hne 0x2c90#64 (by decide) (by decide), hne 0x2c98#64 (by decide) (by decide),
    hne 0x2ca0#64 (by decide) (by decide), hne 0x2ca8#64 (by decide) (by decide),
    hne 0x2cb0#64 (by decide) (by decide), hne 0x2cb8#64 (by decide) (by decide),
    hne 0x2cc0#64 (by decide) (by decide), hne 0x2cc8#64 (by decide) (by decide)]

private theorem itOutL2 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2d00, 0x2d80)] s (itSymL2.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d00, 0x2d80) (by simp)
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2d00 ≤ c.toNat → c.toNat < 0x2d80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d00#64 (by decide) (by decide), hne 0x2d08#64 (by decide) (by decide),
    hne 0x2d10#64 (by decide) (by decide), hne 0x2d18#64 (by decide) (by decide),
    hne 0x2d20#64 (by decide) (by decide), hne 0x2d28#64 (by decide) (by decide),
    hne 0x2d30#64 (by decide) (by decide), hne 0x2d38#64 (by decide) (by decide),
    hne 0x2d40#64 (by decide) (by decide), hne 0x2d48#64 (by decide) (by decide)]

private theorem itOutL3 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2d80, 0x2e00)] s (itSymL3.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d80, 0x2e00) (by simp)
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2d80 ≤ c.toNat → c.toNat < 0x2e00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d80#64 (by decide) (by decide), hne 0x2d88#64 (by decide) (by decide),
    hne 0x2d90#64 (by decide) (by decide), hne 0x2d98#64 (by decide) (by decide),
    hne 0x2da0#64 (by decide) (by decide), hne 0x2da8#64 (by decide) (by decide),
    hne 0x2db0#64 (by decide) (by decide), hne 0x2db8#64 (by decide) (by decide),
    hne 0x2dc0#64 (by decide) (by decide), hne 0x2dc8#64 (by decide) (by decide)]

private theorem itValsL0 (s : MachineState) (pc : Word) :
    let t := itSymL0.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0)
    t.getMem b = BitVec.ofNat 64 (htHeight 0) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 0) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 0) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 0) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (htL0 0) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (htL1 0) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW 0 ^ htL0 0) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW 0 ^ htL1 0) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 0) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (htSigBase 0) := by
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htL0, htL1, htMaxCtr, htSigBase, htCtrBits]

private theorem itValsL1 (s : MachineState) (pc : Word) :
    let t := itSymL1.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1)
    t.getMem b = BitVec.ofNat 64 (htHeight 1) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 1) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 1) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 1) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (htL0 1) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (htL1 1) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW 1 ^ htL0 1) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW 1 ^ htL1 1) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 1) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (htSigBase 1) := by
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htL0, htL1, htMaxCtr, htSigBase, htCtrBits]

private theorem itValsL2 (s : MachineState) (pc : Word) :
    let t := itSymL2.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2)
    t.getMem b = BitVec.ofNat 64 (htHeight 2) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 2) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 2) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 2) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (htL0 2) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (htL1 2) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW 2 ^ htL0 2) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW 2 ^ htL1 2) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 2) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (htSigBase 2) := by
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htL0, htL1, htMaxCtr, htSigBase, htCtrBits]

private theorem itValsL3 (s : MachineState) (pc : Word) :
    let t := itSymL3.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3)
    t.getMem b = BitVec.ofNat 64 (htHeight 3) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 3) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 3) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 3) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (htL0 3) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (htL1 3) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW 3 ^ htL0 3) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW 3 ^ htL1 3) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 3) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (htSigBase 3) := by
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htL0, htL1, htMaxCtr, htSigBase, htCtrBits]

set_option maxRecDepth 8000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 179 179 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) itBlkL0 := CodeAt.sub hcode 16 42 (by decide)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 58)) itBlkL1 := CodeAt.sub hcode 58 42 (by decide)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 100)) itBlkL2 := CodeAt.sub hcode 100 42 (by decide)
  have hsubL3 : CodeAt image (base + BitVec.ofNat 64 (4 * 142)) itBlkL3 := CodeAt.sub hcode 142 36 (by decide)
  have hret_code : initTablesCode[178]? = some 0x00008067#32 := rfl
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
  -- Steps 8..11: write HT_PARAMS[0..3]
  have hstL0 := symRun_reloc itSymL0 itIndepL0 hsubL0 s7 hs7_pc (itOblL0 s7)
  set s8 := itSymL0.res.st.toState s7 (itSymL0.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 58) := by
    simp only [s8, SymState.toState_pc, itSymL0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xa8#64
  have hstL1 := symRun_reloc itSymL1 itIndepL1 hsubL1 s8 hs8_pc (itOblL1 s8)
  set s9 := itSymL1.res.st.toState s8 (itSymL1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 58) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 100) := by
    simp only [s9, SymState.toState_pc, itSymL1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 58)) 0xa8#64
  have hstL2 := symRun_reloc itSymL2 itIndepL2 hsubL2 s9 hs9_pc (itOblL2 s9)
  set s10 := itSymL2.res.st.toState s9 (itSymL2.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 100) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 142) := by
    simp only [s10, SymState.toState_pc, itSymL2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 100)) 0xa8#64
  have hstL3 := symRun_reloc itSymL3 itIndepL3 hsubL3 s10 hs10_pc (itOblL3 s10)
  set s11 := itSymL3.res.st.toState s10 (itSymL3.res.pc.eval s10 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 178) := by
    simp only [s11, SymState.toState_pc, itSymL3.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 142)) 0x90#64
  have hstRet := Steps.of_ret hcode 178 hret_code s11 hs11_pc
  set t := s11.setPC (s11.getReg .x1 &&& ~~~1#64)
  -- Compose steps, registers, memory frames
  have hsteps_all : Steps image s 179 179 t :=
    Steps.of_eq ((((((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstL0).trans hstL1).trans hstL2).trans hstL3).trans hstRet) rfl rfl
  have hregs_s11 : RegsPreserved initTablesClob s s11 :=
    ((((((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      hr7 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL0 s7 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL1 s8 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL2 s9 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL3 s10 _) (fun _ h => h) (fun _ h => h)
  have hm_lift_ccap : ∀ {u v : MachineState}, MemEqOutside [(0x1320, 0x1328)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x1320, 0x1328) (by simp [initTablesMem]))
  have hm_lift_ht : ∀ {u v : MachineState}, MemEqOutside [(0x2c00, 0x2e00)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x2c00, 0x2e00) (by simp [initTablesMem]))
  have hm_s7_s11 : MemEqOutside [(0x2c00, 0x2e00)] s7 s11 :=
    fun a ha => by
      have h1 := ha (0x2c00, 0x2e00) (by simp)
      rw [itOutL3 s10 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL2 s9 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL1 s8 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL0 s7 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)]
  have hm_all : MemEqOutside initTablesMem s t :=
    ((((((((hm0.trans (hm_lift_ccap hm1)).trans (hm_lift_ccap hm2)).trans (hm_lift_ccap hm3)).trans
      (hm_lift_ccap hm4)).trans (hm_lift_ccap hm5)).trans (hm_lift_ccap hm6)).trans
      (hm_lift_ccap hm7)).trans (hm_lift_ht hm_s7_s11)).trans (setPC_memEqOutside initTablesMem s11 _)
  refine ⟨t, hsteps_all, ?_, ?_, ?_,
    hregs_s11.trans (setPC_regsPreserved [] s11 _) (fun _ h => h) (by simp), hm_all⟩
  · change s11.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s11 .x1 (by decide)]
  · intro j hj
    have hbyte_eq : t.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s7.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
      unfold MachineState.getByte
      rw [MachineState.getMem_setPC]
      congr 1
      apply hm_s7_s11
      intro r hr; simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbyte_eq]; exact hccap7 j hj
  · intro l hl
    have hpreserve : ∀ (lo hi : Nat) (u v : MachineState), MemEqOutside [(lo, hi)] u v →
        ∀ (a : Word), (a.toNat < lo ∨ hi ≤ a.toNat) → v.getMem a = u.getMem a :=
      fun lo hi u v h a ha => h a (fun r hr => by simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩; exact ha)
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hkeep : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72] : List Nat),
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) =
          s8.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) := by
        intro k hk
        have hklt : k ≤ 72 := by simp at hk; omega
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k).toNat = 0x2c00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s9 s10 (itOutL2 s9 _) _ (by rw [hnat]; omega),
            hpreserve 0x2c80 0x2d00 s8 s9 (itOutL1 s8 _) _ (by rw [hnat]; omega)]
      have hv := itValsL0 s7 (itSymL0.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      refine ⟨by simpa using (hkeep 0 (by simp)).trans hv.1,
              by simpa using (hkeep 8 (by simp)).trans hv.2.1,
              by simpa using (hkeep 16 (by simp)).trans hv.2.2.1,
              by simpa using (hkeep 24 (by simp)).trans hv.2.2.2.1,
              by simpa using (hkeep 32 (by simp)).trans hv.2.2.2.2.1,
              by simpa using (hkeep 40 (by simp)).trans hv.2.2.2.2.2.1,
              by simpa using (hkeep 48 (by simp)).trans hv.2.2.2.2.2.2.1,
              by simpa using (hkeep 56 (by simp)).trans hv.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 64 (by simp)).trans hv.2.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 72 (by simp)).trans hv.2.2.2.2.2.2.2.2.2⟩
    · have hkeep : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72] : List Nat),
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) =
          s9.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) := by
        intro k hk
        have hklt : k ≤ 72 := by simp at hk; omega
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k).toNat = 0x2c80 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s9 s10 (itOutL2 s9 _) _ (by rw [hnat]; omega)]
      have hv := itValsL1 s8 (itSymL1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 58) - 0x1000#64))
      refine ⟨by simpa using (hkeep 0 (by simp)).trans hv.1,
              by simpa using (hkeep 8 (by simp)).trans hv.2.1,
              by simpa using (hkeep 16 (by simp)).trans hv.2.2.1,
              by simpa using (hkeep 24 (by simp)).trans hv.2.2.2.1,
              by simpa using (hkeep 32 (by simp)).trans hv.2.2.2.2.1,
              by simpa using (hkeep 40 (by simp)).trans hv.2.2.2.2.2.1,
              by simpa using (hkeep 48 (by simp)).trans hv.2.2.2.2.2.2.1,
              by simpa using (hkeep 56 (by simp)).trans hv.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 64 (by simp)).trans hv.2.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 72 (by simp)).trans hv.2.2.2.2.2.2.2.2.2⟩
    · have hkeep : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72] : List Nat),
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) =
          s10.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) := by
        intro k hk
        have hklt : k ≤ 72 := by simp at hk; omega
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k).toNat = 0x2d00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega)]
      have hv := itValsL2 s9 (itSymL2.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 100) - 0x1000#64))
      refine ⟨by simpa using (hkeep 0 (by simp)).trans hv.1,
              by simpa using (hkeep 8 (by simp)).trans hv.2.1,
              by simpa using (hkeep 16 (by simp)).trans hv.2.2.1,
              by simpa using (hkeep 24 (by simp)).trans hv.2.2.2.1,
              by simpa using (hkeep 32 (by simp)).trans hv.2.2.2.2.1,
              by simpa using (hkeep 40 (by simp)).trans hv.2.2.2.2.2.1,
              by simpa using (hkeep 48 (by simp)).trans hv.2.2.2.2.2.2.1,
              by simpa using (hkeep 56 (by simp)).trans hv.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 64 (by simp)).trans hv.2.2.2.2.2.2.2.2.1,
              by simpa using (hkeep 72 (by simp)).trans hv.2.2.2.2.2.2.2.2.2⟩
    · have hv := itValsL3 s10 (itSymL3.res.pc.eval s10 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv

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

/-! ### 2.1 `pack_ctrs` (`35` insns, `103` steps, `signImage`) -/

def packCtrsClob : List Reg := [.x5, .x6, .x7, .x28, .x29]

private def pcBlkSetup : List (BitVec 32) := (packCtrsCode.drop 0).take 23
private def pcBlkL0Post : List (BitVec 32) := (packCtrsCode.drop 24).take 4
private def pcBlkMid : List (BitVec 32) := (packCtrsCode.drop 28).take 1
private def pcBlkL1Post : List (BitVec 32) := (packCtrsCode.drop 30).take 4

set_option maxRecDepth 16000 in
shrincs_block pcSymSetup := symRun {} pcBlkSetup 0x1000#64 32
set_option maxRecDepth 16000 in
shrincs_block pcSymL0Post := symRun {} pcBlkL0Post 0x1000#64 8
set_option maxRecDepth 16000 in
shrincs_block pcSymMid := symRun {} pcBlkMid 0x1000#64 4
set_option maxRecDepth 16000 in
shrincs_block pcSymL1Post := symRun {} pcBlkL1Post 0x1000#64 8

set_option maxRecDepth 16000 in
private theorem pcIndepSetup : allPcIndep pcBlkSetup = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepL0Post : allPcIndep pcBlkL0Post = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepMid : allPcIndep pcBlkMid = true := rfl
set_option maxRecDepth 16000 in
private theorem pcIndepL1Post : allPcIndep pcBlkL1Post = true := rfl

private theorem pcPresSetup : regFilePreserved packCtrsClob pcSymSetup.res.st.regs = true := rfl
private theorem pcMemNilSetup : pcSymSetup.res.st.mem = [] := rfl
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
    (hf : cFts < 2 ^ 26) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 24) (h3 : c3 < 2 ^ 24)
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
        (packCtrs120 cFts c0 c1 c2 c3).extractLsb' (8 * j) 8) ∧
      (∀ a : Word, (a.toNat < LAYOUT_SIG + OFF_CTR ∨ LAYOUT_SIG + OFF_CTR + 15 ≤ a.toNat) →
        t.getByte a = s.getByte a) := by
  have hret_code : packCtrsCode[34]? = some 0x00008067#32 := rfl
  have hsubSetup : CodeAt image base pcBlkSetup := by simpa [pcBlkSetup] using CodeAt.sub hcode 0 23 (by decide)
  have hsubL0Post : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) pcBlkL0Post := CodeAt.sub hcode 24 4 (by decide)
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) pcBlkMid := CodeAt.sub hcode 28 1 (by decide)
  have hsubL1Post : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) pcBlkL1Post := CodeAt.sub hcode 30 4 (by decide)
  have hoblSetup : pcSymSetup.res.obligs s := by
    simp [Result.obligs, pcSymSetup.res, Oblig.all]
  have hstSetup := symRun_reloc pcSymSetup pcIndepSetup hsubSetup s hpc hoblSetup
  set s1 := pcSymSetup.res.st.toState s (pcSymSetup.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s1, SymState.toState_pc, pcSymSetup.res, E.eval]; exact bv_reloc_pc0 base 0x5c#64
  have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR) := by
    simp [s1, pcSymSetup.res, RegFile.get, E.eval, LAYOUT_SIG, OFF_CTR]
  have hs1_x6 : s1.getReg .x6 = (packCtrs120 cFts c0 c1 c2 c3).extractLsb' 0 64 := by
    rw [packCtrs120_lo64 cFts c0 c1 c2 c3 hf h0 h1]
    simp only [s1, SymState.toState_getReg, pcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
    simpa [ADDR_CTRS] using congrArg id (by rw [show (0x1350#64 : Word) = ADDR_CTRS from rfl,
      show (0x1358#64 : Word) = ADDR_CTRS + 8#64 from rfl,
      show (0x1360#64 : Word) = ADDR_CTRS + 16#64 from rfl, hmF, hm0, hm1] :
      ((0#64 ||| s.getMem 0x1350#64) ||| (s.getMem 0x1358#64 <<< 26)) ||| (s.getMem 0x1360#64 <<< 49) =
      ((0#64 ||| BitVec.ofNat 64 cFts) ||| (BitVec.ofNat 64 c0 <<< 26)) ||| (BitVec.ofNat 64 c1 <<< 49))
  have hs1_x7 : s1.getReg .x7 = ((packCtrs120 cFts c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 := by
    rw [packCtrs120_hi56 cFts c0 c1 c2 c3 hf h0 h1 h2 h3]
    simp only [s1, SymState.toState_getReg, pcSymSetup.res, RegFile.get, E.eval, BinOp.eval]
    simpa [ADDR_CTRS] using congrArg id (by rw [show (0x1360#64 : Word) = ADDR_CTRS + 16#64 from rfl,
      show (0x1368#64 : Word) = ADDR_CTRS + 24#64 from rfl,
      show (0x1370#64 : Word) = ADDR_CTRS + 32#64 from rfl, hm1, hm2, hm3] :
      ((0#64 ||| (s.getMem 0x1360#64 >>> 15)) ||| (s.getMem 0x1368#64 <<< 8)) ||| (s.getMem 0x1370#64 <<< 32) =
      ((0#64 ||| (BitVec.ofNat 64 c1 >>> 15)) ||| (BitVec.ofNat 64 c2 <<< 8)) ||| (BitVec.ofNat 64 c3 <<< 32))
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 8 := by
    simp [s1, pcSymSetup.res, RegFile.get, E.eval]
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
  have hs3_x7 : s3.getReg .x7 = ((packCtrs120 cFts c0 c1 c2 c3).extractLsb' 64 56).zeroExtend 64 := by
    rw [SymState.regsPreserved pcPresMid s2 _ .x7 (by decide), hrL0 .x7 (by decide), hs1_x7]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 7 := by
    simp [s3, pcSymMid.res, RegFile.get, E.eval]
  obtain ⟨s4, hstL1, hs4_pc, hrL1, hbL1, hbneL1⟩ :=
    packCtrs_loop1 hcode hsubL1Post 7 (LAYOUT_SIG + OFF_CTR + 8) _ s3 (by decide) (by decide)
      (by decide) hs3_pc hs3_x5 hs3_x7 hs3_x28
  have hstRet := Steps.of_ret hcode 34 hret_code s4 hs4_pc
  set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  have hregs_s4 : RegsPreserved packCtrsClob s s4 :=
    (((SymState.regsPreserved pcPresSetup s _).trans hrL0 (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved pcPresMid s2 _) (fun _ h => h) (by decide)).trans hrL1 (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((hstSetup.trans hstL0).trans hstMid).trans hstL1).trans hstRet) rfl rfl,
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
    unfold MachineState.getByte; rw [SymState.memEq_of_nil pcMemNilSetup s _]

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
      t.getMem ADDR_CTRS = (v120.extractLsb' 0 26).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 8#64) = (v120.extractLsb' 26 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 16#64) = (v120.extractLsb' 49 23).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 24#64) = (v120.extractLsb' 72 24).zeroExtend 64 ∧
      t.getMem (ADDR_CTRS + 32#64) = (v120.extractLsb' 96 24).zeroExtend 64 ∧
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
