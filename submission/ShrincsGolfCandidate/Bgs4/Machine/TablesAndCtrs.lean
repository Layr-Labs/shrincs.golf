import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,899 B` `init_tables` (`TablesAndCtrs.lean`)

EXT-7 port of the Wave D `TablesAndCtrs.lean` onto the `2,899 B` images.
`initTables_spec`: `init_tables` (`209` insns, shared between `signImage` and `verifyImage`, `209` steps, `221` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`) for the
layers `(h, n, L, w, V) = (9,512,20,65,524), (9,512,20,65,524), (10,1024,22,43,402), (9,416,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (489·W1) mod 2^64` (`mul`), `+40 LIMHI = ⌊489·W1 / 2^64⌋` (`35, 35, 24,
24`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 13 + htOthBase l`
(`61, 80, 99, 120`), `+80 N_l = htN l` (`512, 512, 1024, 416`), `+104 AB_l = 141 + htAuthBase l`
(`144, 153, 162, 172`). The D180 select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`209` insns) -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `489·W1`: `BitVec.ofNat 64` truncates). -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 l * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 l * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarryT0 l) ∧
    s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryT1 l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
    s.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

set_option maxRecDepth 100000 in
private def itBlkCcapBase : List (BitVec 32) := (initTablesCode.drop 0).take 2
set_option maxRecDepth 100000 in
private def itBlkL0 : List (BitVec 32) := (initTablesCode.drop 16).take 57
set_option maxRecDepth 100000 in
private def itBlkL1 : List (BitVec 32) := (initTablesCode.drop 73).take 57
set_option maxRecDepth 100000 in
private def itBlkL2 : List (BitVec 32) := (initTablesCode.drop 130).take 57
set_option maxRecDepth 100000 in
private def itBlkL3 : List (BitVec 32) := (initTablesCode.drop 187).take 57

set_option maxRecDepth 100000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block itSymL0 := symRun {} itBlkL0 0x1000#64 68
set_option maxRecDepth 100000 in
shrincs_block itSymL1 := symRun {} itBlkL1 0x1000#64 68
set_option maxRecDepth 100000 in
shrincs_block itSymL2 := symRun {} itBlkL2 0x1000#64 68
set_option maxRecDepth 100000 in
shrincs_block itSymL3 := symRun {} itBlkL3 0x1000#64 68

set_option maxRecDepth 100000 in
private theorem itIndepCcapBase : allPcIndep itBlkCcapBase = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL0 : allPcIndep itBlkL0 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL1 : allPcIndep itBlkL1 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL2 : allPcIndep itBlkL2 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepL3 : allPcIndep itBlkL3 = true := rfl

private theorem itPresCcapBase : regFilePreserved initTablesClob itSymCcapBase.res.st.regs = true := rfl
private theorem itMemNilCcapBase : itSymCcapBase.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem itPresL0 : regFilePreserved initTablesClob itSymL0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresL1 : regFilePreserved initTablesClob itSymL1.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresL2 : regFilePreserved initTablesClob itSymL2.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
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


set_option maxRecDepth 100000 in
private theorem itOblL0 (s : MachineState) : itSymL0.res.obligs s := by
  simp [Result.obligs, itSymL0.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOblL1 (s : MachineState) : itSymL1.res.obligs s := by
  simp [Result.obligs, itSymL1.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOblL2 (s : MachineState) : itSymL2.res.obligs s := by
  simp [Result.obligs, itSymL2.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOblL3 (s : MachineState) : itSymL3.res.obligs s := by
  simp [Result.obligs, itSymL3.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itOutL0 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c00, 0x2c80)] s (itSymL0.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c00, 0x2c80) (by simp)
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c00 ≤ c.toNat → c.toNat < 0x2c80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c00#64 (by decide) (by decide), hne 0x2c08#64 (by decide) (by decide), hne 0x2c10#64 (by decide) (by decide), hne 0x2c18#64 (by decide) (by decide), hne 0x2c20#64 (by decide) (by decide), hne 0x2c28#64 (by decide) (by decide), hne 0x2c30#64 (by decide) (by decide), hne 0x2c38#64 (by decide) (by decide), hne 0x2c40#64 (by decide) (by decide), hne 0x2c48#64 (by decide) (by decide), hne 0x2c50#64 (by decide) (by decide), hne 0x2c58#64 (by decide) (by decide), hne 0x2c60#64 (by decide) (by decide), hne 0x2c68#64 (by decide) (by decide), hne 0x2c70#64 (by decide) (by decide), hne 0x2c78#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL1 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c80, 0x2d00)] s (itSymL1.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c80, 0x2d00) (by simp)
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c80 ≤ c.toNat → c.toNat < 0x2d00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c80#64 (by decide) (by decide), hne 0x2c88#64 (by decide) (by decide), hne 0x2c90#64 (by decide) (by decide), hne 0x2c98#64 (by decide) (by decide), hne 0x2ca0#64 (by decide) (by decide), hne 0x2ca8#64 (by decide) (by decide), hne 0x2cb0#64 (by decide) (by decide), hne 0x2cb8#64 (by decide) (by decide), hne 0x2cc0#64 (by decide) (by decide), hne 0x2cc8#64 (by decide) (by decide), hne 0x2cd0#64 (by decide) (by decide), hne 0x2cd8#64 (by decide) (by decide), hne 0x2ce0#64 (by decide) (by decide), hne 0x2ce8#64 (by decide) (by decide), hne 0x2cf0#64 (by decide) (by decide), hne 0x2cf8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL2 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2d00, 0x2d80)] s (itSymL2.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d00, 0x2d80) (by simp)
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2d00 ≤ c.toNat → c.toNat < 0x2d80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d00#64 (by decide) (by decide), hne 0x2d08#64 (by decide) (by decide), hne 0x2d10#64 (by decide) (by decide), hne 0x2d18#64 (by decide) (by decide), hne 0x2d20#64 (by decide) (by decide), hne 0x2d28#64 (by decide) (by decide), hne 0x2d30#64 (by decide) (by decide), hne 0x2d38#64 (by decide) (by decide), hne 0x2d40#64 (by decide) (by decide), hne 0x2d48#64 (by decide) (by decide), hne 0x2d50#64 (by decide) (by decide), hne 0x2d58#64 (by decide) (by decide), hne 0x2d60#64 (by decide) (by decide), hne 0x2d68#64 (by decide) (by decide), hne 0x2d70#64 (by decide) (by decide), hne 0x2d78#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL3 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2d80, 0x2e00)] s (itSymL3.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d80, 0x2e00) (by simp)
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2d80 ≤ c.toNat → c.toNat < 0x2e00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d80#64 (by decide) (by decide), hne 0x2d88#64 (by decide) (by decide), hne 0x2d90#64 (by decide) (by decide), hne 0x2d98#64 (by decide) (by decide), hne 0x2da0#64 (by decide) (by decide), hne 0x2da8#64 (by decide) (by decide), hne 0x2db0#64 (by decide) (by decide), hne 0x2db8#64 (by decide) (by decide), hne 0x2dc0#64 (by decide) (by decide), hne 0x2dc8#64 (by decide) (by decide), hne 0x2dd0#64 (by decide) (by decide), hne 0x2dd8#64 (by decide) (by decide), hne 0x2de0#64 (by decide) (by decide), hne 0x2de8#64 (by decide) (by decide), hne 0x2df0#64 (by decide) (by decide), hne 0x2df8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itValsL0 (s : MachineState) (pc : Word) :
    let t := itSymL0.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0)
    t.getMem b = BitVec.ofNat 64 (htHeight 0) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 0) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 0) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 0) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 0 * htW1 0) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 0 * htW1 0 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 0) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 0) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 0) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 0) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 0) ∧
    t.getMem (b + 88#64) = BitVec.ofNat 64 (htCarryT0 0) ∧
    t.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryT1 0) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 0) ∧
    t.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT 0) ∧
    t.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits 0 - 64) := by
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]
  decide

set_option maxRecDepth 100000 in
private theorem itValsL1 (s : MachineState) (pc : Word) :
    let t := itSymL1.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1)
    t.getMem b = BitVec.ofNat 64 (htHeight 1) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 1) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 1) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 1) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 1 * htW1 1) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 1 * htW1 1 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 1) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 1) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 1) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 1) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 1) ∧
    t.getMem (b + 88#64) = BitVec.ofNat 64 (htCarryT0 1) ∧
    t.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryT1 1) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 1) ∧
    t.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT 1) ∧
    t.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits 1 - 64) := by
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]
  decide

set_option maxRecDepth 100000 in
private theorem itValsL2 (s : MachineState) (pc : Word) :
    let t := itSymL2.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2)
    t.getMem b = BitVec.ofNat 64 (htHeight 2) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 2) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 2) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 2) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 2 * htW1 2) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 2 * htW1 2 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 2) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 2) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 2) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 2) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 2) ∧
    t.getMem (b + 88#64) = BitVec.ofNat 64 (htCarryT0 2) ∧
    t.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryT1 2) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 2) ∧
    t.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT 2) ∧
    t.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits 2 - 64) := by
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]
  decide

set_option maxRecDepth 100000 in
private theorem itValsL3 (s : MachineState) (pc : Word) :
    let t := itSymL3.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3)
    t.getMem b = BitVec.ofNat 64 (htHeight 3) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 3) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 3) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 3) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 3 * htW1 3) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT1 3 * htW1 3 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 3) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 3) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 3) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase 3) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 3) ∧
    t.getMem (b + 88#64) = BitVec.ofNat 64 (htCarryT0 3) ∧
    t.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryT1 3) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase 3) ∧
    t.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT 3) ∧
    t.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits 3 - 64) := by
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]
  decide

set_option maxRecDepth 100000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 245 269 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) itBlkL0 := CodeAt.sub hcode 16 57 (by decide)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) itBlkL1 := CodeAt.sub hcode 73 57 (by decide)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 130)) itBlkL2 := CodeAt.sub hcode 130 57 (by decide)
  have hsubL3 : CodeAt image (base + BitVec.ofNat 64 (4 * 187)) itBlkL3 := CodeAt.sub hcode 187 57 (by decide)
  have hret_code : initTablesCode[244]? = some 0x00008067#32 := rfl
  -- Step 0: load ADDR_CCAP into x5
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..7: write C_CAP[0..6] = [3, 4, 5, 6, 7, 7, 8]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1⟩ := step_ccap_pair hcode 2 3 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2⟩ := step_ccap_pair hcode 4 4 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3⟩ := step_ccap_pair hcode 6 5 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4⟩ := step_ccap_pair hcode 8 6 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5⟩ := step_ccap_pair hcode 10 7 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_pair hcode 12 7 5#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5
  obtain ⟨s7, hst7, hs7_pc, hs7_x5, hr7, hb6, hbne7, hm7⟩ := step_ccap_pair hcode 14 8 6#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s6 hs6_pc hs6_x5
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
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 73) := by
    simp only [s8, SymState.toState_pc, itSymL0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xe4#64
  have hstL1 := symRun_reloc itSymL1 itIndepL1 hsubL1 s8 hs8_pc (itOblL1 s8)
  set s9 := itSymL1.res.st.toState s8 (itSymL1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 130) := by
    simp only [s9, SymState.toState_pc, itSymL1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 73)) 0xe4#64
  have hstL2 := symRun_reloc itSymL2 itIndepL2 hsubL2 s9 hs9_pc (itOblL2 s9)
  set s10 := itSymL2.res.st.toState s9 (itSymL2.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 130) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 187) := by
    simp only [s10, SymState.toState_pc, itSymL2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 130)) 0xe4#64
  have hstL3 := symRun_reloc itSymL3 itIndepL3 hsubL3 s10 hs10_pc (itOblL3 s10)
  set s11 := itSymL3.res.st.toState s10 (itSymL3.res.pc.eval s10 + (base + BitVec.ofNat 64 (4 * 187) - 0x1000#64))
  have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 244) := by
    simp only [s11, SymState.toState_pc, itSymL3.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 187)) 0xe4#64
  have hstRet := Steps.of_ret hcode 244 hret_code s11 hs11_pc
  set t := s11.setPC (s11.getReg .x1 &&& ~~~1#64)
  -- Compose steps, registers, memory frames
  have hsteps_all : Steps image s 245 269 t :=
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
    · have hkeep : ∀ k, k ≤ 120 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) =
          s8.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k).toNat = 0x2c00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s9 s10 (itOutL2 s9 _) _ (by rw [hnat]; omega),
            hpreserve 0x2c80 0x2d00 s8 s9 (itOutL1 s8 _) _ (by rw [hnat]; omega)]
      have hv := itValsL0 s7 (itSymL0.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v88, v96, v104, v112, v120⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 88 (by decide)).trans v88,
        by simpa using (hkeep 96 (by decide)).trans v96,
        by simpa using (hkeep 104 (by decide)).trans v104,
        by simpa using (hkeep 112 (by decide)).trans v112,
        by simpa using (hkeep 120 (by decide)).trans v120⟩
    · have hkeep : ∀ k, k ≤ 120 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) =
          s9.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k).toNat = 0x2c80 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s9 s10 (itOutL2 s9 _) _ (by rw [hnat]; omega)]
      have hv := itValsL1 s8 (itSymL1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v88, v96, v104, v112, v120⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 88 (by decide)).trans v88,
        by simpa using (hkeep 96 (by decide)).trans v96,
        by simpa using (hkeep 104 (by decide)).trans v104,
        by simpa using (hkeep 112 (by decide)).trans v112,
        by simpa using (hkeep 120 (by decide)).trans v120⟩
    · have hkeep : ∀ k, k ≤ 120 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) =
          s10.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k).toNat = 0x2d00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s11.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s10 s11 (itOutL3 s10 _) _ (by rw [hnat]; omega)]
      have hv := itValsL2 s9 (itSymL2.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 130) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v88, v96, v104, v112, v120⟩ := hv
      exact ⟨by simpa using (hkeep 0 (by decide)).trans v0,
        by simpa using (hkeep 8 (by decide)).trans v8,
        by simpa using (hkeep 16 (by decide)).trans v16,
        by simpa using (hkeep 24 (by decide)).trans v24,
        by simpa using (hkeep 32 (by decide)).trans v32,
        by simpa using (hkeep 40 (by decide)).trans v40,
        by simpa using (hkeep 48 (by decide)).trans v48,
        by simpa using (hkeep 56 (by decide)).trans v56,
        by simpa using (hkeep 64 (by decide)).trans v64,
        by simpa using (hkeep 72 (by decide)).trans v72,
        by simpa using (hkeep 80 (by decide)).trans v80,
        by simpa using (hkeep 88 (by decide)).trans v88,
        by simpa using (hkeep 96 (by decide)).trans v96,
        by simpa using (hkeep 104 (by decide)).trans v104,
        by simpa using (hkeep 112 (by decide)).trans v112,
        by simpa using (hkeep 120 (by decide)).trans v120⟩
    · have hv := itValsL3 s10 (itSymL3.res.pc.eval s10 + (base + BitVec.ofNat 64 (4 * 187) - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv


/-! ### Compact straight-line table initialization -/

private def compactInitBody : List (BitVec 32) := compactInitTablesCode.take 156

set_option maxRecDepth 100000 in
shrincs_block compactInitBlock := symRun {} compactInitBody 0x1000#64 157

private theorem compactInitCapsWord (s : MachineState) (pc : Word) :
    (compactInitBlock.res.st.toState s pc).getMem ADDR_CCAP = 0x0008070706050403#64 := by
  change BinOp.eval (.st .w 4) (BinOp.eval (.st .w 0) (s.getMem ADDR_CCAP) 0x06050403#64)
    0x00080707#64 = _
  simp only [BinOp.eval, StoreKind.merge, replaceWord32]
  change (((s.getMem ADDR_CCAP &&& 0xffffffff00000000#64) ||| 0x06050403#64) &&&
    0x00000000ffffffff#64) ||| 0x0008070700000000#64 = _
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (0xffffffff00000000#64 &&& 0x00000000ffffffff#64) = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or] <;> rfl

private theorem compactInitCaps (s : MachineState) (pc : Word) :
    CCapTableAt (compactInitBlock.res.st.toState s pc) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, compactInitCapsWord]
  interval_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem compactInitParams (s : MachineState) (pc : Word) :
    HtParamsTableAt (compactInitBlock.res.st.toState s pc) := by
  intro l hl
  interval_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def compactInitKey (a : Addr) : Bool :=
  a.base.isNone &&
    (decide (0x1320 ≤ a.off.toNat ∧ a.off.toNat < 0x1328) ||
     decide (0x2c00 ≤ a.off.toNat ∧ a.off.toNat < 0x2e00))

private theorem compactInitKeys : (compactInitBlock.res.st.mem.all fun kv => compactInitKey kv.1) = true := by
  decide

private theorem compactInitFrame (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (compactInitBlock.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha he
  have hk := List.all_eq_true.mp compactInitKeys kv hkv
  simp only [compactInitKey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    decide_eq_true_eq] at hk
  have he' : a.toNat = kv.1.off.toNat := by
    simpa [Addr.eval, hk.1] using congrArg BitVec.toNat he
  rcases hk.2 with h | h
  · have := ha (0x1320, 0x1328) (by simp [initTablesMem])
    omega
  · have := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    omega

set_option maxRecDepth 100000 in
theorem compactInitTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactInitTablesCode) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 157 169 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have body : CodeAt image base compactInitBody := by
    simpa [compactInitBody] using CodeAt.sub hcode 0 156 (by decide)
  have run := symRun_reloc compactInitBlock rfl body s hpc trivial
  set u := compactInitBlock.res.st.toState s (compactInitBlock.res.pc.eval s + (base - 0x1000#64))
  have upc : u.pc = base + BitVec.ofNat 64 (4 * 156) := by
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 156))
  have ret := Steps.of_ret hcode 156 rfl u upc
  have regs : RegsPreserved initTablesClob s u := SymState.regsPreserved (st := compactInitBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (run.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (compactInitFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _)⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact compactInitCaps s t.pc
  · exact compactInitParams s t.pc



/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))


/-! ### Verifier parameter table initialization -/

private def verifyFillStop : Word := AutoLayout.VR_PC_init_tables + 156#64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
shrincs_block verifyFillBlock := pathRun {} verifyImage verifyFillStop 154
  AutoLayout.VR_PC_init_tables SymState.init

private theorem verifyFillCapsWord (s : MachineState) (pc : Word) :
    (verifyFillBlock.res.st.toState s pc).getMem ADDR_CCAP = 0x0008070706050403#64 := by
  change BinOp.eval (.st .w 4) (BinOp.eval (.st .w 0) (s.getMem ADDR_CCAP) 0x06050403#64)
    0x00080707#64 = _
  simp only [BinOp.eval, StoreKind.merge, replaceWord32]
  change (((s.getMem ADDR_CCAP &&& 0xffffffff00000000#64) ||| 0x06050403#64) &&&
    0x00000000ffffffff#64) ||| 0x0008070700000000#64 = _
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (0xffffffff00000000#64 &&& 0x00000000ffffffff#64) = 0#64 from rfl,
    BitVec.and_zero, BitVec.zero_or] <;> rfl

private theorem verifyFillCaps (s : MachineState) (pc : Word) :
    CCapTableAt (verifyFillBlock.res.st.toState s pc) := by
  intro j hj
  have aligned : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
    interval_cases j <;> decide
  unfold MachineState.getByte
  rw [aligned, verifyFillCapsWord]
  interval_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem verifyFillParams (s : MachineState) (pc : Word) :
    HtParamsTableAt (verifyFillBlock.res.st.toState s pc) := by
  intro l hl
  interval_cases l <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def verifyFillKey (a : Addr) : Bool :=
  a.base.isNone &&
    (decide (0x1320 ≤ a.off.toNat ∧ a.off.toNat < 0x1328) ||
     decide (0x2c00 ≤ a.off.toNat ∧ a.off.toNat < 0x2e00))

private theorem verifyFillKeys : (verifyFillBlock.res.st.mem.all fun kv => verifyFillKey kv.1) = true := by
  decide

private theorem verifyFillFrame (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (verifyFillBlock.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha he
  have hk := List.all_eq_true.mp verifyFillKeys kv hkv
  simp only [verifyFillKey, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    decide_eq_true_eq] at hk
  have he' : a.toNat = kv.1.off.toNat := by
    simpa [Addr.eval, hk.1] using congrArg BitVec.toNat he
  rcases hk.2 with h | h
  · have := ha (0x1320, 0x1328) (by simp [initTablesMem])
    omega
  · have := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    omega

set_option maxRecDepth 100000 in
/-- The verifier computes the two pairs of WOTS parameters and writes four table rows. -/
theorem verifyInitTables_spec
    (hcode : CodeAt verifyImage AutoLayout.VR_PC_init_tables verifyInitTablesCode)
    (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_init_tables) :
    ∃ t : MachineState,
      Steps verifyImage s 153 210 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside initTablesMem s t := by
  have raw := (pathRun_sound {} verifyImage verifyFillStop s 154 AutoLayout.VR_PC_init_tables
    SymState.init verifyFillBlock.res verifyFillBlock (by simp [verifyFillBlock.res])).1
  rw [← hpc, SymState.init_toState] at raw
  set u := verifyFillBlock.res.toState s
  have upc : u.pc = AutoLayout.VR_PC_init_tables + BitVec.ofNat 64 (4 * 39) := rfl
  have ret := Steps.of_ret hcode 39 rfl u upc
  have regs : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x22, .x28, .x29, .x30, .x31] s u :=
    SymState.regsPreserved (st := verifyFillBlock.res.st) rfl s _
  set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (raw.trans ret) rfl rfl, ?_, ?_, ?_,
    regs.trans (setPC_regsPreserved [] u _) (fun _ h => h) (by simp),
    (verifyFillFrame s u.pc).trans (setPC_memEqOutside initTablesMem u _)⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · exact verifyFillCaps s t.pc
  · exact verifyFillParams s t.pc

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
