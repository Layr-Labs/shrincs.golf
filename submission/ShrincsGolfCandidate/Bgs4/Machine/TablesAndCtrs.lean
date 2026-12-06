import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,883 B` `init_tables` (`TablesAndCtrs.lean`)

Port of `TablesAndCtrs.lean` onto the `9L5` (`S = 2,883 B`) images.
`initTables_spec`: `init_tables` (`204` insns, shared between `signImage` and `verifyImage`, `204` steps, `204` cycles)
writes `ADDR_CCAP[0..5] = [5, 6, 7, 6, 5, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`) for the
layers `(h, n, L, w, V) = (9,512,20,65,521), (9,512,20,65,521), (10,1024,22,43,402), (9,418,22,43,402)`:
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 (474·W1) mod 2^64`, `+40 LIMHI = ⌊474·W1 / 2^64⌋` (`34, 34, 23,
23`), `+48 W0 = w^L0`, `+56 W1 = w^L1`, `+64` PR counter radix (`htMaxCtr`), `+72 OB_l = 14 + htOthBase l`
(`59, 78, 97, 118`), `+80 N_l = htN l` (`512, 512, 1024, 418`), `+104 AB_l = 139 + htAuthBase l`
(`143, 152, 161, 171`). The `9L5` select-table frame lemmas (`SelTableAt.*`) live in `Base.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-! ### `init_tables` (`204` insns) -/

/-- `ADDR_CCAP[0..5]` holds `bgsCap j` (`[5, 6, 7, 6, 5, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 6, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds the `12` layer parameters (`+32` is the low
    word of `474·W1`: `BitVec.ofNat 64` truncates). -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase l)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

set_option maxRecDepth 100000 in
private def itBlkCcapBase : List (BitVec 32) := (initTablesCode.drop 0).take 2
set_option maxRecDepth 100000 in
private def itBlkL0 : List (BitVec 32) := (initTablesCode.drop 14).take 48
set_option maxRecDepth 100000 in
private def itBlkL1 : List (BitVec 32) := (initTablesCode.drop 62).take 47
set_option maxRecDepth 100000 in
private def itBlkL2 : List (BitVec 32) := (initTablesCode.drop 109).take 47
set_option maxRecDepth 100000 in
private def itBlkL3 : List (BitVec 32) := (initTablesCode.drop 156).take 47

set_option maxRecDepth 100000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block itSymL0 := symRun {} itBlkL0 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL1 := symRun {} itBlkL1 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL2 := symRun {} itBlkL2 0x1000#64 56
set_option maxRecDepth 100000 in
shrincs_block itSymL3 := symRun {} itBlkL3 0x1000#64 56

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
private theorem itOblL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) :
    itSymL1.res.obligs s := by
  simp only [Result.obligs, itSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOblL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) :
    itSymL2.res.obligs s := by
  simp only [Result.obligs, itSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOblL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) :
    itSymL3.res.obligs s := by
  simp only [Result.obligs, itSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5]
  decide

set_option maxRecDepth 100000 in
private theorem itOutL0 (s : MachineState) (pc : Word) :
    MemEqOutside [(0x2c00, 0x2c80)] s (itSymL0.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c00, 0x2c80) (by simp)
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval]
  have hne : ∀ c : Word, 0x2c00 ≤ c.toNat → c.toNat < 0x2c80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c00#64 (by decide) (by decide), hne 0x2c08#64 (by decide) (by decide), hne 0x2c10#64 (by decide) (by decide), hne 0x2c18#64 (by decide) (by decide), hne 0x2c20#64 (by decide) (by decide), hne 0x2c28#64 (by decide) (by decide), hne 0x2c30#64 (by decide) (by decide), hne 0x2c38#64 (by decide) (by decide), hne 0x2c40#64 (by decide) (by decide), hne 0x2c48#64 (by decide) (by decide), hne 0x2c50#64 (by decide) (by decide), hne 0x2c68#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) (pc : Word) :
    MemEqOutside [(0x2c80, 0x2d00)] s (itSymL1.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2c80, 0x2d00) (by simp)
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2c80 ≤ c.toNat → c.toNat < 0x2d00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2c80#64 (by decide) (by decide), hne 0x2c88#64 (by decide) (by decide), hne 0x2c90#64 (by decide) (by decide), hne 0x2c98#64 (by decide) (by decide), hne 0x2ca0#64 (by decide) (by decide), hne 0x2ca8#64 (by decide) (by decide), hne 0x2cb0#64 (by decide) (by decide), hne 0x2cb8#64 (by decide) (by decide), hne 0x2cc0#64 (by decide) (by decide), hne 0x2cc8#64 (by decide) (by decide), hne 0x2cd0#64 (by decide) (by decide), hne 0x2ce8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) (pc : Word) :
    MemEqOutside [(0x2d00, 0x2d80)] s (itSymL2.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d00, 0x2d80) (by simp)
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2d00 ≤ c.toNat → c.toNat < 0x2d80 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d00#64 (by decide) (by decide), hne 0x2d08#64 (by decide) (by decide), hne 0x2d10#64 (by decide) (by decide), hne 0x2d18#64 (by decide) (by decide), hne 0x2d20#64 (by decide) (by decide), hne 0x2d28#64 (by decide) (by decide), hne 0x2d30#64 (by decide) (by decide), hne 0x2d38#64 (by decide) (by decide), hne 0x2d40#64 (by decide) (by decide), hne 0x2d48#64 (by decide) (by decide), hne 0x2d50#64 (by decide) (by decide), hne 0x2d68#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itOutL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) (pc : Word) :
    MemEqOutside [(0x2d80, 0x2e00)] s (itSymL3.res.st.toState s pc) := by
  intro a ha; have h1 := ha (0x2d80, 0x2e00) (by simp)
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, hx5]
  have hne : ∀ c : Word, 0x2d80 ≤ c.toNat → c.toNat < 0x2e00 → a ≠ c := fun c hlo hhi h => by
    rw [h] at h1; omega
  simp [hne 0x2d80#64 (by decide) (by decide), hne 0x2d88#64 (by decide) (by decide), hne 0x2d90#64 (by decide) (by decide), hne 0x2d98#64 (by decide) (by decide), hne 0x2da0#64 (by decide) (by decide), hne 0x2da8#64 (by decide) (by decide), hne 0x2db0#64 (by decide) (by decide), hne 0x2db8#64 (by decide) (by decide), hne 0x2dc0#64 (by decide) (by decide), hne 0x2dc8#64 (by decide) (by decide), hne 0x2dd0#64 (by decide) (by decide), hne 0x2de8#64 (by decide) (by decide)]

set_option maxRecDepth 100000 in
private theorem itValsL0 (s : MachineState) (pc : Word) :
    let t := itSymL0.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0)
    t.getMem b = BitVec.ofNat 64 (htHeight 0) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 0) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 0) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 0) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 0 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 0) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 0) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 0) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 0) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 0) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 0) := by
  simp only [SymState.toState_getMem, itSymL0.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL1 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c00#64) (pc : Word) :
    let t := itSymL1.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1)
    t.getMem b = BitVec.ofNat 64 (htHeight 1) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 1) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 1) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 1) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 1 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 1) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 1) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 1) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 1) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 1) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 1) := by
  simp only [SymState.toState_getMem, itSymL1.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL2 (s : MachineState) (hx5 : s.getReg .x5 = 0x2c80#64) (pc : Word) :
    let t := itSymL2.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2)
    t.getMem b = BitVec.ofNat 64 (htHeight 2) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 2) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 2) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 2) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 2 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 2) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 2) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 2) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 2) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 2) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 2) := by
  simp only [SymState.toState_getMem, itSymL2.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
private theorem itValsL3 (s : MachineState) (hx5 : s.getReg .x5 = 0x2d00#64) (pc : Word) :
    let t := itSymL3.res.st.toState s pc
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 3)
    t.getMem b = BitVec.ofNat 64 (htHeight 3) ∧
    t.getMem (b + 8#64) = BitVec.ofNat 64 (htL 3) ∧
    t.getMem (b + 16#64) = BitVec.ofNat 64 (htW 3) ∧
    t.getMem (b + 24#64) = BitVec.ofNat 64 (htV 3) ∧
    t.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3) ∧
    t.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 3 / 2 ^ 64) ∧
    t.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 3) ∧
    t.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 3) ∧
    t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr 3) ∧
    t.getMem (b + 72#64) = BitVec.ofNat 64 (14 + htOthBase 3) ∧
    t.getMem (b + 80#64) = BitVec.ofNat 64 (htN 3) ∧
    t.getMem (b + 104#64) = BitVec.ofNat 64 (139 + htAuthBase 3) := by
  simp only [SymState.toState_getMem, itSymL3.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS, hx5]
  simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
    WOTS_HIT_K]

set_option maxRecDepth 100000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 204 204 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by decide)
  have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) itBlkL0 := CodeAt.sub hcode 14 48 (by decide)
  have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) itBlkL1 := CodeAt.sub hcode 62 47 (by decide)
  have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 109)) itBlkL2 := CodeAt.sub hcode 109 47 (by decide)
  have hsubL3 : CodeAt image (base + BitVec.ofNat 64 (4 * 156)) itBlkL3 := CodeAt.sub hcode 156 47 (by decide)
  have hret_code : initTablesCode[203]? = some 0x00008067#32 := rfl
  -- Step 0: load ADDR_CCAP into x5
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..6: write C_CAP[0..5] = [5, 6, 7, 6, 5, 8]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1⟩ := step_ccap_pair hcode 2 5 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2⟩ := step_ccap_pair hcode 4 6 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3⟩ := step_ccap_pair hcode 6 7 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4⟩ := step_ccap_pair hcode 8 6 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5⟩ := step_ccap_pair hcode 10 5 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_pair hcode 12 8 5#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5
  have hccap6 : CCapTableAt s6 := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide), hbne2 _ (by decide)]; exact hb0
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide),
          hbne3 _ (by decide)]; exact hb1
    · rw [hbne6 _ (by decide), hbne5 _ (by decide), hbne4 _ (by decide)]; exact hb2
    · rw [hbne6 _ (by decide), hbne5 _ (by decide)]; exact hb3
    · rw [hbne6 _ (by decide)]; exact hb4
    · exact hb5
  -- Steps 7..10: write HT_PARAMS[0..3]
  have hstL0 := symRun_reloc itSymL0 itIndepL0 hsubL0 s6 hs6_pc (itOblL0 s6)
  set s7 := itSymL0.res.st.toState s6 (itSymL0.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 62) := by
    simp only [s7, SymState.toState_pc, itSymL0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0xc0#64
  have hs7_x5 : s7.getReg .x5 = 0x2c00#64 := by
    simp [s7, itSymL0.res, RegFile.get, E.eval]
  have hstL1 := symRun_reloc itSymL1 itIndepL1 hsubL1 s7 hs7_pc (itOblL1 s7 hs7_x5)
  set s8 := itSymL1.res.st.toState s7 (itSymL1.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 109) := by
    simp only [s8, SymState.toState_pc, itSymL1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 0xbc#64
  have hs8_x5 : s8.getReg .x5 = 0x2c80#64 := by
    simp [s8, itSymL1.res, RegFile.get, E.eval, BinOp.eval, hs7_x5]
  have hstL2 := symRun_reloc itSymL2 itIndepL2 hsubL2 s8 hs8_pc (itOblL2 s8 hs8_x5)
  set s9 := itSymL2.res.st.toState s8 (itSymL2.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 156) := by
    simp only [s9, SymState.toState_pc, itSymL2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 109)) 0xbc#64
  have hs9_x5 : s9.getReg .x5 = 0x2d00#64 := by
    simp [s9, itSymL2.res, RegFile.get, E.eval, BinOp.eval, hs8_x5]
  have hstL3 := symRun_reloc itSymL3 itIndepL3 hsubL3 s9 hs9_pc (itOblL3 s9 hs9_x5)
  set s10 := itSymL3.res.st.toState s9 (itSymL3.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 203) := by
    simp only [s10, SymState.toState_pc, itSymL3.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 156)) 0xbc#64
  have hstRet := Steps.of_ret hcode 203 hret_code s10 hs10_pc
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
  -- Compose steps, registers, memory frames
  have hsteps_all : Steps image s 204 204 t :=
    Steps.of_eq (((((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hstL0).trans hstL1).trans hstL2).trans hstL3).trans hstRet) rfl rfl
  have hregs_s10 : RegsPreserved initTablesClob s s10 :=
    (((((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL0 s6 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL1 s7 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL2 s8 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresL3 s9 _) (fun _ h => h) (fun _ h => h)
  have hm_lift_ccap : ∀ {u v : MachineState}, MemEqOutside [(0x1320, 0x1328)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x1320, 0x1328) (by simp [initTablesMem]))
  have hm_lift_ht : ∀ {u v : MachineState}, MemEqOutside [(0x2c00, 0x2e00)] u v → MemEqOutside initTablesMem u v :=
    fun h a ha => h a (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ha (0x2c00, 0x2e00) (by simp [initTablesMem]))
  have hm_s6_s10 : MemEqOutside [(0x2c00, 0x2e00)] s6 s10 :=
    fun a ha => by
      have h1 := ha (0x2c00, 0x2e00) (by simp)
      rw [itOutL3 s9 hs9_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL2 s8 hs8_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL1 s7 hs7_x5 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega),
          itOutL0 s6 _ a (fun r hr => by simp at hr; rcases hr with ⟨rfl, rfl⟩; omega)]
  have hm_all : MemEqOutside initTablesMem s t :=
    (((((((hm0.trans (hm_lift_ccap hm1)).trans (hm_lift_ccap hm2)).trans (hm_lift_ccap hm3)).trans
      (hm_lift_ccap hm4)).trans (hm_lift_ccap hm5)).trans (hm_lift_ccap hm6)).trans
      (hm_lift_ht hm_s6_s10)).trans (setPC_memEqOutside initTablesMem s10 _)
  refine ⟨t, hsteps_all, ?_, ?_, ?_,
    hregs_s10.trans (setPC_regsPreserved [] s10 _) (fun _ h => h) (by simp), hm_all⟩
  · change s10.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s10 .x1 (by decide)]
  · intro j hj
    have hbyte_eq : t.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
      unfold MachineState.getByte
      rw [MachineState.getMem_setPC]
      congr 1
      apply hm_s6_s10
      intro r hr; simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩
      rw [alignToDword_toNat, BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbyte_eq]; exact hccap6 j hj
  · intro l hl
    have hpreserve : ∀ (lo hi : Nat) (u v : MachineState), MemEqOutside [(lo, hi)] u v →
        ∀ (a : Word), (a.toNat < lo ∨ hi ≤ a.toNat) → v.getMem a = u.getMem a :=
      fun lo hi u v h a ha => h a (fun r hr => by simp only [List.mem_singleton] at hr; rcases hr with ⟨rfl, rfl⟩; exact ha)
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) =
          s7.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 0) + BitVec.ofNat 64 k).toNat = 0x2c00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s8 s9 (itOutL2 s8 hs8_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2c80 0x2d00 s7 s8 (itOutL1 s7 hs7_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL0 s6 (itSymL0.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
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
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) =
          s8.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 1) + BitVec.ofNat 64 k).toNat = 0x2c80 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega),
            hpreserve 0x2d00 0x2d80 s8 s9 (itOutL2 s8 hs8_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL1 s7 hs7_x5 (itSymL1.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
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
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hkeep : ∀ k, k ≤ 104 →
          t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) =
          s9.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k) := by
        intro k hklt
        have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * 2) + BitVec.ofNat 64 k).toNat = 0x2d00 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show t.getMem _ = s10.getMem _ from MachineState.getMem_setPC,
            hpreserve 0x2d80 0x2e00 s9 s10 (itOutL3 s9 hs9_x5 _) _ (by rw [hnat]; omega)]
      have hv := itValsL2 s8 hs8_x5 (itSymL2.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
      obtain ⟨v0, v8, v16, v24, v32, v40, v48, v56, v64, v72, v80, v104⟩ := hv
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
        by simpa using (hkeep 104 (by decide)).trans v104⟩
    · have hv := itValsL3 s9 hs9_x5 (itSymL3.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
      simpa only [t, MachineState.getMem_setPC] using hv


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

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
