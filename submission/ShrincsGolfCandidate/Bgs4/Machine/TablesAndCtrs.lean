import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Wave 9B Tier 1B `init_tables` (`TablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`173` insns, shared between `signImage` and `verifyImage`, `173` steps, `173` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`):
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 N_lo`, `+40 N_hi`, `+48 N_top40 = N_hi >> 8`,
`+56 KH_T = WOTS_HIT_K * htCarryT l`, `+64 htMaxCtr l`, `+72 OB_l = 13 + htOthBase l`,
`+80 N_l = htN l`, `+88 htCarrySqRadix l`, `+96 htCarryMaxQ l`, `+104 AB_l = 141 + htAuthBase l`,
`+112 htCarryT l`, `+120 htCarryRawBits l - 64`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `init_tables` (`173` insns) -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds all `16` layer parameters. -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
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
private def itBlkG0 : List (BitVec 32) := (initTablesCode.drop 15).take 55
set_option maxRecDepth 100000 in
private def itBlkG1 : List (BitVec 32) := (initTablesCode.drop 70).take 55
set_option maxRecDepth 100000 in
private def itBlkUniq : List (BitVec 32) := (initTablesCode.drop 125).take 46

set_option maxRecDepth 100000 in
shrincs_block itSymCcapBase := symRun {} itBlkCcapBase 0x1000#64 8
set_option maxRecDepth 100000 in
shrincs_block itSymG0 := symRun {} itBlkG0 0x1000#64 68
set_option maxRecDepth 100000 in
shrincs_block itSymG1 := symRun {} itBlkG1 0x1000#64 68
set_option maxRecDepth 100000 in
shrincs_block itSymUniq := symRun {} itBlkUniq 0x1000#64 60

set_option maxRecDepth 100000 in
private theorem itIndepCcapBase : allPcIndep itBlkCcapBase = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepG0 : allPcIndep itBlkG0 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepG1 : allPcIndep itBlkG1 = true := rfl
set_option maxRecDepth 100000 in
private theorem itIndepUniq : allPcIndep itBlkUniq = true := rfl

private theorem itPresCcapBase : regFilePreserved initTablesClob itSymCcapBase.res.st.regs = true := rfl
private theorem itMemNilCcapBase : itSymCcapBase.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
private theorem itPresG0 : regFilePreserved initTablesClob itSymG0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresG1 : regFilePreserved initTablesClob itSymG1.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem itPresUniq : regFilePreserved initTablesClob itSymUniq.res.st.regs = true := rfl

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
      MemEqOutside [(0x1320, 0x1328)] s t ∧
      t.getReg .x6 = signExtend12 (BitVec.ofNat 12 val) := by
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
  refine ⟨t, Steps.of_eq (hst1.trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · dsimp only [t]
    rw [MachineState.getReg_setPC]
    exact hs1x6

/-- Helper: step a lone `sb t1, off(t0)` (with `t1 = val` already set) writing byte `val` at `ADDR_CCAP + off`. -/
private theorem step_ccap_sb {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (idx : Nat) (val : Nat) (off : BitVec 12) (wSb : BitVec 32)
    (hwSb : initTablesCode[idx]? = some wSb)
    (hdSb : decodeInstruction wSb = some (.base (.SB .x5 .x6 off)))
    (hval : val < 128) (hoff : off.toNat < 8)
    (s1 : MachineState) (hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * idx))
    (hs1x5 : s1.getReg .x5 = ADDR_CCAP)
    (hs1x6 : s1.getReg .x6 = signExtend12 (BitVec.ofNat 12 val)) :
    ∃ t : MachineState,
      Steps image s1 1 1 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x5 = ADDR_CCAP ∧
      RegsPreserved initTablesClob s1 t ∧
      t.getByte (ADDR_CCAP + signExtend12 off) = BitVec.ofNat 8 val ∧
      (∀ a : Word, a ≠ ADDR_CCAP + signExtend12 off → t.getByte a = s1.getByte a) ∧
      MemEqOutside [(0x1320, 0x1328)] s1 t := by
  have hfSb : fetch image s1 = some (.base (.SB .x5 .x6 off)) := by
    rw [CodeAt.fetch_at hcode idx wSb hwSb s1 hpc1, hdSb]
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
  refine ⟨t, hst2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.pc + 4#64 = _
    rw [hpc1, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · dsimp only [t]
    rw [MachineState.getReg_setPC]
    exact hs1x5
  · exact (setByte_regsPreserved initTablesClob s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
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
  · intro a ha
    have h1 := ha (0x1320, 0x1328) (by simp)
    dsimp only [t]
    rw [MachineState.getMem_setPC, hs1x5]
    rw [getMem_setByte_ne]
    intro heq
    have htn := congrArg BitVec.toNat heq
    rw [alignToDword_toNat, haddr_nat] at htn
    simp at h1; omega



/-- Every memory write in a symbolic block has a constant address inside `[lo, hi)`. -/
private def memWritesIn (lo hi : Nat) (writes : List (Addr × E)) : Bool :=
  writes.all fun (a, _) => match a.base with
    | none => decide (lo ≤ a.off.toNat ∧ a.off.toNat < hi)
    | some _ => false

/-- Every memory write in a symbolic block has a constant address whose `a.off.toNat % 128` is in `offs`. -/
private def memWritesMod128 (offs : List Nat) (writes : List (Addr × E)) : Bool :=
  writes.all fun (a, _) => match a.base with
    | none => offs.any (fun o => decide (a.off.toNat % 128 = o))
    | some _ => false

private theorem memEval_outside_of_memWritesIn {lo hi : Nat} {writes : List (Addr × E)}
    (h : memWritesIn lo hi writes = true) (s : MachineState) (a : Word)
    (hout : a.toNat < lo ∨ hi ≤ a.toNat) :
    memEval s writes a = s.getMem a := by
  induction writes with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨ae, ve⟩
    simp only [memWritesIn, List.all_cons, Bool.and_eq_true] at h
    rcases ae with ⟨base, off⟩
    cases base with
    | none =>
      simp only [decide_eq_true_eq] at h
      have hne : a ≠ off := by intro heq; rw [heq] at hout; omega
      simp [memEval, Addr.eval, hne]
      exact ih h.2
    | some _ => simp at h

private theorem memEval_mod128_ne {offs : List Nat} {writes : List (Addr × E)}
    (h : memWritesMod128 offs writes = true) (s : MachineState) (a : Word)
    (hout : ∀ o ∈ offs, a.toNat % 128 ≠ o) :
    memEval s writes a = s.getMem a := by
  induction writes with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨ae, ve⟩
    simp only [memWritesMod128, List.all_cons, Bool.and_eq_true] at h
    rcases ae with ⟨base, off⟩
    cases base with
    | none =>
      have ⟨o, ho, hmod⟩ : ∃ o ∈ offs, off.toNat % 128 = o := by
        simpa [List.any_eq_true] using h.1
      have hne : a ≠ off := by intro heq; rw [heq] at hout; exact hout o ho hmod
      simp [memEval, Addr.eval, hne]
      exact ih h.2
    | some _ => simp at h

set_option maxRecDepth 100000 in
private theorem itOblG0 (s : MachineState) : itSymG0.res.obligs s := by
  simp [Result.obligs, itSymG0.res, Oblig.all]
set_option maxRecDepth 100000 in
private theorem itOblG1 (s : MachineState) : itSymG1.res.obligs s := by
  simp [Result.obligs, itSymG1.res, Oblig.all]
set_option maxRecDepth 100000 in
private theorem itOblUniq (s : MachineState) : itSymUniq.res.obligs s := by
  simp [Result.obligs, itSymUniq.res, Oblig.all]

set_option maxRecDepth 100000 in
private theorem itInG0 : memWritesIn 0x2c00 0x2d00 itSymG0.res.st.mem = true := rfl
set_option maxRecDepth 100000 in
private theorem itInG1 : memWritesIn 0x2d00 0x2e00 itSymG1.res.st.mem = true := rfl
set_option maxRecDepth 100000 in
private theorem itInUniq : memWritesIn 0x2c00 0x2e00 itSymUniq.res.st.mem = true := rfl
set_option maxRecDepth 100000 in
private theorem itModUniq : memWritesMod128 [0, 64, 72, 80, 104] itSymUniq.res.st.mem = true := rfl

private theorem itOutG0 (s : MachineState) (pc : Word) (a : Word) (h : a.toNat < 0x2c00 ∨ 0x2d00 ≤ a.toNat) :
    (itSymG0.res.st.toState s pc).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]; exact memEval_outside_of_memWritesIn itInG0 s a h
private theorem itOutG1 (s : MachineState) (pc : Word) (a : Word) (h : a.toNat < 0x2d00 ∨ 0x2e00 ≤ a.toNat) :
    (itSymG1.res.st.toState s pc).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]; exact memEval_outside_of_memWritesIn itInG1 s a h
private theorem itOutUniq (s : MachineState) (pc : Word) (a : Word) (h : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) :
    (itSymUniq.res.st.toState s pc).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]; exact memEval_outside_of_memWritesIn itInUniq s a h
private theorem itOutUniqShared (s : MachineState) (pc : Word) (a : Word)
    (h : ∀ o ∈ [0, 64, 72, 80, 104], a.toNat % 128 ≠ o) :
    (itSymUniq.res.st.toState s pc).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]; exact memEval_mod128_ne itModUniq s a h

/-- Constant-value evaluation of the `11` group-shared fields of `HT_PARAMS[l]`. -/
private def GroupSharedAt (s : MachineState) (l : Nat) : Prop :=
  let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
  s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
  s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
  s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
  s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
  s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
  s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
  s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
  s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
  s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
  s.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
  s.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64)

private def UniqueAt (s : MachineState) (l : Nat) : Prop :=
  let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
  s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
  s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
  s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
  s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
  s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l)

set_option maxRecDepth 100000 in
private theorem itValsG0 (s : MachineState) (pc : Word) :
    GroupSharedAt (itSymG0.res.st.toState s pc) 0 ∧
    GroupSharedAt (itSymG0.res.st.toState s pc) 1 := by
  simp only [GroupSharedAt, SymState.toState_getMem, itSymG0.res, memEval, Addr.eval, E.eval, BinOp.eval,
    ADDR_HT_PARAMS]
  simp [htL, htW, htV, N_HTX, N_HTX_0, WOTS_HIT_K, htCarryT, htCarrySqRadix, htCarryMaxQ, htCarryRawBits]

set_option maxRecDepth 100000 in
private theorem itValsG1 (s : MachineState) (pc : Word) :
    GroupSharedAt (itSymG1.res.st.toState s pc) 2 ∧
    GroupSharedAt (itSymG1.res.st.toState s pc) 3 := by
  simp only [GroupSharedAt, SymState.toState_getMem, itSymG1.res, memEval, Addr.eval, E.eval, BinOp.eval,
    ADDR_HT_PARAMS]
  simp [htL, htW, htV, N_HTX, N_HTX_2, N_HTX_3, WOTS_HIT_K, htCarryT, htCarrySqRadix, htCarryMaxQ, htCarryRawBits]

set_option maxRecDepth 100000 in
private theorem itValsUniq (s : MachineState) (pc : Word) :
    UniqueAt (itSymUniq.res.st.toState s pc) 0 ∧
    UniqueAt (itSymUniq.res.st.toState s pc) 1 ∧
    UniqueAt (itSymUniq.res.st.toState s pc) 2 ∧
    UniqueAt (itSymUniq.res.st.toState s pc) 3 := by
  simp only [UniqueAt, SymState.toState_getMem, itSymUniq.res, memEval, Addr.eval, E.eval, BinOp.eval,
    ADDR_HT_PARAMS]
  simp [htHeight, htMaxCtr, htRadix, htOthBase, htN, htAuthBase]

private theorem groupShared_preserve {s t : MachineState} {l : Nat} (hl : l < 4)
    (h : GroupSharedAt s l)
    (heq : ∀ k ∈ [8, 16, 24, 32, 40, 48, 56, 88, 96, 112, 120],
      t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k)) :
    GroupSharedAt t l := by
  obtain ⟨h8, h16, h24, h32, h40, h48, h56, h88, h96, h112, h120⟩ := h
  exact ⟨(heq 8 (by decide)).trans h8, (heq 16 (by decide)).trans h16, (heq 24 (by decide)).trans h24,
    (heq 32 (by decide)).trans h32, (heq 40 (by decide)).trans h40, (heq 48 (by decide)).trans h48,
    (heq 56 (by decide)).trans h56, (heq 88 (by decide)).trans h88, (heq 96 (by decide)).trans h96,
    (heq 112 (by decide)).trans h112, (heq 120 (by decide)).trans h120⟩

private theorem ht_addr_nat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_HT_PARAMS.toNat = 0x2c00 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 100000 in
/-- **`init_tables` specification** (shared between `sign` and `verify`):
    `173` steps / `173` cycles, fills `CCapTableAt` and `HtParamsTableAt`, clobbers `t0..t2`, touches only
    `initTablesMem`. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 172 172 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hlen : initTablesCode.length = 172 := rfl
  have hsubBase : CodeAt image base itBlkCcapBase := by
    simpa [itBlkCcapBase] using CodeAt.sub hcode 0 2 (by omega)
  have hsubG0 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) itBlkG0 := by
    simpa [itBlkG0] using CodeAt.sub hcode 15 55 (by omega)
  have hsubG1 : CodeAt image (base + BitVec.ofNat 64 (4 * 70)) itBlkG1 := by
    simpa [itBlkG1] using CodeAt.sub hcode 70 55 (by omega)
  have hsubUniq : CodeAt image (base + BitVec.ofNat 64 (4 * 125)) itBlkUniq := by
    simpa [itBlkUniq] using CodeAt.sub hcode 125 46 (by omega)
  have hret_code : initTablesCode[171]? = some 0x00008067#32 := rfl
  -- Step 0: li_addr t0, 0x1320
  have hstBase := symRun_reloc itSymCcapBase itIndepCcapBase hsubBase s hpc trivial
  set s0 := itSymCcapBase.res.st.toState s (itSymCcapBase.res.pc.eval s + (base - 0x1000#64))
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [s0, SymState.toState_pc, itSymCcapBase.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hs0_x5 : s0.getReg .x5 = ADDR_CCAP := by
    simp [s0, itSymCcapBase.res, RegFile.get, E.eval, ADDR_CCAP]
  have hr0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved itPresCcapBase s _
  have hm0 : MemEqOutside initTablesMem s s0 := fun a _ => SymState.memEq_of_nil itMemNilCcapBase s _ a
  -- Steps 1..7: write C_CAP[0..6] = [3, 4, 5, 6, 7, 7, 8]
  obtain ⟨s1, hst1, hs1_pc, hs1_x5, hr1, hb0, hbne1, hm1, hs1_x6⟩ := step_ccap_pair hcode 2 3 0#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s0 hs0_pc hs0_x5
  obtain ⟨s2, hst2, hs2_pc, hs2_x5, hr2, hb1, hbne2, hm2, hs2_x6⟩ := step_ccap_pair hcode 4 4 1#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s1 hs1_pc hs1_x5
  obtain ⟨s3, hst3, hs3_pc, hs3_x5, hr3, hb2, hbne3, hm3, hs3_x6⟩ := step_ccap_pair hcode 6 5 2#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s2 hs2_pc hs2_x5
  obtain ⟨s4, hst4, hs4_pc, hs4_x5, hr4, hb3, hbne4, hm4, hs4_x6⟩ := step_ccap_pair hcode 8 6 3#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s3 hs3_pc hs3_x5
  obtain ⟨s5, hst5, hs5_pc, hs5_x5, hr5, hb4, hbne5, hm5, hs5_x6⟩ := step_ccap_pair hcode 10 7 4#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s4 hs4_pc hs4_x5
  obtain ⟨s6, hst6, hs6_pc, hs6_x5, hr6, hb5, hbne6, hm6⟩ := step_ccap_sb hcode 12 7 5#12 _ rfl rfl (by decide) (by decide) s5 hs5_pc hs5_x5 hs5_x6
  obtain ⟨s7, hst7, hs7_pc, hs7_x5, hr7, hb6, hbne7, hm7, hs7_x6⟩ := step_ccap_pair hcode 13 8 6#12 _ _ rfl rfl rfl rfl (by decide) (by decide) s6 hs6_pc hs6_x5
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
  -- Steps 8..10: G0 (L0/L1 shared), G1 (L2/L3 shared), Uniq (L0..L3 unique)
  have hstG0 := symRun_reloc itSymG0 itIndepG0 hsubG0 s7 hs7_pc (itOblG0 s7)
  set s8 := itSymG0.res.st.toState s7 (itSymG0.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 70) := by
    simp only [s8, SymState.toState_pc, itSymG0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0xdc#64
  have hstG1 := symRun_reloc itSymG1 itIndepG1 hsubG1 s8 hs8_pc (itOblG1 s8)
  set s9 := itSymG1.res.st.toState s8 (itSymG1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 125) := by
    simp only [s9, SymState.toState_pc, itSymG1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 70)) 0xdc#64
  have hstUniq := symRun_reloc itSymUniq itIndepUniq hsubUniq s9 hs9_pc (itOblUniq s9)
  set s10 := itSymUniq.res.st.toState s9 (itSymUniq.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 171) := by
    simp only [s10, SymState.toState_pc, itSymUniq.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 125)) 0xb8#64
  have hstRet := Steps.of_ret hcode 171 hret_code s10 hs10_pc
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
  have hsteps_all : Steps image s 172 172 t :=
    Steps.of_eq (((((((((((hstBase.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstG0).trans hstG1).trans hstUniq).trans hstRet) rfl rfl
  have hregs_s10 : RegsPreserved initTablesClob s s10 :=
    (((((((((hr0.trans hr1 (fun _ h => h) (fun _ h => h)).trans hr2 (fun _ h => h) (fun _ h => h)).trans
      hr3 (fun _ h => h) (fun _ h => h)).trans hr4 (fun _ h => h) (fun _ h => h)).trans
      hr5 (fun _ h => h) (fun _ h => h)).trans hr6 (fun _ h => h) (fun _ h => h)).trans
      hr7 (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresG0 s7 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresG1 s8 _) (fun _ h => h) (fun _ h => h)).trans
      (SymState.regsPreserved itPresUniq s9 _) (fun _ h => h) (fun _ h => h)
  have hm_ccap : ∀ a : Word, (a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat) → s7.getMem a = s.getMem a := by
    intro a ha
    have hha : ∀ r ∈ [(0x1320, 0x1328)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by simp [ha]
    rw [hm7 a hha, hm6 a hha, hm5 a hha, hm4 a hha, hm3 a hha, hm2 a hha, hm1 a hha]
    exact SymState.memEq_of_nil itMemNilCcapBase s _ a
  have hmem_all : MemEqOutside initTablesMem s t := by
    intro a ha
    have h1 : a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat := ha (0x1320, 0x1328) (by simp [initTablesMem])
    have h2 : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    have hG0 : a.toNat < 0x2c00 ∨ 0x2d00 ≤ a.toNat := by omega
    have hG1 : a.toNat < 0x2d00 ∨ 0x2e00 ≤ a.toNat := by omega
    dsimp only [t]
    rw [MachineState.getMem_setPC, itOutUniq s9 _ a h2, itOutG1 s8 _ a hG1, itOutG0 s7 _ a hG0, hm_ccap a h1]
  have hccap_t : CCapTableAt t := by
    intro j hj
    have haddr : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      rw [BitVec.toNat_add, show ADDR_CCAP.toNat = 0x1320 by decide, BitVec.toNat_ofNat]; omega
    have hal : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
      rw [alignToDword_toNat, haddr]; omega
    rw [← hccap7 j hj]
    unfold MachineState.getByte
    dsimp only [t]
    rw [MachineState.getMem_setPC, itOutUniq s9 _ _ (by rw [hal]; omega),
      itOutG1 s8 _ _ (by rw [hal]; omega), itOutG0 s7 _ _ (by rw [hal]; omega)]
  have hht_t : HtParamsTableAt t := by
    obtain ⟨g0, g1⟩ := itValsG0 s7 (itSymG0.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    obtain ⟨g2, g3⟩ := itValsG1 s8 (itSymG1.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
    obtain ⟨u0, u1, u2, u3⟩ := itValsUniq s9 (itSymUniq.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
    have hmod_ne : ∀ l < 4, ∀ k ∈ [8, 16, 24, 32, 40, 48, 56, 88, 96, 112, 120],
        ∀ o ∈ [0, 64, 72, 80, 104], (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat % 128 ≠ o := by
      intro l hl k hk o ho
      have hk128 : k < 128 := by simp at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      rw [ht_addr_nat l k hl hk128]
      simp at hk ho
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases ho with rfl|rfl|rfl|rfl|rfl <;> omega
    have hg0t : GroupSharedAt t 0 := groupShared_preserve (by omega) g0 fun k hk => by
      have hk128 : k < 128 := by simp at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      dsimp only [t]
      rw [MachineState.getMem_setPC, itOutUniqShared s9 _ _ (hmod_ne 0 (by omega) k hk),
        itOutG1 s8 _ _ (by rw [ht_addr_nat 0 k (by omega) hk128]; omega)]
    have hg1t : GroupSharedAt t 1 := groupShared_preserve (by omega) g1 fun k hk => by
      have hk128 : k < 128 := by simp at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      dsimp only [t]
      rw [MachineState.getMem_setPC, itOutUniqShared s9 _ _ (hmod_ne 1 (by omega) k hk),
        itOutG1 s8 _ _ (by rw [ht_addr_nat 1 k (by omega) hk128]; omega)]
    have hg2t : GroupSharedAt t 2 := groupShared_preserve (by omega) g2 fun k hk => by
      dsimp only [t]
      rw [MachineState.getMem_setPC, itOutUniqShared s9 _ _ (hmod_ne 2 (by omega) k hk)]
    have hg3t : GroupSharedAt t 3 := groupShared_preserve (by omega) g3 fun k hk => by
      dsimp only [t]
      rw [MachineState.getMem_setPC, itOutUniqShared s9 _ _ (hmod_ne 3 (by omega) k hk)]
    have combine : ∀ l, GroupSharedAt t l → UniqueAt s10 l →
        let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
        t.getMem b = BitVec.ofNat 64 (htHeight l) ∧
        t.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
        t.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
        t.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
        t.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
        t.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
        t.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
        t.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
        t.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
        t.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
        t.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
        t.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
        t.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
        t.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
        t.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
        t.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
      intro l hg hu
      obtain ⟨h8, h16, h24, h32, h40, h48, h56, h88, h96, h112, h120⟩ := hg
      obtain ⟨h0, h64, h72, h80, h104⟩ := hu
      exact ⟨by simpa [t] using h0, h8, h16, h24, h32, h40, h48, h56,
        by simpa [t] using h64, by simpa [t] using h72, by simpa [t] using h80,
        h88, h96, by simpa [t] using h104, h112, h120⟩
    intro l hl
    have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl4 with rfl | rfl | rfl | rfl
    · exact combine 0 hg0t u0
    · exact combine 1 hg1t u1
    · exact combine 2 hg2t u2
    · exact combine 3 hg3t u3
  refine ⟨t, hsteps_all, ?_, hccap_t, hht_t, ?_, hmem_all⟩
  · change s10.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s10 .x1 (by decide)]
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs_s10 r hr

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
