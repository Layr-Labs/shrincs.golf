import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerRead

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false

shrincs_block copyInitSym := symRun {} (block 152 1) 0x1000#64 2
shrincs_block copyAdvanceSym := symRun {} (block 166 2) 0x1000#64 3
shrincs_block copyZeroSym := symRun {} (block 169 3) 0x1000#64 4

def nextCopyPC (level : Nat) : Word := if level < 9 then PC 153 else PC 169

theorem copy_init {image : Image} (lay : Layout image) (s : MachineState) (hpc : s.pc = PC 152) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = PC 153 ∧ t.getReg .x23 = 0#64 ∧
      RegsPreserved [.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs := symRun_reloc copyInitSym (show allPcIndep (block 152 1) = true from rfl)
    (lay.slice 152 1 (by decide)) s hpc trivial
  refine ⟨_,hs,?_,rfl,SymState.regsPreserved (show regFilePreserved [.x23] copyInitSym.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil rfl s _⟩
  change 0x1004#64 + (PC 152-0x1000#64) = PC 153; decide

theorem copy_advance {image : Image} (lay : Layout image) (level : Nat) (hl : level < 9)
    (s : MachineState) (hpc : s.pc = PC 166) (h23 : s.getReg .x23 = BitVec.ofNat 64 level) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = nextCopyPC (level+1) ∧
      t.getReg .x23 = BitVec.ofNat 64 (level+1) ∧
      RegsPreserved [.x5,.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs : Steps image s 2 2 _ := symRun_reloc copyAdvanceSym
    (show allPcIndep (block 166 2) = true from rfl) (lay.slice 166 2 (by decide)) s hpc trivial
  let u := copyAdvanceSym.res.st.toState s (copyAdvanceSym.res.pc.eval s + (PC 166-0x1000#64))
  have hup : u.pc = PC 168 := by change 0x1008#64 + (PC 166-0x1000#64) = PC 168; decide
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 (level+1) := by
    change s.getReg .x23 + 1#64 = _
    rw [h23,show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have hu5 : u.getReg .x5 = 9#64 := rfl
  have hf : fetch image u = some (.base (.BLTU .x23 .x5 0x1fc4#13)) := by
    rw [CodeAt.fetch_at lay.codeAt 168 _ (show code[168]? = some 0xfc5be2e3#32 from rfl) u hup]; rfl
  have hu : BitVec.ult (u.getReg .x23) (u.getReg .x5) = decide (level+1 < 9) := by
    rw [hu23,hu5,BitVec.ult,bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hb : ordinaryStep u (.base (.BLTU .x23 .x5 0x1fc4#13)) = some (u.setPC (nextCopyPC (level+1))) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hu,hup,
      show PC 168 + signExtend13 0x1fc4#13 = PC 153 by decide,nextCopyPC]
    by_cases h : level+1 < 9 <;> simp [h,show PC 168+4#64 = PC 169 by decide]
  have hb' : Steps image u 1 1 (u.setPC (nextCopyPC (level+1))) := Steps.step hf hb (Steps.refl _)
  refine ⟨u.setPC (nextCopyPC (level+1)),Steps.of_eq (hs.trans hb') rfl rfl,rfl,?_,?_,?_⟩
  · rw [MachineState.getReg_setPC]; exact hu23
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (show regFilePreserved [.x5,.x23] copyAdvanceSym.res.st.regs = true from rfl) s _ r hr
  · intro a
    rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil (show copyAdvanceSym.res.st.mem = [] from rfl) s _ a

theorem copy_zero {image : Image} (lay : Layout image) (s : MachineState) (hpc : s.pc = PC 169) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = PC 209 ∧
      t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧
      RegsPreserved [.x14,.x15,.x16] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs : Steps image s 3 3 _ := symRun_reloc copyZeroSym
    (show allPcIndep (block 169 3) = true from rfl) (lay.slice 169 3 (by decide)) s hpc trivial
  let u := copyZeroSym.res.st.toState s (copyZeroSym.res.pc.eval s + (PC 169-0x1000#64))
  have hup : u.pc = PC 172 := by change 0x100c#64 + (PC 169-0x1000#64) = PC 172; decide
  have hf : fetch image u = some (.base (.JAL .x0 0x94#21)) := by
    rw [CodeAt.fetch_at lay.codeAt 172 _ (show code[172]? = some 0x0940006f#32 from rfl) u hup]; rfl
  have hj := Steps.of_j0 hf
  rw [hup,show PC 172+signExtend21 0x94#21 = PC 209 by decide] at hj
  refine ⟨u.setPC (PC 209),Steps.of_eq (hs.trans hj) rfl rfl,rfl,?_,?_,?_,?_,?_⟩
  · rw [MachineState.getReg_setPC]; rfl
  · rw [MachineState.getReg_setPC]; rfl
  · rw [MachineState.getReg_setPC]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (show regFilePreserved [.x14,.x15,.x16] copyZeroSym.res.st.regs = true from rfl) s _ r hr
  · intro a; rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil (show copyZeroSym.res.st.mem = [] from rfl) s _ a

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
