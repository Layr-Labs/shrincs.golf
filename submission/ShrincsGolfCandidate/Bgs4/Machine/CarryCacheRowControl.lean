import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentStep

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option Elab.async false

shrincs_block rowInitSym := symRun {} (block 163 1) 0x1000#64 2
shrincs_block layersInitSym := symRun {} (block 161 2) 0x1000#64 3
shrincs_block rowAdvanceSym := symRun {} (block 206 2) 0x1000#64 3

theorem row_init {image : Image} (lay : Layout image) (s : MachineState) (hpc : s.pc = PC 163) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = PC 164 ∧ t.getReg .x22 = 0#64 ∧
      RegsPreserved [.x22] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs := symRun_reloc rowInitSym (show allPcIndep (block 163 1) = true from rfl)
    (lay.slice 163 1 (by decide)) s hpc trivial
  refine ⟨_,hs,?_,rfl,SymState.regsPreserved (show regFilePreserved [.x22] rowInitSym.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil rfl s _⟩
  change 0x1004#64 + (PC 163 - 0x1000#64) = PC 164
  decide

theorem layers_init {image : Image} (lay : Layout image) (s : MachineState) (hpc : s.pc = PC 161) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = PC 163 ∧ t.getReg .x23 = 256#64 ∧ t.getReg .x19 = 0#64 ∧
      RegsPreserved [.x19,.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs := symRun_reloc layersInitSym (show allPcIndep (block 161 2) = true from rfl)
    (lay.slice 161 2 (by decide)) s hpc trivial
  refine ⟨_,hs,?_,rfl,rfl,SymState.regsPreserved (show regFilePreserved [.x19,.x23] layersInitSym.res.st.regs = true from rfl) s _,
    SymState.memEq_of_nil rfl s _⟩
  change 0x1008#64 + (PC 161 - 0x1000#64) = PC 163
  decide

def nextRowPC (n : Nat) : Word := if n = 0 then PC 209 else PC 163

theorem row_advance {image : Image} (lay : Layout image) (n level : Nat) (hn : n ≤ 256)
    (s : MachineState) (hpc : s.pc = PC 206)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 n) (h19 : s.getReg .x19 = BitVec.ofNat 64 level) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = nextRowPC (n/2) ∧
      t.getReg .x23 = BitVec.ofNat 64 (n/2) ∧ t.getReg .x19 = BitVec.ofNat 64 (level+1) ∧
      RegsPreserved [.x19,.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs : Steps image s 2 2 _ := symRun_reloc rowAdvanceSym (show allPcIndep (block 206 2) = true from rfl)
    (lay.slice 206 2 (by decide)) s hpc trivial
  let u := rowAdvanceSym.res.st.toState s (rowAdvanceSym.res.pc.eval s + (PC 206 - 0x1000#64))
  have hup : u.pc = PC 208 := by change 0x1008#64 + (PC 206 - 0x1000#64) = PC 208; decide
  have hu23 : u.getReg .x23 = BitVec.ofNat 64 (n/2) := by
    change s.getReg .x23 >>> 1 = _
    rw [h23,bv_ofNat_shr (by omega),pow_one]
  have hu19 : u.getReg .x19 = BitVec.ofNat 64 (level+1) := by
    change s.getReg .x19 + 1#64 = _
    rw [h19,show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have hf : fetch image u = some (.base (.BNE .x23 .x0 0x1f4c#13)) := by
    rw [CodeAt.fetch_at lay.codeAt 208 _ (show code[208]? = some 0xf40b96e3#32 from rfl) u hup]
    rfl
  have heq : u.getReg .x23 = u.getReg .x0 ↔ n/2 = 0 := by
    rw [hu23,show u.getReg .x0 = 0#64 from rfl]
    constructor
    · intro h
      have h := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      exact h
    · intro h; rw [h]
  have hb : ordinaryStep u (.base (.BNE .x23 .x0 0x1f4c#13)) = some (u.setPC (nextRowPC (n/2))) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hup,
      show PC 208 + 4#64 = PC 209 by decide,
      show PC 208 + signExtend13 0x1f4c#13 = PC 163 by decide,nextRowPC]
    by_cases h : n/2 = 0 <;> simp [heq,h,show PC 208 + 4#64 = PC 209 by decide]
  have hb' : Steps image u 1 1 (u.setPC (nextRowPC (n/2))) := Steps.step hf hb (Steps.refl _)
  have hst := hs.trans hb'
  refine ⟨u.setPC (nextRowPC (n/2)),Steps.of_eq hst rfl rfl,rfl,?_,?_,?_,?_⟩
  · rw [MachineState.getReg_setPC]; exact hu23
  · rw [MachineState.getReg_setPC]; exact hu19
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (show regFilePreserved [.x19,.x23] rowAdvanceSym.res.st.regs = true from rfl) s _ r hr
  · intro a
    rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil (show rowAdvanceSym.res.st.mem = [] from rfl) s _ a

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
