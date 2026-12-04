import ShrincsGolfCandidate.Bgs4.Machine.WidthRegion
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitBlocks
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def Matches (other : Image) : Prop :=
  ∀ j : Fin 120, other.code[1549+j.val]? = image.code[1549+j.val]?

theorem fetches (other : Image) (matchCode : Matches other) (pc : Word)
    (range : 0x2834 ≤ pc.toNat ∧ pc.toNat < 0x2a14) :
    fetch image (initialMachine.setPC pc) = fetch other (initialMachine.setPC pc) := by
  apply WidthRegion.fetch_of_words _ pc range
  intro i hi hj
  have hx :=  matchCode ⟨i-1549, by omega⟩
  simp only [show 1549+(i-1549)=i by omega] at hx
  exact hx.symm

private theorem save_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x28ac 31 0x2834 SymState.init = true := rfl
theorem save_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x2834) :
    Steps other s 30 30 (save.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ save_within
  exact fromBlock (e.symm.trans save) s pc (by simp [save.res,Oblig.holds,Addr.eval])

private theorem state0_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x28bc 4 0x28b0 SymState.init = true := rfl
theorem state0_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x28b0) :
    Steps other s 3 3 (state0.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ state0_within
  exact fromBlock (e.symm.trans state0) s pc (by simp [state0.res,Oblig.holds,Addr.eval])

private theorem stage4_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x28d4 182 0x28bc SymState.init = true := rfl
theorem stage4_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x28bc) :
    Steps other s 181 259 (stage4.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ stage4_within
  exact fromBlock (e.symm.trans stage4) s pc (by simp [stage4.res,Oblig.holds,Addr.eval])

private theorem stage3_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x28fc 186 0x28d4 SymState.init = true := rfl
theorem stage3_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x28d4) :
    Steps other s 185 263 (stage3.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ stage3_within
  exact fromBlock (e.symm.trans stage3) s pc (by simp [stage3.res,Oblig.holds,Addr.eval])

private theorem stage2_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x2930 189 0x28fc SymState.init = true := rfl
theorem stage2_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x28fc) :
    Steps other s 188 266 (stage2.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ stage2_within
  exact fromBlock (e.symm.trans stage2) s pc (by simp [stage2.res,Oblig.holds,Addr.eval])

private theorem write_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x29bc 36 0x2930 SymState.init = true := rfl
theorem write_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x2930) :
    Steps other s 35 35 (write.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ write_within
  exact fromBlock (e.symm.trans write) s pc (by simp [write.res,Oblig.holds,Addr.eval])

private theorem bad_within : WidthRegion.within 0x2834 0x2a14 {noAlias:=true} image 0x29c4 2 0x29c0 SymState.init = true := rfl
theorem bad_in (other : Image) (matchCode : Matches other) (s : MachineState) (pc : s.pc=0x29c0) :
    Steps other s 1 1 (bad.res.toState s) := by
  have e := WidthRegion.transfer 0x2834 0x2a14 _ image other _ (fetches other matchCode) _ _ _ bad_within
  exact fromBlock (e.symm.trans bad) s pc (by simp [bad.res,Oblig.holds,Addr.eval])


theorem branch_in (other : Image) (matchCode : Matches other) (s : MachineState)
    (pc : s.pc=0x28ac) :
    Steps other s 1 1 (s.setPC (if (s.getReg .x12).ult (s.getReg .x13) then 0x28b0 else 0x29c0)) := by
  have hf : fetch other s = some (.base (.BGEU .x12 .x13 276#13)) := by
    change fetch other (initialMachine.setPC s.pc) = _
    rw [pc,←fetches other matchCode _ (by decide)]
    rfl
  apply Steps.step hf _ (Steps.refl _)
  by_cases small : (s.getReg .x12).ult (s.getReg .x13)
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,small]
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,pc,small,signExtend13]

theorem ret_in (other : Image) (matchCode : Matches other) (s : MachineState)
    (pc : s.pc=0x29bc ∨ s.pc=0x29c4) :
    Steps other s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch other s = some (.base (.JALR .x0 .x1 0#12)) := by
    change fetch other (initialMachine.setPC s.pc) = _
    rcases pc with left|right
    · rw [left,←fetches other matchCode _ (by decide)];rfl
    · rw [right,←fetches other matchCode _ (by decide)];rfl
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
end ShrincsGolfCandidate.Bgs4.Machine.WidthInit
