import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def words : List (BitVec 32) :=
  [0xe00137,0x2097,0x80e7,0x51663,0x1097,0x8c4080e7,0x100293,0x73]

theorem entry_at : CodeAt signImage 0x1000 words := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change signCode.take 8 = words
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,sectionLength];rfl
  · intro i h1 h2
    have hi : i<8 := h2
    simp only [List.getElem_take]
    simp only [sectionWords_getElem]
    interval_cases i <;> rfl

shrincs_block enterForest := symRun {} (words.take 3) 0x1000#64 4
shrincs_block branchOnForest := symRun {} ((words.drop 3).take 1) 0x100c#64 2
shrincs_block enterHt := symRun {} ((words.drop 4).take 2) 0x1010#64 3
shrincs_block beforeExit := symRun {} ((words.drop 6).take 1) 0x1018#64 2

def forestState (s : MachineState) := ((s.setReg .x2 0xe00000).setReg .x1 0x100c).setPC 0x3004
def htState (s : MachineState) := (s.setReg .x1 0x1018).setPC 0x18d4
def exitState (s : MachineState) := (s.setReg .x5 1).setPC 0x101c

theorem callForest (s : MachineState) (pc : s.pc = 0x1000) :
    Steps signImage s 3 3 (forestState s) := by
  have t := symRun_sound enterForest (CodeAt.sub entry_at 0 3 (by decide)) s pc (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> rfl

theorem callHt (s : MachineState) (pc : s.pc = 0x1010) :
    Steps signImage s 2 2 (htState s) := by
  have t := symRun_sound enterHt (CodeAt.sub entry_at 4 2 (by decide)) s pc (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> rfl

theorem setExit (s : MachineState) (pc : s.pc = 0x1018) :
    Steps signImage s 1 1 (exitState s) := by
  have t := symRun_sound beforeExit (CodeAt.sub entry_at 6 1 (by decide)) s pc (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> rfl

theorem forestBranch (s : MachineState) (pc : s.pc = 0x100c) :
    Steps signImage s 1 1 (s.setPC (if s.getReg .x10 = 0 then 0x1010 else 0x1018)) := by
  have t := symRun_sound branchOnForest (CodeAt.sub entry_at 3 1 (by decide)) s pc (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  · funext r;cases r <;> rfl
  · simp only [MachineState.setPC,Result.toState,SymState.toState,branchOnForest.res,E.eval,
      CmpOp.eval,MachineState.getReg]
    by_cases hz : s.regs .x10 = 0#64 <;> simp [hz]

theorem exitFetch (s : MachineState) (pc : s.pc = 0x101c) : fetch signImage s = some (.base .ECALL) :=
  CodeAt.fetch (CodeAt.sub entry_at 7 1 (by decide)) s pc

#print axioms entry_at
#print axioms callForest
#print axioms forestBranch
#print axioms callHt
#print axioms setExit
#print axioms exitFetch
end ShrincsGolfCandidate.Caps2833.Signer.Entry
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def digestInput : List (BitVec 32) := [0xc013503,0xb813583,0xb013603,0xa813283,0xfc13423,0xe913823,0xea13c23,0x10b13023,0x10c13423,0x10513823,0x10013c23,0x12013023,0xe810513,0x4000593,0xc810613,0x293]
theorem digestInput_at : CodeAt signImage 0x1c18 digestInput := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 774).take 16 = digestInput
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<16 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def digestEcall : List (BitVec 32) := [0x73]
theorem digestEcall_at : CodeAt signImage 0x1c58 digestEcall := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 790).take 1 = digestEcall
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<1 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def digestOutput : List (BitVec 32) := [0xd013503,0xc813603,0xd813583,0xe013283,0x1051513,0x1055513,0x385f5b3,0x382f2b3,0x39282b3,0xb285b3,0x385f5b3,0x3059593,0xa5e533,0x11605b3,0xc5b633,0xc80633,0xa60633]
theorem digestOutput_at : CodeAt signImage 0x1c5c digestOutput := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 791).take 17 = digestOutput
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<17 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def different : List (BitVec 32) := [0xe60863]
theorem different_at : CodeAt signImage 0x1ca0 different := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 808).take 1 = different
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<1 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def less : List (BitVec 32) := [0xe63533,0x50863]
theorem less_at : CodeAt signImage 0x1ca4 less := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 809).take 2 = less
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<2 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def yes : List (BitVec 32) := [0x3c0006f]
theorem yes_at : CodeAt signImage 0x1cac yes := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 811).take 1 = yes
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<1 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def equalHi : List (BitVec 32) := [0xf5b533,0x2051a63]
theorem equalHi_at : CodeAt signImage 0x1cb0 equalHi := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 812).take 2 = equalHi
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<2 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

def advance : List (BitVec 32) := [0x1d8d9b,0xfff38393,0x1ee0e33,0xf4039ae3]
theorem advance_at : CodeAt signImage 0x1cb8 advance := by
  apply CodeAt.of_take (by decide) (by decide) (by decide)
  change (signCode.drop 814).take 4 = advance
  rw [signCode_literal]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,sectionLength];rfl
  · intro i hl hr
    have hi : i<4 := hr
    simp only [List.getElem_take,List.getElem_drop,sectionWords_getElem]
    interval_cases i <;> rfl

end ShrincsGolfCandidate.Caps2833.Signer.Digest
end
