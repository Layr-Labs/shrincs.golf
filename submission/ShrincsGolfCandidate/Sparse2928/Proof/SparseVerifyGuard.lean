import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.VerifyGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

shrincs_block entry := pathRun {} Images.verifyImage 0x2324 6 0x1000 (pin SymState.init .x2 0xfffe00)
shrincs_block check := symRunAux {} (Images.verifyCode.drop 1225) 0x2324 16 entry.res.st
shrincs_block reject := pathRun {} Images.verifyImage 0 23 0x2550 check.res.st

theorem entry_pc (s : MachineState) : (entry.res.toState s).pc=0x2324 := rfl
theorem entry_steps (s : MachineState) (pc:s.pc=0x1000) (sp:s.getReg .x2=0xfffe00) :
    Steps Images.verifyImage s entry.res.steps entry.res.cycles (entry.res.toState s) :=
  path_steps entry trivial (pin_entry (init_entry s pc) sp)

def finalByte (s : MachineState) : Word := (extractByte (s.getMem 3000) 7).zeroExtend 64
def invalid (s : MachineState) : Bool := BitVec.ult 63 (finalByte s)

theorem guard_pc (s : MachineState) : (check.res.toState s).pc=if invalid s then 0x2550 else 0x2364 := rfl
theorem toGuard (s : MachineState) (pc:s.pc=0x1000) (sp:s.getReg .x2=0xfffe00) :
    Steps Images.verifyImage s (entry.res.steps+check.res.steps) (entry.res.cycles+check.res.cycles) (check.res.toState s) := by
  have a := entry_steps s pc sp
  have b := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ check
    (codeAt_drop Images.verifyImage 0x2324 1225 rfl (by decide)) (by simp [check.res])).1
  exact a.trans b

theorem rejected (s : MachineState) (pc:s.pc=0x1000) (sp:s.getReg .x2=0xfffe00) (bad:invalid s=true) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤64 ∧ c≤64 ∧
      fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 := by
  have a:=toGuard s pc sp
  have b := (pathRun_sound {} Images.verifyImage 0 s _ _ _ _ reject (by simp [reject.res])).1
  have link : check.res.toState s=check.res.st.toState s 0x2550 := by
    change check.res.st.toState s (check.res.toState s).pc=_
    rw [guard_pc,bad]; rfl
  rw [link] at a
  exact ⟨_,_,_,a.trans b,by decide,by decide,path_ecall reject trivial rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Sparse2928.VerifyGuard
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyGuard.rejected
