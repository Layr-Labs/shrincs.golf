import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.VerifyGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

/- The program now begins with a jump to an appended loader: it moves the two bytes above the
    112-bit nonce of the transmitted signature to the end of the internal wire, clears them, and
    restores its three temporaries and runs the displaced first instruction (`a0 := 48`). It stops
    in front of the jump back to the second original instruction. -/
shrincs_block loader := pathRun {} Images.verifyImage 0x272c 17 0x1000 SymState.init
/- The original entry code after the loader: the jump back, then the three remaining instructions.
   It has the step count and the symbolic result of the original four-instruction entry. -/
shrincs_block entry := pathRun {} Images.verifyImage 0x2304 6 0x272c (pin (pin SymState.init .x2 0xfffe00) .x10 48)
shrincs_block check := symRunAux {} (Images.verifyCode.drop 1217) 0x2304 16 entry.res.st
shrincs_block reject := pathRun {} Images.verifyImage 0 23 0x2528 check.res.st

theorem loader_pc (s : MachineState) : (loader.res.toState s).pc=0x272c := rfl
theorem loader_steps (s : MachineState) (pc:s.pc=0x1000) :
    Steps Images.verifyImage s loader.res.steps loader.res.cycles (loader.res.toState s) :=
  path_steps loader trivial (init_entry s pc)
theorem entry_pc (s : MachineState) : (entry.res.toState s).pc=0x2304 := rfl
theorem entry_steps (s : MachineState) (pc:s.pc=0x272c) (sp:s.getReg .x2=0xfffe00) (a0:s.getReg .x10=48) :
    Steps Images.verifyImage s entry.res.steps entry.res.cycles (entry.res.toState s) :=
  path_steps entry trivial (pin_entry (pin_entry (init_entry s pc) sp) a0)

def finalByte (s : MachineState) : Word := (extractByte (s.getMem 3000) 7).zeroExtend 64
def invalid (s : MachineState) : Bool := BitVec.ult 63 (finalByte s)

theorem guard_pc (s : MachineState) : (check.res.toState s).pc=if invalid s then 0x2528 else 0x2344 := rfl
theorem toGuard (s : MachineState) (pc:s.pc=0x272c) (sp:s.getReg .x2=0xfffe00) (a0:s.getReg .x10=48) :
    Steps Images.verifyImage s (entry.res.steps+check.res.steps) (entry.res.cycles+check.res.cycles) (check.res.toState s) := by
  have a := entry_steps s pc sp a0
  have b := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ check
    (codeAt_drop Images.verifyImage 0x2304 1217 rfl (by decide)) (by simp [check.res])).1
  exact a.trans b

theorem rejected (s : MachineState) (pc:s.pc=0x272c) (sp:s.getReg .x2=0xfffe00) (a0:s.getReg .x10=48)
    (bad:invalid s=true) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤64 ∧ c≤64 ∧
      fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 := by
  have a:=toGuard s pc sp a0
  have b := (pathRun_sound {} Images.verifyImage 0 s _ _ _ _ reject (by simp [reject.res])).1
  have link : check.res.toState s=check.res.st.toState s 0x2528 := by
    change check.res.st.toState s (check.res.toState s).pc=_
    rw [guard_pc,bad]; rfl
  rw [link] at a
  exact ⟨_,_,_,a.trans b,by decide,by decide,path_ecall reject trivial rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Sparse2928.VerifyGuard
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyGuard.rejected
