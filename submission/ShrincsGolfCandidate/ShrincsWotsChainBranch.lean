import ShrincsGolfCandidate.ShrincsWotsChainLoop

/-! The initial WOTS chain branch, including the no-hash path for digit 15. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainBranch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def entry (d : Fin 16) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x23 (.c 14)).set .x20 (.c (BitVec.ofNat 64 d.val)) }
def nextPc (d : Fin 16) : Word := if d.val = 15 then 5456 else 5624
shrincs_block firstBranch := pathRun {} ShrincsMachine.verifyImage 5624 1 5620 (entry 0)
def result (d : Fin 16) : Result :=
  (pathRun {} ShrincsMachine.verifyImage (nextPc d) 1 5620 (entry d)).getD firstBranch.res

theorem computed (d : Fin 16) :
    pathRun {} ShrincsMachine.verifyImage (nextPc d) 1 5620 (entry d) = some (result d) := by
  fin_cases d <;> rfl

theorem branch_steps (s : MachineState) (d : Fin 16) :
    Steps ShrincsMachine.verifyImage ((entry d).toState s 5620) 1 1 ((result d).toState s) := by
  have ho : (result d).obligs s := by fin_cases d <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc d) s _ _ _ _
    (computed d) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result d).steps = 1 ∧ (result d).cycles = 1 := by fin_cases d <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem entry_eq (s : MachineState) (d : Fin 16) (hp : s.pc = 5620)
    (hd : s.getReg .x20 = BitVec.ofNat 64 d.val) (hl : s.getReg .x23 = 14) :
    (entry d).toState s 5620 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hd.symm | exact hl.symm | rfl
  · exact hp.symm

theorem next_pc (s : MachineState) (d : Fin 16) :
    ((result d).toState s).pc = nextPc d := by fin_cases d <;> rfl

theorem next_invariant (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x24 = 15) :
    ShrincsWotsChainInvariant.Invariant d.val ((result d).toState s) := by
  constructor
  · fin_cases d <;> exact hsp
  · fin_cases d <;> rfl
  · fin_cases d <;> exact hl

end ShrincsGolfCandidate.ShrincsWotsChainBranch
#print axioms ShrincsGolfCandidate.ShrincsWotsChainBranch.branch_steps
