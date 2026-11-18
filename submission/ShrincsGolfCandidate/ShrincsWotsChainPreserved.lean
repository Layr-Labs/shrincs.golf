import ShrincsGolfCandidate.ShrincsWotsEndpoint

/-! Registers retained while hashing a WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def outerRegs : List Reg := [.x18, .x19, .x21, .x22, .x23, .x25, .x26, .x27]
def Preserved (s t : MachineState) : Prop :=
  ∀ r ∈ outerRegs, t.getReg r = s.getReg r

theorem step_preserved (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    Preserved s (ShrincsWotsChainStep.next s i a) := by
  intro r hr
  simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
    subst r <;> fin_cases i <;> rfl

theorem loop_preserved (hash : Hash) (n i : Nat) (s : MachineState) :
    Preserved s (run hash n i s).state := by
  induction n generalizing i s with
  | zero => intro r hr; rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [run, dif_pos hi]
      intro r hr
      exact (ih (i+1) (nextState hash s ⟨i, hi⟩) r hr).trans
        (step_preserved s ⟨i, hi⟩ _ r hr)
    · simp only [run, dif_neg hi]
      intro r hr
      rfl

theorem body_preserved (hash : Hash) (s : MachineState) (d : Fin 16) :
    Preserved (ShrincsWotsChainExecution.branchState s d)
      (ShrincsWotsChainExecution.body hash s d).state :=
  loop_preserved hash (15-d.val) d.val _

end ShrincsGolfCandidate.ShrincsWotsChainPreserved
#print axioms ShrincsGolfCandidate.ShrincsWotsChainPreserved.loop_preserved
