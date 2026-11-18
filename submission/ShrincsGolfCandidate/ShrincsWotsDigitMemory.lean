import ShrincsGolfCandidate.ShrincsWotsIteration

/-! The WOTS digit array is unchanged by chain hashing. -/
namespace ShrincsGolfCandidate.ShrincsWotsDigitMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def addr (j : Fin 5) : Word := BitVec.ofNat 64 (16776344+8*j.val)
def Preserved (s t : MachineState) : Prop := ∀ j : Fin 5, t.getMem (addr j) = s.getMem (addr j)

private theorem of_read (res : Result) (s : MachineState)
    (h : ∀ j : Fin 5, readMem {} ⟨none, addr j⟩ res.st.mem = some (.ld (.c (addr j)), [])) :
    Preserved s (res.toState s) := by
  intro j
  exact Result.toState_getMem_of_read res s (h j) (by simp [Oblig.all])

theorem helper_preserved (s : MachineState) :
    Preserved s (ShrincsWotsChainHelper.frame.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem call_preserved (s : MachineState) :
    Preserved s (ShrincsWotsChainCall.callHash.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem return_preserved (s : MachineState) :
    Preserved s (ShrincsWotsChainReturn.returnNode.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem advance_preserved (s : MachineState) (i : Fin 15) :
    Preserved s ((ShrincsWotsChainAdvance.result i).toState s) := by
  apply of_read
  intro j
  fin_cases i <;> fin_cases j <;> rfl

theorem hash_write_preserved (s : MachineState) (a : BitVec 256) :
    Preserved s (ShrincsWotsChainReturn.afterHash s a) := by
  intro j
  have hh := helper_preserved s j
  change ((((ShrincsWotsChainHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem (addr j) = _
  fin_cases j <;>
    simp (disch := decide) only [addr, MachineState.getMem_setMem_ne] <;> exact hh

theorem step_preserved (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    Preserved s (ShrincsWotsChainStep.next s i a) := by
  intro j
  exact (advance_preserved _ i j).trans ((return_preserved _ j).trans
    ((hash_write_preserved _ a j).trans (call_preserved (ShrincsWotsChainStep.start s i) j)))

theorem loop_preserved (hash : Hash) (n i : Nat) (s : MachineState) :
    Preserved s (ShrincsWotsChainLoop.run hash n i s).state := by
  induction n generalizing i s with
  | zero => intro j; rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      intro j
      exact (ih (i+1) _ j).trans (step_preserved s ⟨i, hi⟩ _ j)
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]
      intro j
      rfl

theorem loaded_preserved (s : MachineState) (i : Fin 35) :
    Preserved s (ShrincsWotsLoadedChain.loaded s i) := by
  apply of_read
  intro j
  fin_cases i <;> fin_cases j <;> rfl

theorem branch_preserved (s : MachineState) (d : Fin 16) :
    Preserved s (ShrincsWotsChainExecution.branchState s d) := by
  intro j
  fin_cases d <;> rfl

theorem endpoint_preserved (s : MachineState) (i : Fin 35) :
    Preserved s ((ShrincsWotsEndpoint.result i).toState s) := by
  apply of_read
  intro j
  fin_cases i <;> fin_cases j <;> rfl

theorem iteration_preserved (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    Preserved s (ShrincsWotsIteration.next hash s i hd) := by
  intro j
  exact (endpoint_preserved _ i j).trans ((loop_preserved hash _ _ _ j).trans
    ((branch_preserved _ _ j).trans (loaded_preserved s i j)))

private theorem byte_address (s : MachineState) (i : Fin 35) :
    s.getByte (BitVec.ofNat 64 (16776344+i.val)) =
      extractByte (s.getMem (BitVec.ofNat 64 (16776344+8*(i.val/8)))) (i.val%8) := by
  fin_cases i <;> rfl

theorem bytes_preserved (s t : MachineState) (h : Preserved s t) (i : Fin 35) :
    t.getByte (BitVec.ofNat 64 (16776344+i.val)) =
      s.getByte (BitVec.ofNat 64 (16776344+i.val)) := by
  rw [byte_address, byte_address]
  have hi : i.val/8 < 5 := by have hh := i.isLt; omega
  have hw := h ⟨i.val/8, hi⟩
  change t.getMem (BitVec.ofNat 64 (16776344+8*(i.val/8))) =
    s.getMem (BitVec.ofNat 64 (16776344+8*(i.val/8))) at hw
  rw [hw]

end ShrincsGolfCandidate.ShrincsWotsDigitMemory
#print axioms ShrincsGolfCandidate.ShrincsWotsDigitMemory.loop_preserved

#print axioms ShrincsGolfCandidate.ShrincsWotsDigitMemory.iteration_preserved
