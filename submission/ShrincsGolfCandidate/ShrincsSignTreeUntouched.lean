import ShrincsGolfCandidate.ShrincsSignTreeExecution

/-! The XMSS subtree routine preserves the remaining hypertree loop registers. -/
namespace ShrincsGolfCandidate.ShrincsSignTreeUntouched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def reg (i : Fin 3) : Reg := match i.val with | 0 => .x25 | 1 => .x26 | _ => .x27

private theorem chain_step (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 3) :
    (ShrincsSignChainStep.next depth s a).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

theorem chain_loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState) (r : Fin 3) :
    (ShrincsSignChainLoop.run hash depth n i s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsSignChainLoop.run, if_pos hi]
      exact (ih (i+1) _).trans (chain_step depth s _ r)
    · rw [ShrincsSignChainLoop.run, if_neg hi]

private theorem chain_start (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignChainExecution.chainStart hash depth s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

private theorem endpoint (s : MachineState) (r : Fin 3) :
    (ShrincsSignEndpoint.result s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem iteration (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignIteration.result hash depth s).getReg (reg r) = s.getReg (reg r) :=
  (endpoint _ r).trans ((chain_loop hash depth 15 0 _ r).trans (chain_start hash depth s r))

theorem outer_loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState) (r : Fin 3) :
    (ShrincsSignOuterLoop.run hash depth n i s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · rw [ShrincsSignOuterLoop.run, if_pos hi]
      exact (ih (i+1) _).trans (iteration hash depth s r)
    · rw [ShrincsSignOuterLoop.run, if_neg hi]

private theorem leaf_setup (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    ((ShrincsSignLeafEntry.setup depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

private theorem compressed (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignLeafExecution.compressResult hash depth s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

private theorem epilogue (s : MachineState) (r : Fin 3) :
    (ShrincsSignXmssEpilogue.epilogue.res.toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem leaf (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignLeafExecution.result hash depth s).getReg (reg r) = s.getReg (reg r) :=
  (epilogue _ r).trans ((compressed hash depth _ r).trans
    ((outer_loop hash depth 35 0 _ r).trans (leaf_setup depth s r)))

private theorem pair_hash (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignPairExecution.hashed hash depth s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

theorem pair (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignPairExecution.result hash depth s).getReg (reg r) = s.getReg (reg r) :=
  (epilogue _ r).trans (pair_hash hash depth s r)

private theorem left_x25 (depth : Fin 10) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x25 = s.getReg .x25 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left_x26 (depth : Fin 10) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x26 = s.getReg .x26 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left_x27 (depth : Fin 10) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases depth <;> fin_cases height <;> rfl

private theorem left (depth : Fin 10) (height : Fin 9) (s : MachineState) (r : Fin 3) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r
  · exact left_x25 depth height s
  · exact left_x26 depth height s
  · exact left_x27 depth height s

private theorem right (s : MachineState) (r : Fin 3) :
    (ShrincsSignXmssRightCall.callRight.res.toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem tree (hash : Hash) (n : Nat) (depth : Fin 10) (s : MachineState) (r : Fin 3) :
    (ShrincsSignTreeCaller.run hash n depth s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing depth s with
  | zero => exact leaf hash depth s r
  | succ n ih =>
    by_cases h : n < 9 ∧ depth.val < 9
    · rw [ShrincsSignTreeCaller.run, dif_pos h, pair, ih, right, ih, left]
    · rw [ShrincsSignTreeCaller.run, dif_neg h]

end ShrincsGolfCandidate.ShrincsSignTreeUntouched
#print axioms ShrincsGolfCandidate.ShrincsSignTreeUntouched.tree
