import ShrincsGolfCandidate.ShrincsSignWotsChainLoop

/-! The public part of a WOTS signing chain, including both digit branches. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsChainBody
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def initCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 668 |>.take 1
def exitCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 685 |>.take 1
shrincs_block initCounter := symRun {} initCode 6768 1
shrincs_block exitChain := symRun {} exitCode 6836 1

private theorem init_steps (s : MachineState) (hp : s.pc = 6768) :
    Steps ShrincsMachine.signImage s 1 1 (initCounter.res.toState s) := by
  apply symRun_sound initCounter (by unfold CodeAt initCode; decide) s hp
  exact True.intro

private theorem exit_steps (s : MachineState) (hp : s.pc = 6836) :
    Steps ShrincsMachine.signImage s 1 1 (exitChain.res.toState s) := by
  apply symRun_sound exitChain (by unfold CodeAt exitCode; decide) s hp
  exact True.intro

def completed (hash : Hash) (s : MachineState) (d : Fin 16) : MachineState :=
  ShrincsSignWotsChainLoop.run hash d.val (initCounter.res.toState s)
def result (hash : Hash) (s : MachineState) (d : Fin 16) : MachineState :=
  if d.val = 0 then s else exitChain.res.toState (completed hash s d)
def steps (d : Fin 16) : Nat := if d.val = 0 then 0 else 807*d.val+2
def cycles (d : Fin 16) : Nat := if d.val = 0 then 0 else 1106*d.val+2

theorem bounds (d : Fin 16) : steps d ≤ 12107 ∧ cycles d ≤ 16592 := by
  have := d.isLt
  unfold steps cycles
  split <;> constructor <;> omega

theorem initial_invariant (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776128) (hd : s.getReg .x20 = BitVec.ofNat 64 d.val) :
    ShrincsSignWotsChainLoop.Invariant 0 d.val (initCounter.res.toState s) :=
  ⟨hsp, rfl, hd⟩

theorem result_pc (hash : Hash) (s : MachineState) (d : Fin 16)
    (hp : s.pc = if d.val = 0 then 6564 else 6768) :
    (result hash s d).pc = 6564 := by
  unfold result
  split
  · rename_i h; simpa only [h, if_true] using hp
  · rfl

theorem execute_body (hash : Hash) (s : MachineState) (d : Fin 16)
    (hp : s.pc = if d.val = 0 then 6564 else 6768)
    (hsp : s.getReg .x2 = 16776128) (hd : s.getReg .x20 = BitVec.ofNat 64 d.val)
    (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+steps d) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s d))).charge
        (cycles d) d.val := by
  by_cases hz : d.val = 0
  · simp only [result, steps, cycles, hz, if_true, Nat.add_zero, charge_zero]
  · have hp0 : s.pc = 6768 := by simpa only [hz, if_false] using hp
    have hi := initial_invariant s d hsp hd
    have he := ShrincsSignWotsChainLoop.execute_loop hash (initCounter.res.toState s)
      d.val 0 d (by omega) hi rfl (fuel+1)
    have hx : (completed hash s d).pc = 6836 := by
      simpa only [completed, Nat.zero_add, if_true] using
        ShrincsSignWotsChainLoop.pc hash (initCounter.res.toState s) d.val 0 d
          (by omega) (by omega) hi
    simp only [steps, cycles, result, hz, if_false]
    rw [show fuel+(807*d.val+2) = ((fuel+1)+807*d.val)+1 by omega,
      (init_steps s hp0).execute]
    simp only [evalWithAnswerFn_map]
    rw [he]
    change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1)
      (completed hash s d))).charge (1106*d.val) d.val).charge 1 0 = _
    rw [(exit_steps (completed hash s d) hx).execute]
    simp only [evalWithAnswerFn_map, charge_charge, Nat.zero_add, Nat.add_zero,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    congr 1 <;> omega

end ShrincsGolfCandidate.ShrincsSignWotsChainBody
#print axioms ShrincsGolfCandidate.ShrincsSignWotsChainBody.execute_body
