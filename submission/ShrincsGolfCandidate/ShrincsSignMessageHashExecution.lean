import ShrincsGolfCandidate.ShrincsSignDigestFrame

/-! Signing entry through the randomizer and message-digest HASH calls. -/
namespace ShrincsGolfCandidate.ShrincsSignMessageHashExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem randomizer_entry (s : MachineState) (hp : s.pc = 4124)
    (hsp : s.getReg .x2 = 16776128) : ShrincsSignRandomizerFrame.entry.toState s 4124 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem digest_entry (s : MachineState) (hp : s.pc = 4276)
    (hsp : s.getReg .x2 = 16776128) (he : s.getReg .x31 = 16776552) :
    ShrincsSignDigestFrame.entry.toState s 4276 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact he.symm | rfl
  · exact hp.symm

theorem execute_randomizer (hash : Hash) (s : MachineState) (hp : s.pc = 4124)
    (hsp : s.getReg .x2 = 16776128) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+889) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel
        (ShrincsSignRandomizerFrame.result hash s))).charge 1488 2 := by
  have h := ShrincsSignRandomizerFrame.execute_hash_frame s fuel
  rw [randomizer_entry s hp hsp] at h
  rw [h]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  rfl

theorem execute_digest (hash : Hash) (s : MachineState) (hp : s.pc = 4276)
    (hsp : s.getReg .x2 = 16776128) (he : s.getReg .x31 = 16776552) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1142) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel
        (ShrincsSignDigestFrame.result hash s))).charge 1741 2 := by
  have h := ShrincsSignDigestFrame.execute_hash_frame s fuel
  rw [digest_entry s hp hsp he] at h
  rw [h]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  rfl

theorem randomizer_end_pointer (hash : Hash) (s : MachineState) :
    (ShrincsSignRandomizerFrame.result hash s).getReg .x31 = 16776552 := rfl

def randomizer (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignRandomizerFrame.result hash (ShrincsSignRootExecution.result hash s)
def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignDigestFrame.result hash (randomizer hash s)

private theorem compose (hash : Hash) (s0 s1 s2 : MachineState) (n m c d b e : Nat)
    (h1 : ∀ fuel, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+n) s0) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s1)).charge c b)
    (h2 : ∀ fuel, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+m) s1) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s2)).charge d e) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage ((fuel+m)+n) s0) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s2)).charge (c+d) (b+e) := by
  rw [h1, h2, charge_charge]

theorem execute_hashes (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+2031)
      (ShrincsSignRootExecution.result hash s)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge 3229 4 := by
  have h := compose hash _ _ _ 889 1142 1488 1741 2 2
    (execute_randomizer hash _ (ShrincsSignRootExecution.return_pc hash s)
      (ShrincsSignRootExecution.return_stack hash s))
    (execute_digest hash _ (ShrincsSignRandomizerFrame.result_pc hash _)
      (ShrincsSignRandomizerFrame.result_stack hash _) (randomizer_end_pointer hash _)) fuel
  rw [show (fuel+1142)+889 = fuel+2031 by omega] at h
  exact h

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236089346)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        323508101 292355 := by
  have h := compose hash _ _ _ 236087315 2031 323504872 3229 292351 4
    (ShrincsSignRootExecution.execute_entry hash s) (execute_hashes hash s) fuel
  rw [show (fuel+2031)+236087315 = fuel+236089346 by omega] at h
  exact h

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4500 :=
  ShrincsSignDigestFrame.result_pc hash _

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 :=
  ShrincsSignDigestFrame.result_stack hash _

end ShrincsGolfCandidate.ShrincsSignMessageHashExecution
#print axioms ShrincsGolfCandidate.ShrincsSignMessageHashExecution.execute_entry
