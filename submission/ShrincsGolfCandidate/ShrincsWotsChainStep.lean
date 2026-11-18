import ShrincsGolfCandidate.ShrincsWotsChainHash
import ShrincsGolfCandidate.ShrincsWotsChainAdvance

/-! One complete WOTS chain iteration, including counter advancement. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def start (s : MachineState) (i : Fin 15) : MachineState :=
  (ShrincsWotsChainAdvance.entry i).toState s 5624

def called (s : MachineState) (i : Fin 15) : MachineState :=
  ShrincsWotsChainCall.callHash.res.toState (start s i)
def query (s : MachineState) (i : Fin 15) : Query :=
  ShrincsWotsChainFrame.chainQuery (called s i)
def afterHash (s : MachineState) (i : Fin 15) (a : BitVec 256) : MachineState :=
  ShrincsWotsChainReturn.returned (called s i) a
def next (s : MachineState) (i : Fin 15) (a : BitVec 256) : MachineState :=
  (ShrincsWotsChainAdvance.result i).toState (afterHash s i a)
def advanceCost (i : Fin 15) : Nat := if i.val = 14 then 5 else 4

theorem call_entry (s : MachineState) (i : Fin 15) :
    ShrincsWotsChainCall.entry.toState (start s i) 5624 = start s i := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

private theorem advance_entry_eq (s : MachineState) (i : Fin 15)
    (hp : s.pc = 5668) (hsp : s.getReg .x2 = 16776288)
    (hd : s.getReg .x20 = BitVec.ofNat 64 i.val) (hl : s.getReg .x24 = 15) :
    (ShrincsWotsChainAdvance.entry i).toState s 5668 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | exact hd.symm | exact hl.symm | rfl
  · exact hp.symm

theorem advance_entry (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsWotsChainAdvance.entry i).toState (afterHash s i a) 5668 = afterHash s i a := by
  apply advance_entry_eq <;> rfl

theorem execute_step (s : MachineState) (i : Fin 15) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+advanceCost i+802) (start s i) = (do
      let a ← OracleSpec.query (spec := HashSpec) (query s i)
      (fun r : Execution => r.charge (1101+advanceCost i) 1) <$>
        execute ShrincsMachine.verifyImage fuel (next s i a)) := by
  have hc := ShrincsWotsChainHash.execute_call (start s i) (fuel+advanceCost i)
  rw [call_entry] at hc
  rw [hc]
  change (do
    let a ← OracleSpec.query (spec := HashSpec) (query s i)
    (fun r : Execution => r.charge 1101 1) <$>
      execute ShrincsMachine.verifyImage (fuel+advanceCost i) (afterHash s i a) : OracleComp HashSpec Execution) = _
  have he (a : BitVec 256) := (ShrincsWotsChainAdvance.advance_steps (afterHash s i a) i).execute fuel
  simp only [advance_entry] at he
  simp only [advanceCost, he, Functor.map_map, charge_charge]
  rfl

theorem next_digit (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).getReg .x20 = BitVec.ofNat 64 (i.val+1) :=
  ShrincsWotsChainAdvance.next_digit _ i

theorem next_pc (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).pc = ShrincsWotsChainAdvance.nextPc i :=
  ShrincsWotsChainAdvance.next_pc _ i

end ShrincsGolfCandidate.ShrincsWotsChainStep
#print axioms ShrincsGolfCandidate.ShrincsWotsChainStep.execute_step
