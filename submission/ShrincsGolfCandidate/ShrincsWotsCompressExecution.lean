import ShrincsGolfCandidate.ShrincsWotsCompressReturn
import ShrincsGolfCandidate.ShrincsWotsCompressEntry

/-! Compose endpoint compression with first-layer WOTS chain recovery. -/
namespace ShrincsGolfCandidate.ShrincsWotsCompressExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def called (s : MachineState) : MachineState := ShrincsWotsCompressCall.callHash.res.toState s
def query (s : MachineState) : Query := hashInput (ShrincsWotsCompressHelper.frame.res.toState (called s))
def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  ShrincsWotsCompressReturn.returned (called s) a

theorem helper_entry (s : MachineState) :
    ShrincsWotsCompressHelper.entry.toState (called s) 6908 = called s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_compress (s : MachineState) (hp : s.pc = 5236)
    (hsp : s.getReg .x2 = 16776288) (h25 : s.getReg .x25 = 16776424) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+7970) s = (do
      let a ← OracleSpec.query (spec := HashSpec) (query s)
      (fun r : Execution => r.charge 10969 10) <$>
        execute ShrincsMachine.verifyImage fuel (returned s a)) := by
  have hc := (ShrincsWotsCompressCall.call_steps s).execute (fuel+7959)
  rw [ShrincsWotsCompressEntry.call_entry_eq s hp hsp h25] at hc
  rw [show fuel+7970 = (fuel+7959)+11 by omega, hc]
  have he := ShrincsWotsCompressReturn.execute_helper (called s) fuel
  rw [helper_entry] at he
  change (fun r : Execution => r.charge 11 0) <$>
    execute ShrincsMachine.verifyImage (fuel+7959) (called s) = _
  rw [he]
  simp only [map_bind, Functor.map_map, charge_charge]
  rfl

def firstResult (hash : Hash) (s : MachineState) : MachineState :=
  let t := (ShrincsWotsFirstLayerChains.trace hash s).state
  returned t (hash (query t))

theorem execute_first_layer (hash : Hash) (s : MachineState) (hp : s.pc = 5196)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    let t := ShrincsWotsFirstLayerChains.trace hash s
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+433317) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-t.steps) (firstResult hash s))).charge (11171+t.cycles) (t.blocks+10) := by
  dsimp only
  rw [show fuel+433317 = (fuel+7970)+425347 by omega,
    ShrincsWotsFirstLayerChains.execute_chains hash s hp hsp (fuel+7970)]
  have ht := (ShrincsWotsFirstLayerChains.trace_bounds hash s).1
  have hi := ShrincsWotsCompressEntry.loop_invariant hash 35 0 (ShrincsWotsFirstLayerChains.prepared s)
    (ShrincsWotsFirstLayerChains.prepared_invariant s) (by decide)
  rw [show fuel+7970+425145-(ShrincsWotsFirstLayerChains.trace hash s).steps =
    (fuel+425145-(ShrincsWotsFirstLayerChains.trace hash s).steps)+7970 by omega]
  rw [execute_compress _ (ShrincsWotsFirstLayerChains.exit_pc hash s) hi.stack hi.endpoints]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+425145-(ShrincsWotsFirstLayerChains.trace hash s).steps) (firstResult hash s))).charge
      (202+(ShrincsWotsFirstLayerChains.trace hash s).cycles+10969)
      ((ShrincsWotsFirstLayerChains.trace hash s).blocks+10) = _
  rw [show 202+(ShrincsWotsFirstLayerChains.trace hash s).cycles+10969 =
    11171+(ShrincsWotsFirstLayerChains.trace hash s).cycles by omega]

theorem result_pc (hash : Hash) (s : MachineState) : (firstResult hash s).pc = 5280 :=
  ShrincsWotsCompressReturn.return_pc _ _

end ShrincsGolfCandidate.ShrincsWotsCompressExecution
#print axioms ShrincsGolfCandidate.ShrincsWotsCompressExecution.execute_first_layer
