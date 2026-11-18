import ShrincsGolfCandidate.ShrincsLayerChains

/-! WOTS recovery and authentication at any of the five hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsLayerExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def compressed (hash : Hash) (s : MachineState) (i : Fin 5) : MachineState :=
  let t := (ShrincsLayerChains.trace hash s i).state
  ShrincsWotsCompressExecution.returned t (hash (ShrincsWotsCompressExecution.query t))

theorem compressed_pointer (hash : Hash) (s : MachineState) (i : Fin 5) :
    (compressed hash s i).getReg .x27 = BitVec.ofNat 64 (2480+704*i.val) := by
  rw [compressed, ShrincsWotsSignaturePointer.compressed_pointer]
  exact ShrincsLayerChains.signature_pointer hash s i

theorem execute_compressed (hash : Hash) (s : MachineState) (i : Fin 5) (fuel : Nat) :
    let t := ShrincsLayerChains.trace hash s i
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+433307)
      ((ShrincsLayerPrepare.entry i).toState s 5348)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-t.steps) (compressed hash s i))).charge (11161+t.cycles) (t.blocks+10) := by
  dsimp only
  rw [show fuel+433307 = (fuel+7970)+425337 by omega,
    ShrincsLayerChains.execute_chains hash s i (fuel+7970)]
  have ht := (ShrincsLayerChains.bounds hash s i).1
  have hi := ShrincsLayerChains.exit_invariant hash s i
  rw [show fuel+7970+425145-(ShrincsLayerChains.trace hash s i).steps =
    (fuel+425145-(ShrincsLayerChains.trace hash s i).steps)+7970 by omega]
  rw [ShrincsWotsCompressExecution.execute_compress _ (ShrincsLayerChains.exit_pc hash s i) hi.stack hi.endpoints]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+425145-(ShrincsLayerChains.trace hash s i).steps) (compressed hash s i))).charge
      (192+(ShrincsLayerChains.trace hash s i).cycles+10969)
      ((ShrincsLayerChains.trace hash s i).blocks+10) = _
  rw [show 192+(ShrincsLayerChains.trace hash s i).cycles+10969 =
    11161+(ShrincsLayerChains.trace hash s i).cycles by omega]

def returned (hash : Hash) (s : MachineState) (i : Fin 5) : MachineState :=
  ShrincsXmssAuthExecution.returned hash (compressed hash s i)

theorem execute_layer (hash : Hash) (s : MachineState) (i : Fin 5) (fuel : Nat) :
    let w := ShrincsLayerChains.trace hash s i
    let a := ShrincsXmssAuthExecution.trace hash (compressed hash s i)
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+443222)
      ((ShrincsLayerPrepare.entry i).toState s 5348)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-w.steps+9864-a.steps) (returned hash s i))).charge
        (11212+w.cycles+a.cycles) (w.blocks+19) := by
  dsimp only
  rw [show fuel+443222 = (fuel+9915)+433307 by omega,
    execute_compressed hash s i (fuel+9915)]
  have hw := (ShrincsLayerChains.bounds hash s i).1
  rw [show fuel+9915+425145-(ShrincsLayerChains.trace hash s i).steps =
    (fuel+425145-(ShrincsLayerChains.trace hash s i).steps)+9915 by omega]
  rw [ShrincsXmssAuthExecution.execute_auth hash (compressed hash s i) (2480+704*i.val) _
    (ShrincsWotsCompressReturn.return_pc _ _) (ShrincsWotsCompressReturn.return_stack _ _)
    (compressed_pointer hash s i) (by fin_cases i <;> decide) (by fin_cases i <;> decide), charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+425145-(ShrincsLayerChains.trace hash s i).steps+9864-
      (ShrincsXmssAuthExecution.trace hash (compressed hash s i)).steps)
    (returned hash s i))).charge
      (11161+(ShrincsLayerChains.trace hash s i).cycles+
        ((ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles+51))
      ((ShrincsLayerChains.trace hash s i).blocks+10+9) = _
  rw [show 11161+(ShrincsLayerChains.trace hash s i).cycles+
      ((ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles+51) =
    11212+(ShrincsLayerChains.trace hash s i).cycles+
      (ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles by omega]

theorem returned_pc (hash : Hash) (s : MachineState) (i : Fin 5) :
    (returned hash s i).pc = 5316 :=
  ShrincsXmssAuthExecution.returned_pc hash _ (2480+704*i.val) (compressed_pointer hash s i)

theorem bounds (hash : Hash) (s : MachineState) (i : Fin 5) :
    let w := ShrincsLayerChains.trace hash s i
    let a := ShrincsXmssAuthExecution.trace hash (compressed hash s i)
    w.steps+a.steps+8213 ≤ 443222 ∧
    11212+w.cycles+a.cycles ≤ 605887 ∧ w.blocks+19 ≤ 544 := by
  dsimp only
  have hw := ShrincsLayerChains.bounds hash s i
  have ha := ShrincsXmssAuthExecution.bounds hash (compressed hash s i)
  exact ⟨by omega, by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsLayerExecution
#print axioms ShrincsGolfCandidate.ShrincsLayerExecution.execute_layer
