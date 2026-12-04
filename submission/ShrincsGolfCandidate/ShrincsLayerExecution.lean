import ShrincsGolfCandidate.ShrincsLayerChains

/-! WOTS recovery and authentication at any of the five hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsLayerExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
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
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+427464)
      ((ShrincsLayerPrepare.entry i).toState s 4792)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+424165-t.steps) (compressed hash s i))).charge (6298+t.cycles) (t.blocks+10) := by
  dsimp only
  rw [show fuel+427464 = (fuel+3107)+424357 by omega,
    ShrincsLayerChains.execute_chains hash s i (fuel+3107)]
  have ht := (ShrincsLayerChains.bounds hash s i).1
  have hi := ShrincsLayerChains.exit_invariant hash s i
  rw [show fuel+3107+424165-(ShrincsLayerChains.trace hash s i).steps =
    (fuel+424165-(ShrincsLayerChains.trace hash s i).steps)+3107 by omega]
  rw [ShrincsWotsCompressExecution.execute_compress _ (ShrincsLayerChains.exit_pc hash s i) hi.stack hi.endpoints]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+424165-(ShrincsLayerChains.trace hash s i).steps) (compressed hash s i))).charge
      (192+(ShrincsLayerChains.trace hash s i).cycles+6106)
      ((ShrincsLayerChains.trace hash s i).blocks+10) = _
  rw [show 192+(ShrincsLayerChains.trace hash s i).cycles+6106 =
    6298+(ShrincsLayerChains.trace hash s i).cycles by omega]

def returned (hash : Hash) (s : MachineState) (i : Fin 5) : MachineState :=
  ShrincsXmssAuthExecution.returned hash (compressed hash s i)

theorem execute_layer (hash : Hash) (s : MachineState) (i : Fin 5) (fuel : Nat) :
    let w := ShrincsLayerChains.trace hash s i
    let a := ShrincsXmssAuthExecution.trace hash (compressed hash s i)
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+437363)
      ((ShrincsLayerPrepare.entry i).toState s 4792)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+424165-w.steps+9864-a.steps) (returned hash s i))).charge
        (6333+w.cycles+a.cycles) (w.blocks+19) := by
  dsimp only
  rw [show fuel+437363 = (fuel+9899)+427464 by omega,
    execute_compressed hash s i (fuel+9899)]
  have hw := (ShrincsLayerChains.bounds hash s i).1
  rw [show fuel+9899+424165-(ShrincsLayerChains.trace hash s i).steps =
    (fuel+424165-(ShrincsLayerChains.trace hash s i).steps)+9899 by omega]
  rw [ShrincsXmssAuthExecution.execute_auth hash (compressed hash s i) (2480+704*i.val) _
    (ShrincsWotsCompressReturn.return_pc _ _) (ShrincsWotsCompressReturn.return_stack _ _)
    (compressed_pointer hash s i) (by fin_cases i <;> decide) (by fin_cases i <;> decide), charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+424165-(ShrincsLayerChains.trace hash s i).steps+9864-
      (ShrincsXmssAuthExecution.trace hash (compressed hash s i)).steps)
    (returned hash s i))).charge
      (6298+(ShrincsLayerChains.trace hash s i).cycles+
        ((ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles+35))
      ((ShrincsLayerChains.trace hash s i).blocks+10+9) = _
  rw [show 6298+(ShrincsLayerChains.trace hash s i).cycles+
      ((ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles+35) =
    6333+(ShrincsLayerChains.trace hash s i).cycles+
      (ShrincsXmssAuthExecution.trace hash (compressed hash s i)).cycles by omega]

theorem returned_pc (hash : Hash) (s : MachineState) (i : Fin 5) :
    (returned hash s i).pc = 4760 :=
  ShrincsXmssAuthExecution.returned_pc hash _ (2480+704*i.val) (compressed_pointer hash s i)

theorem bounds (hash : Hash) (s : MachineState) (i : Fin 5) :
    let w := ShrincsLayerChains.trace hash s i
    let a := ShrincsXmssAuthExecution.trace hash (compressed hash s i)
    w.steps+a.steps+3334 ≤ 437363 ∧
    6333+w.cycles+a.cycles ≤ 605887 ∧ w.blocks+19 ≤ 544 := by
  dsimp only
  have hw := ShrincsLayerChains.bounds hash s i
  have ha := ShrincsXmssAuthExecution.bounds hash (compressed hash s i)
  exact ⟨by omega, by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsLayerExecution
#print axioms ShrincsGolfCandidate.ShrincsLayerExecution.execute_layer
