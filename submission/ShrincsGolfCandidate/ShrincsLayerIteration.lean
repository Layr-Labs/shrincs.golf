import ShrincsGolfCandidate.ShrincsLayerInvariant

/-! A complete layer followed by the hypertree-loop update. -/
namespace ShrincsGolfCandidate.ShrincsLayerIteration
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLayerInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def trace (hash : Hash) (s : MachineState) (i : Fin 5) : ShrincsWotsOuterLoop.Trace :=
  let w := ShrincsLayerChains.trace hash s i
  let a := ShrincsXmssAuthExecution.trace hash (ShrincsLayerExecution.compressed hash s i)
  ⟨next hash s i, w.steps+a.steps+3340, 6339+w.cycles+a.cycles, w.blocks+19⟩

theorem bounds (hash : Hash) (s : MachineState) (i : Fin 5) :
    (trace hash s i).steps ≤ 442250 ∧ (trace hash s i).cycles ≤ 605895 ∧ (trace hash s i).blocks ≤ 544 := by
  have h := ShrincsLayerExecution.bounds hash s i
  dsimp only at h
  dsimp only [trace]
  exact ⟨by omega, by omega, h.2.2⟩

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 5)
    (hs : Invariant i.val s) (hp : s.pc = 4848) (fuel : Nat) (hf : 442250 ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(trace hash s i).steps) (trace hash s i).state)).charge
        (trace hash s i).cycles (trace hash s i).blocks := by
  have hw := ShrincsLayerChains.bounds hash s i
  have ha := ShrincsXmssAuthExecution.bounds hash (ShrincsLayerExecution.compressed hash s i)
  have he := ShrincsLayerExecution.execute_layer hash s i (fuel-442250+8+4881)
  rw [entry_eq s i hs hp, show fuel-442250+8+4881+437361 = fuel by omega] at he
  rw [he]
  let w := ShrincsLayerChains.trace hash s i
  let a := ShrincsXmssAuthExecution.trace hash (ShrincsLayerExecution.compressed hash s i)
  have hw' : w.steps ≤ 424165 := hw.1
  have ha' : a.steps ≤ 9864 := by dsimp only [a]; omega
  have heq : fuel-442250+8+4881+424165-w.steps+9864-a.steps =
      (fuel-(w.steps+a.steps+3340))+8 := by omega
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel-442250+8+4881+424165-w.steps+9864-a.steps) (ShrincsLayerExecution.returned hash s i))).charge
      (6331+w.cycles+a.cycles) (w.blocks+19) = _
  rw [heq, execute_advance, evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel-(trace hash s i).steps) (trace hash s i).state)).charge
      (6331+w.cycles+a.cycles+8) (trace hash s i).blocks = _
  rw [show 6331+w.cycles+a.cycles+8 = 6339+w.cycles+a.cycles by omega]
  rfl

end ShrincsGolfCandidate.ShrincsLayerIteration
#print axioms ShrincsGolfCandidate.ShrincsLayerIteration.execute_iteration
