import ShrincsGolfCandidate.ShrincsSignForsRecovery
import ShrincsGolfCandidate.ShrincsSignXmssSiblingLoop

/-! Signing entry through the first complete XMSS authentication path. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssFirstPath
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem initialized (s : MachineState) (answer : BitVec 256) :
    ShrincsSignXmssSiblingIteration.Invariant 0 0 (ShrincsSignForsRootCompression.returned s answer) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro _
  rfl

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignXmssSiblingLoop.run hash 0 9 0 (ShrincsSignForsRecovery.result hash s)

private theorem input_invariant (hash : Hash) (s : MachineState) :
    ShrincsSignXmssSiblingIteration.Invariant 0 0 (ShrincsSignForsRecovery.result hash s) :=
  initialized _ _

private theorem combine_charge (r : Execution) (c : Nat) :
    (r.charge 322862630 291772).charge (c+2180879907) 1865214 =
      r.charge (c+2503742537) 2156986 := by
  simp only [charge_charge, Nat.add_assoc, Nat.reduceAdd]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1858982456)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+147328-(ShrincsSignForsRecovery.recovery hash
          (ShrincsSignForsRecovery.afterGeneration hash s)).steps) (result hash s))).charge
        ((ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).cycles+
          2503742537) 2156986 := by
  let t := ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)
  have ht : t.steps ≤ 147328 :=
    (ShrincsSignForsRecoveryLoop.ten_bounds hash
      (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration hash s))).1
  have hg := ShrincsSignForsRecovery.execute_entry hash s (fuel+235618203)
  rw [show fuel+235618203+1623364253 = fuel+1858982456 by omega] at hg
  have hf : fuel+235618203+147328-t.steps = (fuel+147328-t.steps)+235618203 := by omega
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+235618203+147328-t.steps) (ShrincsSignForsRecovery.result hash s))).charge
    (t.cycles+2180879907) 1865214 at hg
  rw [hf] at hg
  have hs := ShrincsSignXmssSiblingLoop.execute_nine hash 0 (ShrincsSignForsRecovery.result hash s)
    (input_invariant hash s) (fuel+147328-t.steps)
  exact hg.trans ((congrArg (fun r : Execution => r.charge (t.cycles+2180879907) 1865214) hs).trans
    (combine_charge _ _))

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 5404 :=
  ShrincsSignXmssSiblingLoop.exit_pc hash 0 _ (input_invariant hash s)

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 :=
  (ShrincsSignXmssSiblingLoop.end_invariant hash 0 9 0 _ (by decide) (input_invariant hash s)).stack

end ShrincsGolfCandidate.ShrincsSignXmssFirstPath
#print axioms ShrincsGolfCandidate.ShrincsSignXmssFirstPath.execute_entry
