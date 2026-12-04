import ShrincsGolfCandidate.ShrincsSignXmssFirstPath
import ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved
import ShrincsGolfCandidate.ShrincsSignWotsChecksumDigits

/-! Signing entry through WOTS message and checksum preparation. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem initial_end (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getReg .x20 = 16776457 := rfl

theorem end_pointer (hash : Hash) (s : MachineState) :
    (ShrincsSignXmssFirstPath.result hash s).getReg .x20 = 16776457 := by
  have h : (ShrincsSignXmssFirstPath.result hash s).getReg .x20 =
      (ShrincsSignForsRecovery.result hash s).getReg .x20 := by
    simpa only [ShrincsSignXmssSiblingPreserved.reg, ShrincsSignXmssFirstPath.result] using
      ShrincsSignXmssSiblingPreserved.loop hash 0 9 0 (ShrincsSignForsRecovery.result hash s)
        (⟨3,by decide⟩ : Fin 9)
  exact h.trans (initial_end _ _)

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignWotsDecode.prepare.res.toState (ShrincsSignXmssFirstPath.result hash s)

private theorem combine_charge (r : Execution) (c : Nat) :
    (r.charge 194 0).charge (c+2503742357) 2156986 =
      r.charge (c+2503742551) 2156986 := by
  simp only [charge_charge, Nat.add_assoc, Nat.reduceAdd]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1858982470)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+147328-(ShrincsSignForsRecovery.recovery hash
          (ShrincsSignForsRecovery.afterGeneration hash s)).steps) (result hash s))).charge
        ((ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).cycles+
          2503742551) 2156986 := by
  let t := ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)
  have ht : t.steps ≤ 147328 :=
    (ShrincsSignForsRecoveryLoop.ten_bounds hash
      (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration hash s))).1
  have hg := ShrincsSignXmssFirstPath.execute_entry hash s (fuel+194)
  rw [show fuel+194+1858982276 = fuel+1858982470 by omega] at hg
  have hf : fuel+194+147328-t.steps = (fuel+147328-t.steps)+194 := by omega
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+194+147328-t.steps) (ShrincsSignXmssFirstPath.result hash s))).charge
    (t.cycles+2503742357) 2156986 at hg
  rw [hf] at hg
  have hs := ShrincsSignWotsDecode.execute_prepare (ShrincsSignXmssFirstPath.result hash s)
    (ShrincsSignXmssFirstPath.result_pc hash s) (ShrincsSignXmssFirstPath.result_stack hash s)
    (end_pointer hash s) (fuel+147328-t.steps)
  have he := congrArg (evalWithAnswerFn hash) hs
  rw [evalWithAnswerFn_map] at he
  exact hg.trans ((congrArg (fun r : Execution => r.charge (t.cycles+2503742357) 2156986) he).trans
    (combine_charge _ _))

theorem digit_bounds (hash : Hash) (s : MachineState) (i : Fin 35) :
    ((result hash s).getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15 :=
  ShrincsSignWotsChecksumDigits.all_digits_bound _ i

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 5436 := rfl

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 := rfl

end ShrincsGolfCandidate.ShrincsSignWotsEntry
#print axioms ShrincsGolfCandidate.ShrincsSignWotsEntry.execute_entry
#print axioms ShrincsGolfCandidate.ShrincsSignWotsEntry.digit_bounds
