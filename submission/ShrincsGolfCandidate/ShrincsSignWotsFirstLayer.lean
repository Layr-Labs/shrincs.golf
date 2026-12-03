import ShrincsGolfCandidate.ShrincsSignWotsLoop
import ShrincsGolfCandidate.ShrincsSignWotsEntry

/-! Signing entry through all WOTS signature elements of the first hypertree layer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsFirstLayer
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem prepared_invariant (layer : Fin 5) (s : MachineState)
    (hb : s.getReg .x23 = 16776424) (hl : s.getReg .x26 = 35)
    (hsig : s.getMem 16776168 = BitVec.ofNat 64 (2192+704*layer.val)) :
    ShrincsSignWotsInvariant.Invariant 0 (ShrincsSignWotsDecode.prepare.res.toState s) := by
  refine ⟨rfl,rfl,hb,hl,?_,?_,?_⟩
  · change (s.getMem 16776168+224).toNat+560 ≤ 6000
    rw [hsig]
    fin_cases layer <;> decide
  · change (s.getMem 16776168+224).toNat % 8 = 0
    rw [hsig]
    fin_cases layer <;> decide
  · exact ShrincsSignWotsChecksumDigits.all_digits_bound s

private theorem initial_base (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getReg .x23 = 16776424 := rfl
private theorem initial_limit (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getReg .x26 = 35 := rfl
private theorem initial_slot (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRootCompression.returned s a).getMem 16776168 = 2192 := rfl

theorem base (hash : Hash) (s : MachineState) :
    (ShrincsSignXmssFirstPath.result hash s).getReg .x23 = 16776424 := by
  have h : (ShrincsSignXmssFirstPath.result hash s).getReg .x23 =
      (ShrincsSignForsRecovery.result hash s).getReg .x23 := by
    simpa only [ShrincsSignXmssSiblingPreserved.reg, ShrincsSignXmssFirstPath.result] using
      ShrincsSignXmssSiblingPreserved.loop hash 0 9 0 (ShrincsSignForsRecovery.result hash s)
        (⟨5,by decide⟩ : Fin 9)
  exact h.trans (initial_base _ _)

theorem limit (hash : Hash) (s : MachineState) :
    (ShrincsSignXmssFirstPath.result hash s).getReg .x26 = 35 := by
  have h : (ShrincsSignXmssFirstPath.result hash s).getReg .x26 =
      (ShrincsSignForsRecovery.result hash s).getReg .x26 := by
    simpa only [ShrincsSignXmssSiblingPreserved.reg, ShrincsSignXmssFirstPath.result] using
      ShrincsSignXmssSiblingPreserved.loop hash 0 9 0 (ShrincsSignForsRecovery.result hash s)
        (⟨7,by decide⟩ : Fin 9)
  exact h.trans (initial_limit _ _)

theorem slot (hash : Hash) (s : MachineState) :
    (ShrincsSignXmssFirstPath.result hash s).getMem 16776168 = 2192 := by
  have h := ShrincsSignXmssSiblingPreserved.loop_memory hash 0 9 0
    (ShrincsSignForsRecovery.result hash s) 16776168 (by decide)
  exact h.trans (initial_slot _ _)

theorem invariant (hash : Hash) (s : MachineState) :
    ShrincsSignWotsInvariant.Invariant 0 (ShrincsSignWotsEntry.result hash s) :=
  prepared_invariant 0 _ (base hash s) (limit hash s) (slot hash s)

def trace (hash : Hash) (s : MachineState) : ShrincsSignWotsLoop.Trace :=
  ShrincsSignWotsLoop.run hash 35 0 (ShrincsSignWotsEntry.result hash s)

private theorem combine_charge (r : Execution) (c w b : Nat) :
    (r.charge w b).charge (c+2503742726) 2156986 =
      r.charge (c+2503742726+w) (2156986+b) := by
  simp only [charge_charge]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1859435860)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+453215+147328-(ShrincsSignForsRecovery.recovery hash
          (ShrincsSignForsRecovery.afterGeneration hash s)).steps-(trace hash s).steps)
        (trace hash s).state)).charge
        ((ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)).cycles+
          2503742726+(trace hash s).cycles) (2156986+(trace hash s).blocks) := by
  let t := ShrincsSignForsRecovery.recovery hash (ShrincsSignForsRecovery.afterGeneration hash s)
  have ht : t.steps ≤ 147328 :=
    (ShrincsSignForsRecoveryLoop.ten_bounds hash
      (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration hash s))).1
  have hg := ShrincsSignWotsEntry.execute_entry hash s (fuel+453215)
  rw [show fuel+453215+1858982645 = fuel+1859435860 by omega] at hg
  have hf : fuel+453215+147328-t.steps = (fuel+147328-t.steps)+453215 := by omega
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+453215+147328-t.steps) (ShrincsSignWotsEntry.result hash s))).charge
    (t.cycles+2503742726) 2156986 at hg
  rw [hf] at hg
  have hs := ShrincsSignWotsLoop.execute_all hash (ShrincsSignWotsEntry.result hash s)
    (invariant hash s) (ShrincsSignWotsEntry.result_pc hash s) (fuel+147328-t.steps)
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    ((fuel+147328-t.steps)+453215-(trace hash s).steps) (trace hash s).state)).charge
      (trace hash s).cycles (trace hash s).blocks at hs
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+453215+147328-t.steps-(trace hash s).steps) (trace hash s).state)).charge
      (t.cycles+2503742726+(trace hash s).cycles) (2156986+(trace hash s).blocks)
  rw [hf]
  exact hg.trans ((congrArg (fun r : Execution => r.charge (t.cycles+2503742726) 2156986) hs).trans
    (combine_charge _ _ _ _))

theorem result_pc (hash : Hash) (s : MachineState) : (trace hash s).state.pc = 5468 :=
  ShrincsSignWotsLoop.pc hash 35 0 _ (by decide) (by decide) (invariant hash s)

end ShrincsGolfCandidate.ShrincsSignWotsFirstLayer
#print axioms ShrincsGolfCandidate.ShrincsSignWotsFirstLayer.execute_entry
