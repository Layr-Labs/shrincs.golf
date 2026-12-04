import ShrincsGolfCandidate.ShrincsSignEntry

/-! The compiled hypertree layer branch, next-layer setup, and signing return. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerControl
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def branchEntry (layer : Fin 5) : SymState :=
  { SymState.init with regs := RegFile.init.set .x18 (.c (BitVec.ofNat 64 layer.val)) }
def branchPC (layer : Fin 5) : Word := if layer.val = 4 then 5780 else 5540
shrincs_block branchFirst := pathRun {} ShrincsMachine.signImage 5540 3 5532 (branchEntry 0)
def branch (layer : Fin 5) : Result :=
  (pathRun {} ShrincsMachine.signImage (branchPC layer) 3 5532 (branchEntry layer)).getD branchFirst.res

theorem branch_steps (s : MachineState) (layer : Fin 5) (hp : s.pc = 5532)
    (hl : s.getReg .x18 = BitVec.ofNat 64 layer.val) :
    Steps ShrincsMachine.signImage s 2 2 ((branch layer).toState s) := by
  have hc : pathRun {} ShrincsMachine.signImage (branchPC layer) 3 5532 (branchEntry layer) =
      some (branch layer) := by fin_cases layer <;> rfl
  have he : (branchEntry layer).toState s 5532 = s := by
    apply MachineState.ext' <;> try rfl
    · funext r; cases r <;> first | exact hl.symm | rfl
    · exact hp.symm
  have h := (pathRun_sound {} ShrincsMachine.signImage (branchPC layer) s _ _ _ _ hc
    ((Oblig.all_iff s (branch layer).st.obl).mp
      (by fin_cases layer <;> exact True.intro))).1
  have hn : (branch layer).steps = 2 ∧ (branch layer).cycles = 2 := by fin_cases layer <;> exact ⟨rfl,rfl⟩
  rw [he] at h
  exact h.of_eq hn.1 hn.2

theorem branch_pc (s : MachineState) (layer : Fin 5) : ((branch layer).toState s).pc = branchPC layer := by
  fin_cases layer <;> rfl

def advanceEntry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }
shrincs_block advance := pathRun {} ShrincsMachine.signImage 6436 30 5164 advanceEntry

theorem advance_steps (s : MachineState) (hp : s.pc = 5164) (hsp : s.getReg .x2 = 16776128) :
    Steps ShrincsMachine.signImage s 20 20 (advance.res.toState s) := by
  have he : advanceEntry.toState s 5164 = s := by
    apply MachineState.ext' <;> try rfl
    · funext r; cases r <;> first | exact hsp.symm | rfl
    · exact hp.symm
  have h := (pathRun_sound {} ShrincsMachine.signImage 6436 s _ _ _ _ advance
    (by simp [advance.res, Oblig.holds])).1
  rw [he] at h
  exact h

def epilogueCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 421 |>.take 1
shrincs_block epilogue := symRun {} epilogueCode 5780 1
private theorem epilogue_code : CodeAt ShrincsMachine.signImage 5780 epilogueCode := by
  unfold CodeAt epilogueCode
  decide

theorem epilogue_steps (s : MachineState) (hp : s.pc = 5780) (hsp : s.getReg .x2 = 16776128) :
    Steps ShrincsMachine.signImage s 1 1 (epilogue.res.toState s) := by
  apply symRun_sound epilogue epilogue_code s hp
  simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

theorem epilogue_pc (s : MachineState) : (epilogue.res.toState s).pc = 5784 := by
  first
  | rfl
  | simp [Result.toState, SymState.toState, epilogue.res, E.eval, BinOp.eval]

shrincs_block haltStub := pathRun {} ShrincsMachine.signImage 0 2 5784 SymState.init

theorem halt_steps (s : MachineState) (hp : s.pc = 5784) :
    Steps ShrincsMachine.signImage s 1 1 (haltStub.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ haltStub
    (by simp [haltStub.res, Oblig.holds])).1
  rw [← hp, SymState.init_toState] at h
  exact h

theorem halt_execute (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+1) (haltStub.res.toState s) =
      pure {exit := (if s.getReg .x10 = 0 then .success else .failure), state := haltStub.res.toState s, cycles := 1, compressions := 0} := by
  have hf : fetch ShrincsMachine.signImage (haltStub.res.toState s) = some (.base .ECALL) :=
    (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ haltStub
      (by simp [haltStub.res, Oblig.holds])).2.2 rfl
  have h5 : (haltStub.res.toState s).getReg .x5 = 1 := rfl
  have h10 : (haltStub.res.toState s).getReg .x10 = s.getReg .x10 := rfl
  simp [execute, hf, h5, h10]

def terminal (s : MachineState) : MachineState := haltStub.res.toState (epilogue.res.toState s)

theorem execute_exit (s : MachineState) (fuel : Nat) (hp : s.pc = 5780)
    (hsp : s.getReg .x2 = 16776128) :
    execute ShrincsMachine.signImage (fuel+3) s =
      pure {exit := .success, state := terminal s, cycles := 3, compressions := 0} := by
  have he := epilogue_steps s hp hsp
  have hh := halt_steps (epilogue.res.toState s) (epilogue_pc s)
  have hall : Steps ShrincsMachine.signImage s 2 2 (terminal s) := he.trans hh
  rw [show fuel+3 = (fuel+1)+2 by omega, hall.execute]
  unfold terminal
  rw [halt_execute]
  have hx : (epilogue.res.toState s).getReg .x10 = 0 := rfl
  simp [hx, Execution.charge]

end ShrincsGolfCandidate.ShrincsSignLayerControl
#print axioms ShrincsGolfCandidate.ShrincsSignLayerControl.advance_steps
#print axioms ShrincsGolfCandidate.ShrincsSignLayerControl.execute_exit
