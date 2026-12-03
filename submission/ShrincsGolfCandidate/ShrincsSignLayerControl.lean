import ShrincsGolfCandidate.ShrincsSignEntry

/-! The compiled hypertree layer branch, next-layer setup, and signing return. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerControl
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def branchEntry (layer : Fin 5) : SymState :=
  { SymState.init with regs := RegFile.init.set .x18 (.c (BitVec.ofNat 64 layer.val)) }
def branchPC (layer : Fin 5) : Word := if layer.val = 4 then 5856 else 5612
shrincs_block branchFirst := pathRun {} ShrincsMachine.signImage 5612 3 5604 (branchEntry 0)
def branch (layer : Fin 5) : Result :=
  (pathRun {} ShrincsMachine.signImage (branchPC layer) 3 5604 (branchEntry layer)).getD branchFirst.res

theorem branch_steps (s : MachineState) (layer : Fin 5) (hp : s.pc = 5604)
    (hl : s.getReg .x18 = BitVec.ofNat 64 layer.val) :
    Steps ShrincsMachine.signImage s 2 2 ((branch layer).toState s) := by
  have hc : pathRun {} ShrincsMachine.signImage (branchPC layer) 3 5604 (branchEntry layer) =
      some (branch layer) := by fin_cases layer <;> rfl
  have he : (branchEntry layer).toState s 5604 = s := by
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
shrincs_block advance := pathRun {} ShrincsMachine.signImage 6516 30 5224 advanceEntry

theorem advance_steps (s : MachineState) (hp : s.pc = 5224) (hsp : s.getReg .x2 = 16776128) :
    Steps ShrincsMachine.signImage s 20 20 (advance.res.toState s) := by
  have he : advanceEntry.toState s 5224 = s := by
    apply MachineState.ext' <;> try rfl
    · funext r; cases r <;> first | exact hsp.symm | rfl
    · exact hp.symm
  have h := (pathRun_sound {} ShrincsMachine.signImage 6516 s _ _ _ _ advance
    (by simp [advance.res, Oblig.holds])).1
  rw [he] at h
  exact h

/- The layer loop exits through `a0 := 0` and a direct HALT. -/
shrincs_block haltStub := pathRun {} ShrincsMachine.signImage 0 3 5856 SymState.init

theorem halt_steps (s : MachineState) (hp : s.pc = 5856) :
    Steps ShrincsMachine.signImage s 2 2 (haltStub.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ haltStub
    (by simp [haltStub.res, Oblig.holds])).1
  rw [← hp, SymState.init_toState] at h
  exact h

theorem halt_execute (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+1) (haltStub.res.toState s) =
      pure {exit := .success, state := haltStub.res.toState s, cycles := 1, compressions := 0} := by
  have hf : fetch ShrincsMachine.signImage (haltStub.res.toState s) = some (.base .ECALL) :=
    (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ haltStub
      (by simp [haltStub.res, Oblig.holds])).2.2 rfl
  have h5 : (haltStub.res.toState s).getReg .x5 = 1 := rfl
  have h10 : (haltStub.res.toState s).getReg .x10 = 0 := rfl
  simp [execute, hf, h5, h10]

def terminal (s : MachineState) : MachineState := haltStub.res.toState s

/-- The exit takes 3 cycles; the fuel argument keeps its historical 18-step
allowance, and the surplus is unused after HALT. -/
theorem execute_exit (s : MachineState) (fuel : Nat) (hp : s.pc = 5856)
    (_hsp : s.getReg .x2 = 16776128) (_hr : s.getMem 16777208#64 = 4104#64) :
    execute ShrincsMachine.signImage (fuel+18) s =
      pure {exit := .success, state := terminal s, cycles := 3, compressions := 0} := by
  have hh := halt_steps s hp
  rw [show fuel+18 = (fuel+15+1)+2 by omega, hh.execute]
  unfold terminal
  rw [halt_execute]
  simp [Execution.charge]

end ShrincsGolfCandidate.ShrincsSignLayerControl
#print axioms ShrincsGolfCandidate.ShrincsSignLayerControl.advance_steps
#print axioms ShrincsGolfCandidate.ShrincsSignLayerControl.execute_exit
