import ShrincsGolfCandidate.ShrincsSignChainHelper

/-! Call the signing leaf's chain hash from its actual loop state. -/
namespace ShrincsGolfCandidate.ShrincsSignChainCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (depth : Fin 10) : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth))) }
shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry 0)
-- Each case of `callHash` is executed once; `callHash` only looks the results up.
shrincs_block callHash_run_0 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨0, by decide⟩)
shrincs_block callHash_run_1 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨1, by decide⟩)
shrincs_block callHash_run_2 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨2, by decide⟩)
shrincs_block callHash_run_3 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨3, by decide⟩)
shrincs_block callHash_run_4 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨4, by decide⟩)
shrincs_block callHash_run_5 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨5, by decide⟩)
shrincs_block callHash_run_6 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨6, by decide⟩)
shrincs_block callHash_run_7 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨7, by decide⟩)
shrincs_block callHash_run_8 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨8, by decide⟩)
shrincs_block callHash_run_9 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry ⟨9, by decide⟩)

def callHash_results : List Result := [
  callHash_run_0.res,
  callHash_run_1.res,
  callHash_run_2.res,
  callHash_run_3.res,
  callHash_run_4.res,
  callHash_run_5.res,
  callHash_run_6.res,
  callHash_run_7.res,
  callHash_run_8.res,
  callHash_run_9.res]

def callHash (depth : Fin 10) : Result :=
  callHash_results.getD (depth.val) firstCall.res

theorem computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 7832 20 9000 (entry depth) = some (callHash depth) := by
  fin_cases depth
  · exact callHash_run_0
  · exact callHash_run_1
  · exact callHash_run_2
  · exact callHash_run_3
  · exact callHash_run_4
  · exact callHash_run_5
  · exact callHash_run_6
  · exact callHash_run_7
  · exact callHash_run_8
  · exact callHash_run_9

theorem call_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((entry depth).toState s 9000) 12 12 ((callHash depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 0) (callHash 0)
      (computed 0) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 1) (callHash 1)
      (computed 1) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 2) (callHash 2)
      (computed 2) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 3) (callHash 3)
      (computed 3) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 4) (callHash 4)
      (computed 4) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 5) (callHash 5)
      (computed 5) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 6) (callHash 6)
      (computed 6) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 7) (callHash 7)
      (computed 7) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 8) (callHash 8)
      (computed 8) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9000 (entry 9) (callHash 9)
      (computed 9) ((Oblig.all_iff s []).mp True.intro)).1

theorem helper_entry (s : MachineState) (depth : Fin 10) :
    (ShrincsSignChainHelper.entry depth).toState ((callHash depth).toState s) 7832 =
      (callHash depth).toState s := by
  fin_cases depth <;> apply MachineState.ext' <;> try rfl
  all_goals funext r; cases r <;> rfl

private theorem entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 9000)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (entry depth).toState s 9000 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def returned (depth : Fin 10) (s : MachineState) (a : BitVec 256) : MachineState :=
  ShrincsSignChainHelper.returned depth ((callHash depth).toState s) a

theorem execute_call (s : MachineState) (depth : Fin 10) (hp : s.pc = 9000)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+803) s = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput ((ShrincsSignChainHelper.frame depth).toState ((callHash depth).toState s)))
      (fun r : Execution => r.charge 1102 1) <$>
        execute ShrincsMachine.signImage fuel (returned depth s answer)) := by
  have hc := (call_steps s depth).execute (fuel+791)
  rw [entry_eq s depth hp hsp] at hc
  have hh := ShrincsSignChainHelper.execute_helper depth ((callHash depth).toState s) fuel
  rw [helper_entry] at hh
  rw [show fuel+803 = (fuel+791)+12 by omega, hc, hh]
  simp only [map_bind, Functor.map_map, charge_charge]
  rfl

theorem returned_counter (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x24 = s.getReg .x24 := by
  rw [returned, ShrincsSignChainHelper.returned_counter]
  fin_cases depth <;> rfl

theorem returned_limit (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x21 = s.getReg .x21 := by
  rw [returned, ShrincsSignChainHelper.returned_limit]
  fin_cases depth <;> rfl

end ShrincsGolfCandidate.ShrincsSignChainCall
#print axioms ShrincsGolfCandidate.ShrincsSignChainCall.execute_call
