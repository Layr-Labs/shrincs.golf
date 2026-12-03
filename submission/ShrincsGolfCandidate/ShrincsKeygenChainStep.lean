import ShrincsGolfCandidate.ShrincsKeygenChainHelper

/-! One chain iteration, including hash call, node storage, and loop branch. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainStep
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16770000) }
shrincs_block callHash := pathRun {} ShrincsMachine.keygenImage 5036 20 4740 entry

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (entry.toState s 4740) 12 12 (callHash.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 5036 s _ _ _ _ callHash
    (by simp [callHash.res, Oblig.holds])).1

theorem helper_entry (s : MachineState) :
    ShrincsKeygenChainHelper.helperEntry.toState (callHash.res.toState s) 5036 = callHash.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

def advanceEntry (i : Fin 15) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16770000)).set .x20 (.c 15)
  { SymState.init with regs := regs.set .x23 (.c (BitVec.ofNat 64 i.val)) }
def nextPc (i : Fin 15) : Word := if i.val = 14 then 4804 else 4740
shrincs_block firstAdvance := pathRun {} ShrincsMachine.keygenImage 4740 5 4788 (advanceEntry 0)
-- Each case of `advance` is executed once; `advance` only looks the results up.
shrincs_block advance_run_0 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨0, by decide⟩) 5 4788 (advanceEntry ⟨0, by decide⟩)
shrincs_block advance_run_1 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨1, by decide⟩) 5 4788 (advanceEntry ⟨1, by decide⟩)
shrincs_block advance_run_2 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨2, by decide⟩) 5 4788 (advanceEntry ⟨2, by decide⟩)
shrincs_block advance_run_3 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨3, by decide⟩) 5 4788 (advanceEntry ⟨3, by decide⟩)
shrincs_block advance_run_4 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨4, by decide⟩) 5 4788 (advanceEntry ⟨4, by decide⟩)
shrincs_block advance_run_5 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨5, by decide⟩) 5 4788 (advanceEntry ⟨5, by decide⟩)
shrincs_block advance_run_6 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨6, by decide⟩) 5 4788 (advanceEntry ⟨6, by decide⟩)
shrincs_block advance_run_7 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨7, by decide⟩) 5 4788 (advanceEntry ⟨7, by decide⟩)
shrincs_block advance_run_8 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨8, by decide⟩) 5 4788 (advanceEntry ⟨8, by decide⟩)
shrincs_block advance_run_9 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨9, by decide⟩) 5 4788 (advanceEntry ⟨9, by decide⟩)
shrincs_block advance_run_10 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨10, by decide⟩) 5 4788 (advanceEntry ⟨10, by decide⟩)
shrincs_block advance_run_11 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨11, by decide⟩) 5 4788 (advanceEntry ⟨11, by decide⟩)
shrincs_block advance_run_12 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨12, by decide⟩) 5 4788 (advanceEntry ⟨12, by decide⟩)
shrincs_block advance_run_13 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨13, by decide⟩) 5 4788 (advanceEntry ⟨13, by decide⟩)
shrincs_block advance_run_14 :=
  pathRun {} ShrincsMachine.keygenImage (nextPc ⟨14, by decide⟩) 5 4788 (advanceEntry ⟨14, by decide⟩)

def advance_results : List Result := [
  advance_run_0.res,
  advance_run_1.res,
  advance_run_2.res,
  advance_run_3.res,
  advance_run_4.res,
  advance_run_5.res,
  advance_run_6.res,
  advance_run_7.res,
  advance_run_8.res,
  advance_run_9.res,
  advance_run_10.res,
  advance_run_11.res,
  advance_run_12.res,
  advance_run_13.res,
  advance_run_14.res]

def advance (i : Fin 15) : Result :=
  advance_results.getD (i.val) firstAdvance.res

theorem advance_computed (i : Fin 15) :
    pathRun {} ShrincsMachine.keygenImage (nextPc i) 5 4788 (advanceEntry i) = some (advance i) := by
  fin_cases i
  · exact advance_run_0
  · exact advance_run_1
  · exact advance_run_2
  · exact advance_run_3
  · exact advance_run_4
  · exact advance_run_5
  · exact advance_run_6
  · exact advance_run_7
  · exact advance_run_8
  · exact advance_run_9
  · exact advance_run_10
  · exact advance_run_11
  · exact advance_run_12
  · exact advance_run_13
  · exact advance_run_14

theorem advance_steps (s : MachineState) (i : Fin 15) :
    Steps ShrincsMachine.keygenImage ((advanceEntry i).toState s 4788) 4 4 ((advance i).toState s) := by
  have ho : (advance i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.keygenImage (nextPc i) s _ _ _ _
    (advance_computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (advance i).steps = 4 ∧ (advance i).cycles = 4 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

private theorem entry_eq (s : MachineState) (hp : s.pc = 4740) (hsp : s.getReg .x2 = 16770000) :
    entry.toState s 4740 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem advance_entry_eq (s : MachineState) (i : Fin 15) (hp : s.pc = 4788)
    (hsp : s.getReg .x2 = 16770000) (hc : s.getReg .x23 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x20 = 15) : (advanceEntry i).toState s 4788 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hc.symm | exact hl.symm | rfl
  · exact hp.symm

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  ShrincsKeygenChainHelper.returned (callHash.res.toState s) a

def next (s : MachineState) (i : Fin 15) (a : BitVec 256) : MachineState :=
  (advance i).toState (returned s a)

theorem execute_step (s : MachineState) (i : Fin 15) (hp : s.pc = 4740)
    (hsp : s.getReg .x2 = 16770000) (hc : s.getReg .x23 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x20 = 15) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+807) s = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput (ShrincsKeygenChainHelper.frame.res.toState (callHash.res.toState s)))
      (fun r : Execution => r.charge 1106 1) <$>
        execute ShrincsMachine.keygenImage fuel (next s i answer)) := by
  have hcall := (call_steps s).execute (fuel+795)
  rw [entry_eq s hp hsp] at hcall
  have hh := ShrincsKeygenChainHelper.execute_helper (callHash.res.toState s) (fuel+4)
  rw [helper_entry] at hh
  have ha (a : BitVec 256) := (advance_steps (returned s a) i).execute fuel
  have he (a : BitVec 256) : (advanceEntry i).toState (returned s a) 4788 = returned s a := by
    apply advance_entry_eq
    · rfl
    · rfl
    · exact (ShrincsKeygenChainHelper.returned_counter _ a).trans hc
    · exact (ShrincsKeygenChainHelper.returned_limit _ a).trans hl
  simp only [he] at ha
  rw [show fuel+807 = (fuel+795)+12 by omega, hcall,
    show fuel+795 = (fuel+4)+791 by omega, hh]
  change (fun r : Execution => r.charge 12 0) <$> (do
    let answer ← OracleSpec.query (spec := HashSpec)
      (hashInput (ShrincsKeygenChainHelper.frame.res.toState (callHash.res.toState s)))
    (fun r : Execution => r.charge 1090 1) <$>
      execute ShrincsMachine.keygenImage (fuel+4) (returned s answer) : OracleComp HashSpec Execution) = _
  simp only [ha, map_bind, Functor.map_map, charge_charge]
  rfl

theorem next_counter (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).getReg .x23 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).pc = nextPc i := by
  fin_cases i <;> rfl

theorem next_stack (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).getReg .x2 = 16770000 := by
  fin_cases i <;> rfl

theorem next_limit (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (next s i a).getReg .x20 = 15 := by
  fin_cases i <;> rfl

end ShrincsGolfCandidate.ShrincsKeygenChainStep
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainStep.execute_step
