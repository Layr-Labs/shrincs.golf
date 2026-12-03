import ShrincsGolfCandidate.ShrincsKeygenRightCall

/-! Internal-node hashing at each of the nine key-generation tree heights. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def stack (height : Fin 9) : Nat := 16770720+720*height.val

def entry (height : Fin 9) : SymState :=
  let regs := (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack height)))).set .x1 (.c 4992)
  let regs := regs.set .x10 (.c (BitVec.ofNat 64 (stack height+616)))
  let regs := regs.set .x11 (.c (BitVec.ofNat 64 (stack height+40)))
  let regs := (regs.set .x12 (.c 32)).set .x13 (.c 0)
  { SymState.init with regs := regs }

shrincs_block frame0 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨0, by decide⟩)
shrincs_block frame1 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨1, by decide⟩)
shrincs_block frame2 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨2, by decide⟩)
shrincs_block frame3 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨3, by decide⟩)
shrincs_block frame4 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨4, by decide⟩)
shrincs_block frame5 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨5, by decide⟩)
shrincs_block frame6 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨6, by decide⟩)
shrincs_block frame7 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨7, by decide⟩)
shrincs_block frame8 := pathRun {} ShrincsMachine.keygenImage 0 2000 5036 (entry ⟨8, by decide⟩)

def frame (height : Fin 9) : Result :=
  match height.val with
  | 0 => frame0.res
  | 1 => frame1.res
  | 2 => frame2.res
  | 3 => frame3.res
  | 4 => frame4.res
  | 5 => frame5.res
  | 6 => frame6.res
  | 7 => frame7.res
  | _ => frame8.res

theorem frame_steps (s : MachineState) (height : Fin 9) :
    Steps ShrincsMachine.keygenImage ((entry height).toState s 5036)
      740 740 ((frame height).toState s) := by
  fin_cases height
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame0
      (by simp [frame0.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame1
      (by simp [frame1.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame2
      (by simp [frame2.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame3
      (by simp [frame3.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame4
      (by simp [frame4.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame5
      (by simp [frame5.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame6
      (by simp [frame6.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame7
      (by simp [frame7.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame8
      (by simp [frame8.res, Oblig.holds])).1

theorem frame_fetch (s : MachineState) (height : Fin 9) :
    fetch ShrincsMachine.keygenImage ((frame height).toState s) = some (.base .ECALL) := by
  fin_cases height
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame0
      (by simp [frame0.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame1
      (by simp [frame1.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame2
      (by simp [frame2.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame3
      (by simp [frame3.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame4
      (by simp [frame4.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame5
      (by simp [frame5.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame6
      (by simp [frame6.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame7
      (by simp [frame7.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _ frame8
      (by simp [frame8.res, Oblig.holds])).2.2 rfl

theorem execute_frame_hash (s : MachineState) (height : Fin 9) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+741) ((entry height).toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame height).toState s))
      (fun r : Execution => r.charge 1040 1) <$>
        execute ShrincsMachine.keygenImage fuel (writeHash ((frame height).toState s) answer)) := by
  have h0 : ((frame height).toState s).getReg .x5 = 0 := by fin_cases height <;> rfl
  have hv : hashArgumentsValid ((frame height).toState s) = true := by
    have h10 : ((frame height).toState s).getReg .x10 = BitVec.ofNat 64 (stack height-648) := by
      fin_cases height <;> rfl
    have h11 : ((frame height).toState s).getReg .x11 = 64 := by fin_cases height <;> rfl
    have h12 : ((frame height).toState s).getReg .x12 = BitVec.ofNat 64 (stack height-680) := by
      fin_cases height <;> rfl
    simp only [hashArgumentsValid, h10, h11, h12]
    fin_cases height <;> decide
  have hb : (hashInput ((frame height).toState s)).blocks = 1 := by
    have h11 : ((frame height).toState s).getReg .x11 = 64 := by fin_cases height <;> rfl
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+741 = (fuel+1)+740 by omega, (frame_steps s height).execute,
    execute_hash _ (frame_fetch s height) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returnEntry (height : Fin 9) : SymState :=
  let regs := (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack height-1312)))).set .x1 (.c 4992)
  { SymState.init with regs := regs }
shrincs_block firstReturn := pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry 0)
-- Each case of `returnNode` is executed once; `returnNode` only looks the results up.
shrincs_block returnNode_run_0 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨0, by decide⟩)
shrincs_block returnNode_run_1 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨1, by decide⟩)
shrincs_block returnNode_run_2 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨2, by decide⟩)
shrincs_block returnNode_run_3 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨3, by decide⟩)
shrincs_block returnNode_run_4 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨4, by decide⟩)
shrincs_block returnNode_run_5 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨5, by decide⟩)
shrincs_block returnNode_run_6 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨6, by decide⟩)
shrincs_block returnNode_run_7 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨7, by decide⟩)
shrincs_block returnNode_run_8 :=
  pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry ⟨8, by decide⟩)

def returnNode_results : List Result := [
  returnNode_run_0.res,
  returnNode_run_1.res,
  returnNode_run_2.res,
  returnNode_run_3.res,
  returnNode_run_4.res,
  returnNode_run_5.res,
  returnNode_run_6.res,
  returnNode_run_7.res,
  returnNode_run_8.res]

def returnNode (height : Fin 9) : Result :=
  returnNode_results.getD (height.val) firstReturn.res

theorem return_computed (height : Fin 9) :
    pathRun {} ShrincsMachine.keygenImage 4992 300 5496 (returnEntry height) = some (returnNode height) := by
  fin_cases height
  · exact returnNode_run_0
  · exact returnNode_run_1
  · exact returnNode_run_2
  · exact returnNode_run_3
  · exact returnNode_run_4
  · exact returnNode_run_5
  · exact returnNode_run_6
  · exact returnNode_run_7
  · exact returnNode_run_8

def afterHash (height : Fin 9) (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash ((frame height).toState s) a
def returned (height : Fin 9) (s : MachineState) (a : BitVec 256) : MachineState :=
  (returnNode height).toState (afterHash height s a)

private theorem return_entry_eq (s : MachineState) (height : Fin 9) (hp : s.pc = 5496)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack height-1312)) (hr : s.getReg .x1 = 4992) :
    (returnEntry height).toState s 5496 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem after_entry (height : Fin 9) (s : MachineState) (a : BitVec 256) :
    (returnEntry height).toState (afterHash height s a) 5496 = afterHash height s a := by
  apply return_entry_eq <;> fin_cases height <;> rfl

theorem execute_return (height : Fin 9) (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+210) (afterHash height s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsMachine.keygenImage fuel (returned height s a) := by
  have ho : (returnNode height).obligs (afterHash height s a) := by fin_cases height <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.keygenImage 4992 (afterHash height s a) _ _ _ _
    (return_computed height) ((Oblig.all_iff _ _).mp ho)).1
  have hn : (returnNode height).steps = 210 ∧ (returnNode height).cycles = 210 := by
    fin_cases height <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2, after_entry] at h
  exact h.execute fuel

theorem execute_helper (height : Fin 9) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+951) ((entry height).toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame height).toState s))
      (fun r : Execution => r.charge 1250 1) <$>
        execute ShrincsMachine.keygenImage fuel (returned height s answer)) := by
  rw [show fuel+951 = (fuel+210)+741 by omega, execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame height).toState s))
    (fun r : Execution => r.charge 1040 1) <$>
      execute ShrincsMachine.keygenImage (fuel+210) (afterHash height s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsKeygenPairHelper
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairHelper.execute_helper
