import ShrincsGolfCandidate.ShrincsSignLeafEntry

/-! Repeated WOTS chain hashing in signing XMSS leaves. -/
namespace ShrincsGolfCandidate.ShrincsSignChainHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def stack (depth : Fin 10) : Nat := 16775408-720*depth.val

def entry (depth : Fin 10) : SymState :=
  let regs := (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth)))).set .x1 (.c 6772)
  let regs := regs.set .x10 (.c (BitVec.ofNat 64 (stack depth+608)))
  let regs := regs.set .x11 (.c (BitVec.ofNat 64 (stack depth+592)))
  let regs := (regs.set .x12 (.c 16)).set .x13 (.c 0)
  { SymState.init with regs := regs }

shrincs_block frame0 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨0, by decide⟩)
shrincs_block frame1 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨1, by decide⟩)
shrincs_block frame2 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨2, by decide⟩)
shrincs_block frame3 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨3, by decide⟩)
shrincs_block frame4 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨4, by decide⟩)
shrincs_block frame5 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨5, by decide⟩)
shrincs_block frame6 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨6, by decide⟩)
shrincs_block frame7 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨7, by decide⟩)
shrincs_block frame8 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨8, by decide⟩)

shrincs_block frame9 := pathRun {} ShrincsMachine.signImage 0 2000 6164 (entry ⟨9, by decide⟩)

def frame (depth : Fin 10) : Result :=
  match depth.val with
  | 0 => frame0.res
  | 1 => frame1.res
  | 2 => frame2.res
  | 3 => frame3.res
  | 4 => frame4.res
  | 5 => frame5.res
  | 6 => frame6.res
  | 7 => frame7.res
  | 8 => frame8.res
  | _ => frame9.res

theorem frame_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((entry depth).toState s 6164)
      580 580 ((frame depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame0
      (by simp [frame0.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame1
      (by simp [frame1.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame2
      (by simp [frame2.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame3
      (by simp [frame3.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame4
      (by simp [frame4.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame5
      (by simp [frame5.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame6
      (by simp [frame6.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame7
      (by simp [frame7.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame8
      (by simp [frame8.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame9
      (by simp [frame9.res, Oblig.holds])).1

theorem frame_fetch (s : MachineState) (depth : Fin 10) :
    fetch ShrincsMachine.signImage ((frame depth).toState s) = some (.base .ECALL) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame0
      (by simp [frame0.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame1
      (by simp [frame1.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame2
      (by simp [frame2.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame3
      (by simp [frame3.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame4
      (by simp [frame4.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame5
      (by simp [frame5.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame6
      (by simp [frame6.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame7
      (by simp [frame7.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame8
      (by simp [frame8.res, Oblig.holds])).2.2 rfl
  · exact (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame9
      (by simp [frame9.res, Oblig.holds])).2.2 rfl

theorem execute_frame_hash (s : MachineState) (depth : Fin 10) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+581) ((entry depth).toState s 6164) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame depth).toState s))
      (fun r : Execution => r.charge 880 1) <$>
        execute ShrincsMachine.signImage fuel (writeHash ((frame depth).toState s) answer)) := by
  have h0 : ((frame depth).toState s).getReg .x5 = 0 := by fin_cases depth <;> rfl
  have hv : hashArgumentsValid ((frame depth).toState s) = true := by
    have h10 : ((frame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
      fin_cases depth <;> rfl
    have h11 : ((frame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
    have h12 : ((frame depth).toState s).getReg .x12 = BitVec.ofNat 64 (stack depth-680) := by
      fin_cases depth <;> rfl
    simp only [hashArgumentsValid, h10, h11, h12]
    fin_cases depth <;> decide
  have hb : (hashInput ((frame depth).toState s)).blocks = 1 := by
    have h11 : ((frame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+581 = (fuel+1)+580 by omega, (frame_steps s depth).execute,
    execute_hash _ (frame_fetch s depth) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returnEntry (depth : Fin 10) : SymState :=
  let regs := (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth)))).set .x1 (.c 6772)
  { SymState.init with regs := regs }
shrincs_block firstReturn := pathRun {} ShrincsMachine.signImage 6772 300 6448 (returnEntry 0)
def returnNode (depth : Fin 10) : Result :=
  (pathRun {} ShrincsMachine.signImage 6772 300 6448 (returnEntry depth)).getD firstReturn.res

theorem return_computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 6772 300 6448 (returnEntry depth) = some (returnNode depth) := by
  fin_cases depth <;> rfl

def afterHash (depth : Fin 10) (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash ((frame depth).toState s) a
def returned (depth : Fin 10) (s : MachineState) (a : BitVec 256) : MachineState :=
  (returnNode depth).toState (afterHash depth s a)

private theorem return_entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 6448)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (hr : s.getReg .x1 = 6772) :
    (returnEntry depth).toState s 6448 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem after_entry (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returnEntry depth).toState (afterHash depth s a) 6448 = afterHash depth s a := by
  apply return_entry_eq <;> fin_cases depth <;> rfl

theorem return_obl (depth : Fin 10) : (returnNode depth).st.obl = [] := by
  fin_cases depth <;> rfl

theorem return_counts (depth : Fin 10) :
    (returnNode depth).steps = 210 ∧ (returnNode depth).cycles = 210 := by
  fin_cases depth <;> exact ⟨rfl, rfl⟩

theorem return_steps (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    Steps ShrincsMachine.signImage ((returnEntry depth).toState (afterHash depth s a) 6448)
      210 210 (returned depth s a) := by
  have ho : ∀ o ∈ (returnNode depth).st.obl, o.holds (afterHash depth s a) := by
    rw [return_obl]; simp
  have h := (pathRun_sound {} ShrincsMachine.signImage 6772 (afterHash depth s a) _ _ _ _
    (return_computed depth) ho).1
  rw [(return_counts depth).1, (return_counts depth).2] at h
  exact h

theorem execute_return (depth : Fin 10) (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+210) (afterHash depth s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsMachine.signImage fuel (returned depth s a) := by
  have h := return_steps depth s a
  rw [after_entry] at h
  exact h.execute fuel

theorem execute_helper (depth : Fin 10) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+791) ((entry depth).toState s 6164) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame depth).toState s))
      (fun r : Execution => r.charge 1090 1) <$>
        execute ShrincsMachine.signImage fuel (returned depth s answer)) := by
  rw [show fuel+791 = (fuel+210)+581 by omega, execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame depth).toState s))
    (fun r : Execution => r.charge 880 1) <$>
      execute ShrincsMachine.signImage (fuel+210) (afterHash depth s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

theorem returned_counter (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x24 = s.getReg .x24 := by
  fin_cases depth <;> rfl

theorem returned_limit (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x21 = s.getReg .x21 := by
  fin_cases depth <;> rfl

theorem returned_stack (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x2 = BitVec.ofNat 64 (stack depth) := by
  fin_cases depth <;> rfl

theorem returned_pc (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).pc = 6772 := by
  fin_cases depth <;> rfl

end ShrincsGolfCandidate.ShrincsSignChainHelper
#print axioms ShrincsGolfCandidate.ShrincsSignChainHelper.execute_helper
