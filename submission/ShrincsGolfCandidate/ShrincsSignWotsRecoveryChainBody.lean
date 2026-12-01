import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainLoop

/-! Recover a WOTS endpoint from any valid starting digit. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainBody
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def entry (d : Fin 16) : SymState :=
  let regs := RegFile.init.set .x12 (.c 14)
  { SymState.init with regs := regs.set .x25 (.c (BitVec.ofNat 64 d.val)) }
def stop (d : Fin 16) : Word := if d.val = 15 then 6960 else 7136
shrincs_block first := pathRun {} ShrincsMachine.signImage 7136 1 7132 (entry 0)
-- Each case of `branch` is executed once; `branch` only looks the results up.
shrincs_block branch_run_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 1 7132 (entry ⟨0, by decide⟩)
shrincs_block branch_run_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 1 7132 (entry ⟨1, by decide⟩)
shrincs_block branch_run_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 1 7132 (entry ⟨2, by decide⟩)
shrincs_block branch_run_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 1 7132 (entry ⟨3, by decide⟩)
shrincs_block branch_run_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 1 7132 (entry ⟨4, by decide⟩)
shrincs_block branch_run_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 1 7132 (entry ⟨5, by decide⟩)
shrincs_block branch_run_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 1 7132 (entry ⟨6, by decide⟩)
shrincs_block branch_run_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 1 7132 (entry ⟨7, by decide⟩)
shrincs_block branch_run_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 1 7132 (entry ⟨8, by decide⟩)
shrincs_block branch_run_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 1 7132 (entry ⟨9, by decide⟩)
shrincs_block branch_run_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 1 7132 (entry ⟨10, by decide⟩)
shrincs_block branch_run_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 1 7132 (entry ⟨11, by decide⟩)
shrincs_block branch_run_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 1 7132 (entry ⟨12, by decide⟩)
shrincs_block branch_run_13 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨13, by decide⟩) 1 7132 (entry ⟨13, by decide⟩)
shrincs_block branch_run_14 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨14, by decide⟩) 1 7132 (entry ⟨14, by decide⟩)
shrincs_block branch_run_15 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨15, by decide⟩) 1 7132 (entry ⟨15, by decide⟩)

def branch_results : List Result := [
  branch_run_0.res,
  branch_run_1.res,
  branch_run_2.res,
  branch_run_3.res,
  branch_run_4.res,
  branch_run_5.res,
  branch_run_6.res,
  branch_run_7.res,
  branch_run_8.res,
  branch_run_9.res,
  branch_run_10.res,
  branch_run_11.res,
  branch_run_12.res,
  branch_run_13.res,
  branch_run_14.res,
  branch_run_15.res]

def branch (d : Fin 16) : Result :=
  branch_results.getD (d.val) first.res

theorem computed (d : Fin 16) :
    pathRun {} ShrincsMachine.signImage (stop d) 1 7132 (entry d) = some (branch d) := by
  fin_cases d
  · exact branch_run_0
  · exact branch_run_1
  · exact branch_run_2
  · exact branch_run_3
  · exact branch_run_4
  · exact branch_run_5
  · exact branch_run_6
  · exact branch_run_7
  · exact branch_run_8
  · exact branch_run_9
  · exact branch_run_10
  · exact branch_run_11
  · exact branch_run_12
  · exact branch_run_13
  · exact branch_run_14
  · exact branch_run_15

theorem branch_steps (s : MachineState) (d : Fin 16) :
    Steps ShrincsMachine.signImage ((entry d).toState s 7132) 1 1 ((branch d).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop d) s _ _ _ _ (computed d)
    ((Oblig.all_iff s (branch d).st.obl).mp (by fin_cases d <;> exact True.intro))).1
  have hc : (branch d).steps = 1 ∧ (branch d).cycles = 1 := by
    fin_cases d <;> exact ⟨rfl,rfl⟩
  exact h.of_eq hc.1 hc.2

theorem branch_pc (s : MachineState) (d : Fin 16) : ((branch d).toState s).pc = stop d := by
  fin_cases d <;> rfl

theorem entry_eq (s : MachineState) (d : Fin 16) (hp : s.pc = 7132)
    (hd : s.getReg .x25 = BitVec.ofNat 64 d.val) (ht : s.getReg .x12 = 14) :
    (entry d).toState s 7132 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hd.symm | exact ht.symm | rfl
  · exact hp.symm

def exitCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 776 |>.take 1
shrincs_block exitChain := symRun {} exitCode 7200 1
private theorem exit_steps (s : MachineState) (hp : s.pc = 7200) :
    Steps ShrincsMachine.signImage s 1 1 (exitChain.res.toState s) := by
  apply symRun_sound exitChain (by unfold CodeAt exitCode; decide) s hp
  exact True.intro

def completed (hash : Hash) (s : MachineState) (d : Fin 16) : MachineState :=
  ShrincsSignWotsRecoveryChainLoop.run hash (15-d.val) ((branch d).toState s)
def result (hash : Hash) (s : MachineState) (d : Fin 16) : MachineState :=
  if d.val = 15 then (branch d).toState s else exitChain.res.toState (completed hash s d)
def steps (d : Fin 16) : Nat := if d.val = 15 then 1 else 807*(15-d.val)+2
def cycles (d : Fin 16) : Nat := if d.val = 15 then 1 else 1106*(15-d.val)+2

theorem bounds (d : Fin 16) : steps d ≤ 12107 ∧ cycles d ≤ 16592 := by
  have := d.isLt
  unfold steps cycles
  split <;> constructor <;> omega

theorem initial_invariant (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x27 = 15) :
    ShrincsSignWotsRecoveryChainLoop.Invariant d.val 15 ((branch d).toState s) := by
  constructor
  · fin_cases d <;> exact hsp
  · fin_cases d <;> rfl
  · fin_cases d <;> exact hl

theorem result_pc (hash : Hash) (s : MachineState) (d : Fin 16) :
    (result hash s d).pc = 6960 := by
  unfold result
  split
  · rename_i h
    rw [branch_pc]
    exact if_pos h
  · rfl

theorem execute_body (hash : Hash) (s : MachineState) (d : Fin 16)
    (hp : s.pc = 7132) (hd : s.getReg .x25 = BitVec.ofNat 64 d.val)
    (ht : s.getReg .x12 = 14) (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x27 = 15)
    (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+steps d) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s d))).charge
        (cycles d) (15-d.val) := by
  have hs (f : Nat) := (branch_steps s d).execute f
  rw [entry_eq s d hp hd ht] at hs
  by_cases hz : d.val = 15
  · simp only [steps, cycles, result, hz, if_true, Nat.sub_self, hs, evalWithAnswerFn_map]
  · have hi := initial_invariant s d hsp hl
    have hb : ((branch d).toState s).pc = 7136 := by
      rw [branch_pc]; exact if_neg hz
    have hc := ShrincsSignWotsRecoveryChainLoop.execute_loop hash ((branch d).toState s)
      (15-d.val) d.val 15 (by have := d.isLt; omega) hi hb (fuel+1)
    have hx : (completed hash s d).pc = 7200 := by
      have hh := ShrincsSignWotsRecoveryChainLoop.pc hash ((branch d).toState s)
        (15-d.val) d.val 15 (by have := d.isLt; omega) (by have := d.isLt; omega) hi
      change (ShrincsSignWotsRecoveryChainLoop.run hash (15-d.val) ((branch d).toState s)).pc =
        (if d.val+(15-d.val) = 15 then 7200 else 7136) at hh
      simpa only [completed, show d.val+(15-d.val) = 15 by have := d.isLt; omega, if_true] using hh
    simp only [steps, cycles, result, hz, if_false]
    rw [show fuel+(807*(15-d.val)+2) = ((fuel+1)+807*(15-d.val))+1 by omega, hs]
    simp only [evalWithAnswerFn_map]
    rw [hc]
    change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1)
      (completed hash s d))).charge (1106*(15-d.val)) (15-d.val)).charge 1 0 = _
    rw [(exit_steps (completed hash s d) hx).execute]
    simp only [evalWithAnswerFn_map, charge_charge, Nat.zero_add, Nat.add_zero]
    congr 1
    omega

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainBody
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainBody.execute_body
