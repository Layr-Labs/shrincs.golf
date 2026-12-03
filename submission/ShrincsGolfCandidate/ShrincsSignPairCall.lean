import ShrincsGolfCandidate.ShrincsSignXmssRightCall
import ShrincsGolfCandidate.ShrincsSignSecretHelper
import ShrincsGolfCandidate.ShrincsKeygenPairCall

/-! Store both signing XMSS child nodes and call their parent hash. -/
namespace ShrincsGolfCandidate.ShrincsSignPairCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsKeygenPairCall (storedExpr storedExpr_eval)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (depth : Fin 10) : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth))) }
shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry ⟨9, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res,
  result_run_5.res,
  result_run_6.res,
  result_run_7.res,
  result_run_8.res,
  result_run_9.res]

def result (depth : Fin 10) : Result :=
  result_results.getD (depth.val) firstCall.res

theorem computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 7832 100 8640 (entry depth) = some (result depth) := by
  fin_cases depth
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4
  · exact result_run_5
  · exact result_run_6
  · exact result_run_7
  · exact result_run_8
  · exact result_run_9

theorem call_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((entry depth).toState s 8640) 73 73 ((result depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 0) (result 0)
      (computed 0) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 1) (result 1)
      (computed 1) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 2) (result 2)
      (computed 2) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 3) (result 3)
      (computed 3) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 4) (result 4)
      (computed 4) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 5) (result 5)
      (computed 5) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 6) (result 6)
      (computed 6) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 7) (result 7)
      (computed 7) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 8) (result 8)
      (computed 8) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 100 8640 (entry 9) (result 9)
      (computed 9) ((Oblig.all_iff s []).mp True.intro)).1

def payloadReg (i : Fin 4) : Reg :=
  match i.val with
  | 0 => .x22
  | 1 => .x19
  | 2 => .x10
  | _ => .x11

theorem read_payload (depth : Fin 10) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth+32+8*i.val)⟩ (result depth).st.mem =
      some (storedExpr (BitVec.ofNat 64 (stack depth+32+8*i.val)) (payloadReg i), []) := by
  fin_cases depth <;> fin_cases i <;> rfl

theorem stored_payload (s : MachineState) (depth : Fin 10) (i : Fin 4) :
    ((result depth).toState s).getMem (BitVec.ofNat 64 (stack depth+32+8*i.val)) =
      s.getReg (payloadReg i) := by
  have h := Result.toState_getMem_of_read (result depth) s (read_payload depth i) (by simp [Oblig.all])
  change ((result depth).toState s).getMem (BitVec.ofNat 64 (stack depth+32+8*i.val)) =
    (storedExpr (BitVec.ofNat 64 (stack depth+32+8*i.val)) (payloadReg i)).eval s at h
  rw [h, storedExpr_eval]

theorem helper_arguments (s : MachineState) (depth : Fin 10) :
    ((result depth).toState s).pc = 7832 ∧
    ((result depth).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth) ∧
    ((result depth).toState s).getReg .x1 = 9248 ∧
    ((result depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth+608) ∧
    ((result depth).toState s).getReg .x11 = BitVec.ofNat 64 (stack depth+32) ∧
    ((result depth).toState s).getReg .x12 = 32 ∧
    ((result depth).toState s).getReg .x13 = 0 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignPairCall
#print axioms ShrincsGolfCandidate.ShrincsSignPairCall.call_steps
#print axioms ShrincsGolfCandidate.ShrincsSignPairCall.stored_payload
