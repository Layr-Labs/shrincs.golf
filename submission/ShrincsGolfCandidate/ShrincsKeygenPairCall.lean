import ShrincsGolfCandidate.ShrincsKeygenPairHelper

/-! Frame the left and right child nodes for their parent hash. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (height : Fin 9) : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack height))) }
shrincs_block firstCall := pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry ⟨8, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res,
  result_run_5.res,
  result_run_6.res,
  result_run_7.res,
  result_run_8.res]

def result (height : Fin 9) : Result :=
  result_results.getD (height.val) firstCall.res

theorem computed (height : Fin 9) :
    pathRun {} ShrincsMachine.keygenImage 5036 100 4372 (entry height) = some (result height) := by
  fin_cases height
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4
  · exact result_run_5
  · exact result_run_6
  · exact result_run_7
  · exact result_run_8

theorem call_steps (s : MachineState) (height : Fin 9) :
    Steps ShrincsMachine.keygenImage ((entry height).toState s 4372) 74 74 ((result height).toState s) := by
  have ho : (result height).obligs s := by fin_cases height <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.keygenImage 5036 s _ _ _ _
    (computed height) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result height).steps = 74 ∧ (result height).cycles = 74 := by
    fin_cases height <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

def payloadReg (i : Fin 4) : Reg :=
  match i.val with
  | 0 => .x20
  | 1 => .x9
  | 2 => .x10
  | _ => .x11

def storedExpr (addr : Word) (r : Reg) : E :=
  (E.bin (.st .b 7) (E.bin (.st .b 0) (E.bin (.st .b 6) (E.bin (.st .b 5) (E.bin (.st .b 4) (E.bin (.st .b 3) (E.bin (.st .b 2) (E.bin (.st .b 1) (.ld (.c addr)) (.bin .srl (.reg r) (.c 8))) (.bin .srl (.reg r) (.c 16))) (.bin .srl (.reg r) (.c 24))) (.bin .srl (.reg r) (.c 32))) (.bin .srl (.reg r) (.c 40))) (.bin .srl (.reg r) (.c 48))) (.reg r)) (.bin .srl (.reg r) (.c 56)))

theorem storedExpr_eval (s : MachineState) (addr : Word) (r : Reg) :
    (storedExpr addr r).eval s = s.getReg r := by
  norm_num [storedExpr, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem read_payload (height : Fin 9) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack height+40+8*i.val)⟩ (result height).st.mem =
      some (storedExpr (BitVec.ofNat 64 (stack height+40+8*i.val)) (payloadReg i), []) := by
  fin_cases height <;> fin_cases i <;> rfl

theorem stored_payload (s : MachineState) (height : Fin 9) (i : Fin 4) :
    ((result height).toState s).getMem (BitVec.ofNat 64 (stack height+40+8*i.val)) =
      s.getReg (payloadReg i) := by
  have h := Result.toState_getMem_of_read (result height) s (read_payload height i) (by simp [Oblig.all])
  change ((result height).toState s).getMem (BitVec.ofNat 64 (stack height+40+8*i.val)) =
    (storedExpr (BitVec.ofNat 64 (stack height+40+8*i.val)) (payloadReg i)).eval s at h
  rw [h, storedExpr_eval]

theorem helper_entry (s : MachineState) (height : Fin 9) :
    (ShrincsKeygenPairHelper.entry height).toState ((result height).toState s) 5036 =
      (result height).toState s := by
  fin_cases height <;> apply MachineState.ext' <;> try rfl
  all_goals funext r; cases r <;> rfl

end ShrincsGolfCandidate.ShrincsKeygenPairCall
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairCall.call_steps
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairCall.stored_payload
