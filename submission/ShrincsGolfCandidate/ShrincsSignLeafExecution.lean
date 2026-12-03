import ShrincsGolfCandidate.ShrincsSignCompressHelper
import ShrincsGolfCandidate.ShrincsSignXmssEpilogue

/-! Complete execution of one signing XMSS leaf, including endpoint compression and return. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignCompressHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def callEntry (depth : Fin 10) : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth))) }
shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry 0)
-- Each case of `callCompress` is executed once; `callCompress` only looks the results up.
shrincs_block callCompress_run_0 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨0, by decide⟩)
shrincs_block callCompress_run_1 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨1, by decide⟩)
shrincs_block callCompress_run_2 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨2, by decide⟩)
shrincs_block callCompress_run_3 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨3, by decide⟩)
shrincs_block callCompress_run_4 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨4, by decide⟩)
shrincs_block callCompress_run_5 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨5, by decide⟩)
shrincs_block callCompress_run_6 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨6, by decide⟩)
shrincs_block callCompress_run_7 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨7, by decide⟩)
shrincs_block callCompress_run_8 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨8, by decide⟩)
shrincs_block callCompress_run_9 :=
  pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry ⟨9, by decide⟩)

def callCompress_results : List Result := [
  callCompress_run_0.res,
  callCompress_run_1.res,
  callCompress_run_2.res,
  callCompress_run_3.res,
  callCompress_run_4.res,
  callCompress_run_5.res,
  callCompress_run_6.res,
  callCompress_run_7.res,
  callCompress_run_8.res,
  callCompress_run_9.res]

def callCompress (depth : Fin 10) : Result :=
  callCompress_results.getD (depth.val) firstCall.res

theorem call_computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 7832 20 9200 (callEntry depth) = some (callCompress depth) := by
  fin_cases depth
  · exact callCompress_run_0
  · exact callCompress_run_1
  · exact callCompress_run_2
  · exact callCompress_run_3
  · exact callCompress_run_4
  · exact callCompress_run_5
  · exact callCompress_run_6
  · exact callCompress_run_7
  · exact callCompress_run_8
  · exact callCompress_run_9

theorem call_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((callEntry depth).toState s 9200) 12 12 ((callCompress depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 0) (callCompress 0)
      (call_computed 0) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 1) (callCompress 1)
      (call_computed 1) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 2) (callCompress 2)
      (call_computed 2) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 3) (callCompress 3)
      (call_computed 3) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 4) (callCompress 4)
      (call_computed 4) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 5) (callCompress 5)
      (call_computed 5) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 6) (callCompress 6)
      (call_computed 6) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 7) (callCompress 7)
      (call_computed 7) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 8) (callCompress 8)
      (call_computed 8) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 9200 (callEntry 9) (callCompress 9)
      (call_computed 9) ((Oblig.all_iff s []).mp True.intro)).1

private theorem call_entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 9200)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) : (callEntry depth).toState s 9200 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem helper_entry (s : MachineState) (depth : Fin 10) :
    (ShrincsSignCompressHelper.entry depth).toState ((callCompress depth).toState s) 7832 =
      (callCompress depth).toState s := by
  fin_cases depth <;> apply MachineState.ext' <;> try rfl
  all_goals funext r; cases r <;> rfl

def answer (hash : Hash) (depth : Fin 10) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsSignCompressHelper.frame depth).toState ((callCompress depth).toState s))))
def compressResult (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignCompressHelper.returned depth ((callCompress depth).toState s) (answer hash depth s)
def compressed (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  compressResult hash depth (ShrincsSignLeafChains.result hash depth s)

theorem execute_compress (hash : Hash) (depth : Fin 10) (s : MachineState) (hp : s.pc = 9200)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+7971) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (compressResult hash depth s))).charge 10970 10 := by
  have hc := (call_steps s depth).execute (fuel+7959)
  rw [call_entry_eq s depth hp hsp] at hc
  have hh := ShrincsSignCompressHelper.execute_helper depth ((callCompress depth).toState s) fuel
  rw [helper_entry] at hh
  rw [show fuel+7971 = (fuel+7959)+12 by omega, hc, evalWithAnswerFn_map, hh]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rfl

theorem execute_compressed (hash : Hash) (depth : Fin 10) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+461066)
      ((ShrincsSignXmssDescent.entry depth 0).toState s 8512)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (compressed hash depth s))).charge 631505 570 := by
  unfold compressed
  rw [show fuel+461066 = (fuel+7971)+453095 by omega,
    ShrincsSignLeafChains.execute_chains hash depth s (fuel+7971),
    execute_compress hash depth (ShrincsSignLeafChains.result hash depth s)
      (ShrincsSignLeafChains.exit_pc hash depth s) (ShrincsSignLeafChains.final_invariant hash depth s).stack fuel,
    charge_charge]

theorem compress_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (compressResult hash depth s).pc = 9248 := by fin_cases depth <;> rfl

theorem compress_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (compressResult hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) := by fin_cases depth <;> rfl

def result (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignXmssEpilogue.epilogue.res.toState (compressed hash depth s)

theorem execute_leaf (hash : Hash) (depth : Fin 10) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+461078)
      ((ShrincsSignXmssDescent.entry depth 0).toState s 8512)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge 631517 570 := by
  unfold result
  rw [show fuel+461078 = (fuel+12)+461066 by omega, execute_compressed hash depth s (fuel+12),
    (ShrincsSignXmssEpilogue.steps (compressed hash depth s) depth (compress_pc hash depth _)
      (compress_stack hash depth _)).execute fuel, evalWithAnswerFn_map, charge_charge]

end ShrincsGolfCandidate.ShrincsSignLeafExecution
#print axioms ShrincsGolfCandidate.ShrincsSignLeafExecution.execute_leaf
