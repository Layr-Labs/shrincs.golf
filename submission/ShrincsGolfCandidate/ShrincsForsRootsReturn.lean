import ShrincsGolfCandidate.ShrincsForsRootsHelper

/-! Return of the compressed FORS root from the hash helper. -/
namespace ShrincsGolfCandidate.ShrincsForsRootsReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16774976)).set .x1 (.c 5196) }
shrincs_block returnNode := pathRun {} ShrincsMachine.verifyImage 5196 300 7368 entry

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsForsRootsHelper.frame.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

private theorem entry_eq (s : MachineState) (hp : s.pc = 7368)
    (hsp : s.getReg .x2 = 16774976) (hr : s.getReg .x1 = 5196) :
    entry.toState s 7368 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem execute_return (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+210) (afterHash s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsMachine.verifyImage fuel (returned s a) := by
  have hs : Steps ShrincsMachine.verifyImage (entry.toState (afterHash s a) 7368)
      210 210 (returned s a) :=
    (pathRun_sound {} ShrincsMachine.verifyImage 5196 (afterHash s a) _ _ _ _ returnNode
      (by simp [returnNode.res, Oblig.holds])).1
  have he := hs.execute fuel
  rw [entry_eq _ rfl rfl rfl] at he
  exact he

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+2615) (ShrincsForsRootsHelper.entry.toState s 6908) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput (ShrincsForsRootsHelper.frame.res.toState s))
      (fun r : Execution => r.charge 3514 3) <$>
        execute ShrincsMachine.verifyImage fuel (returned s answer)) := by
  rw [show fuel+2615 = (fuel+210)+2405 by omega, ShrincsForsRootsHelper.execute_frame_hash]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec)
      (hashInput (ShrincsForsRootsHelper.frame.res.toState s))
    (fun r : Execution => r.charge 3304 3) <$>
      execute ShrincsMachine.verifyImage (fuel+210) (afterHash s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

theorem return_pc (s : MachineState) (a : BitVec 256) : (returned s a).pc = 5196 := rfl
theorem return_stack (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x2 = 16776288 := rfl

theorem hash_words (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash s a).getMem (BitVec.ofNat 64 (16775608 + 8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  change ((((ShrincsForsRootsHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem _ = _
  fin_cases i <;>
    norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
    simp (disch := decide) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

theorem returned_node (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x11 ++ (returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  unfold returned
  have hlo (t : MachineState) : (returnNode.res.toState t).getReg .x10 = t.getMem 16775608#64 :=
    ShrincsVerifyHashReturn.low_result t
  have hhi (t : MachineState) : (returnNode.res.toState t).getReg .x11 = t.getMem 16775616#64 :=
    ShrincsVerifyHashReturn.high_result t
  rw [hhi, hlo]
  have h0 : (afterHash s a).getMem 16775608#64 = a.extractLsb' 0 64 := hash_words s a ⟨0, by decide⟩
  have h1 : (afterHash s a).getMem 16775616#64 = a.extractLsb' 64 64 := hash_words s a ⟨1, by decide⟩
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

end ShrincsGolfCandidate.ShrincsForsRootsReturn
#print axioms ShrincsGolfCandidate.ShrincsForsRootsReturn.execute_helper

#print axioms ShrincsGolfCandidate.ShrincsForsRootsReturn.returned_node
