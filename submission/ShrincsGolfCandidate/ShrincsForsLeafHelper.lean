import ShrincsGolfCandidate.ShrincsForsLeafCall

/-! The leaf-hash helper with a symbolic, aligned signature input pointer. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafHelper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x1 (.c 4976)
  let regs := regs.set .x10 (.c 16776344)
  let regs := regs.set .x12 (.c 16)
  { SymState.init with regs := regs }

shrincs_block frame := pathRun { noAlias := true } ShrincsMachine.verifyImage 0 2000 6908 entry

theorem frame_steps (s : MachineState) (h : frame.res.obligs s) :
    Steps ShrincsMachine.verifyImage (entry.toState s 6908) 580 580 (frame.res.toState s) :=
  (pathRun_sound { noAlias := true } ShrincsMachine.verifyImage 0 s _ _ _ _
    frame ((Oblig.all_iff s _).mp h)).1

theorem obligations (s : MachineState)
    (hbound : (s.getReg .x11).toNat ≤ 5984) (halign : (s.getReg .x11).toNat % 8 = 0) :
    frame.res.obligs s := by
  simp only [Result.obligs, frame.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  repeat' constructor
  all_goals first
    | exact halign
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true,
          decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (intro heq; have hh := congrArg BitVec.toNat heq
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hh
       omega)

end ShrincsGolfCandidate.ShrincsForsLeafHelper
#print axioms ShrincsGolfCandidate.ShrincsForsLeafHelper.frame_steps
#print axioms ShrincsGolfCandidate.ShrincsForsLeafHelper.obligations
