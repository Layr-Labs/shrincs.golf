import ShrincsGolfCandidate.ShrincsSignSecretHelper

/-! Shared XMSS return code restores the signing caller's stack frame. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssEpilogue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def code : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1288 |>.take 12
shrincs_block epilogue := symRun {} code 9248 12
private theorem code_at : CodeAt ShrincsMachine.signImage 9248 code := by
  unfold CodeAt code
  decide

theorem steps (s : MachineState) (depth : Fin 10) (hp : s.pc = 9248)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    Steps ShrincsMachine.signImage s 12 12 (epilogue.res.toState s) := by
  apply symRun_sound epilogue code_at s hp
  fin_cases depth <;> simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds, Addr.eval,
    E.eval, hsp, stack, accessValid, rangeValid, MEMORY_BYTES]

def savedReg (i : Fin 10) : Reg :=
  match i.val with
  | 0 => .x24
  | 1 => .x23
  | 2 => .x22
  | 3 => .x21
  | 4 => .x20
  | 5 => .x19
  | 6 => .x18
  | 7 => .x9
  | 8 => .x8
  | _ => .x1

theorem register (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) (i : Fin 10) :
    (epilogue.res.toState s).getReg (savedReg i) = s.getMem (base+BitVec.ofNat 64 (640+8*i.val)) := by
  have hsp' : s.regs .x2 = base := hsp
  fin_cases i <;> simp [Result.toState, SymState.toState, epilogue.res, savedReg,
    RegFile.get, E.eval, BinOp.eval, memEval, hsp', MachineState.getReg]

theorem return_stack (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) :
    (epilogue.res.toState s).getReg .x2 = base+720#64 := by
  change s.getReg .x2+720#64 = _
  rw [hsp]

theorem return_pc (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) :
    (epilogue.res.toState s).pc = s.getMem (base+712) &&& 18446744073709551614#64 := by
  simp [Result.toState, SymState.toState, epilogue.res, E.eval, BinOp.eval, memEval, hsp]

end ShrincsGolfCandidate.ShrincsSignXmssEpilogue
#print axioms ShrincsGolfCandidate.ShrincsSignXmssEpilogue.steps
#print axioms ShrincsGolfCandidate.ShrincsSignXmssEpilogue.register
