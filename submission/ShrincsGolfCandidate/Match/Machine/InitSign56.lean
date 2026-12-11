import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.InitializeSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
def program : List (BitVec 32) := [
  0xfd010113#32, 0x8b0802b7#32, 0x10028293#32, 0x00512023#32, 0x000922b7#32, 0xf7628293#32, 0x00512223#32, 0x31fb62b7#32, 0x6cb28293#32, 0x00512423#32, 0x0f7922b7#32, 0xada28293#32,
  0x00512623#32, 0x062712b7#32, 0x97828293#32, 0x00512823#32, 0x01f002b7#32, 0x0b328293#32, 0x00512a23#32, 0x204992b7#32, 0xb0928293#32, 0x00512c23#32, 0x68fb02b7#32, 0x00928293#32,
  0x00512e23#32, 0x1baa32b7#32, 0x32b28293#32, 0x02512023#32, 0x07a712b7#32, 0x01928293#32, 0x02512223#32, 0x059702b7#32, 0x60728293#32, 0x02512423#32, 0x33310293#32, 0x02512623#32,
  0x866442b7#32, 0x06828293#32, 0x26512c23#32, 0x876442b7#32, 0x05828293#32, 0x26512e23#32, 0x9b5fe06f#32]

shrincs_block fixup := symRun {} program 0x34a0#64 44

private theorem frame (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64)
    (a : Word) (ha : a.toNat < 0xfffd80 ∨ 0xfffdb0 ≤ a.toNat ∧ a.toNat < 0xfffff8) :
    (fixup.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixup.res,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Addr.eval,E.eval,sp] <;> intro eq <;> rw [eq] at ha <;> revert ha <;> decide

private theorem w0 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffd80#64 = 0x91f768b080100#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w8 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffd88#64 = 0xf791ada31fb66cb#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w16 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffd90#64 = 0x1f000b306270978#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w24 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffd98#64 = 0x68fb000920498b09#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w32 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffda0#64 = 0x7a710191baa332b#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w40 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffda8#64 = 0x10000b305970607#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w632 (s : MachineState) (sp : s.getReg .x2 = 0xfffdb0#64) :
    (fixup.res.toState s).getMem 0xfffff8#64 = 0x8764405886644068#64 := by
  simp only [Result.toState_getMem,fixup.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
  simp only [StoreKind.merge, replaceWord32]
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

theorem run {image : Image} (hc : CodeAt image 0x34a0#64 program)
    (s : MachineState) (hp : s.pc = 0x34a0#64) (sp : s.getReg .x2 = 0xfffdb0#64) :
    ∃ t, Steps image s 43 43 t ∧ t.pc = 0x1efc#64 ∧ t.getReg .x2 = 0xfffd80#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x5 = 0xffffffff87644058#64 ∧
      (∀ a : Word, a.toNat < 0xfffd80 ∨ 0xfffdb0 ≤ a.toNat ∧ a.toNat < 0xfffff8 → t.getMem a = s.getMem a) ∧
      t.getMem 0xfffd80#64 = 0x91f768b080100#64 ∧
      t.getMem 0xfffd88#64 = 0xf791ada31fb66cb#64 ∧
      t.getMem 0xfffd90#64 = 0x1f000b306270978#64 ∧
      t.getMem 0xfffd98#64 = 0x68fb000920498b09#64 ∧
      t.getMem 0xfffda0#64 = 0x7a710191baa332b#64 ∧
      t.getMem 0xfffda8#64 = 0x10000b305970607#64 ∧
      t.getMem 0xfffff8#64 = 0x8764405886644068#64 := by
  have hob : fixup.res.obligs s := by
    simp only [Result.obligs, fixup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    decide
  refine ⟨_, symRun_sound fixup hc s hp hob, rfl, ?_, rfl, rfl, frame s sp,
    w0 s sp, w8 s sp, w16 s sp, w24 s sp, w32 s sp, w40 s sp, w632 s sp⟩
  change s.getReg .x2 + 0xffffffffffffffd0#64 = _
  rw [sp]; decide

end ShrincsGolfCandidate.S2769.Machine.InitializeSign
