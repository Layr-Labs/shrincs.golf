/-
M.Main.KeygenBlocks (KEYGEN-M). Path blocks of keygen's `_start` (13 instructions) on the keygen image. With the
generated instances, the only place where keygen code addresses appear.

    _start: addi s5,sp,288; li a1,0; li a2,-1; li a3,0; jal gp,STREE
            lui t1,LV; ld/sd LV[0] -> PK (two doublewords); li a0,0; li t0,1; ecall (HALT)
-/
import ShrincsGolfCandidate.BigRung.Image.Keygen
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Main.KEYGEN

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (keygenImage)
open ShrincsGolfCandidate.BigRung.M.Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

structure Blocks (image : Image) where
  entry : Word
  streeEntry : Word
  call : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 5 5 t ∧ t.pc = streeEntry ∧
    t.getReg .x21 = s.getReg .x2 + 288 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 0xffffffffffffffff ∧
    t.getReg .x13 = 0 ∧ t.getReg .x3 = entry + 0x14 ∧ ∀ a, t.getMem a = s.getMem a
  out : ∀ s : MachineState, s.pc = entry + 0x14 → ∃ t, Steps image s 7 7 t ∧
    fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
    ∀ a, t.getMem a = if a = 72 then s.getMem 8200 else if a = 64 then s.getMem 8192 else s.getMem a
  even : (entry + 0x14).toNat % 2 = 0

-- generated-style: addresses of the keygen image
shrincs_block k0 := pathRun {} keygenImage 0x1290 6 0x1000 SymState.init
shrincs_block k1 := pathRun {} keygenImage 0x1034 9 0x1014 SymState.init

def kb : Blocks keygenImage where
  entry := 0x1000
  streeEntry := 0x1290
  call s hpc := ⟨_, (block k0 s hpc (by simp [k0.res])).1, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  out s hpc := by
    have h := block k1 s hpc (by simp [k1.res])
    exact ⟨_, h.1, h.2 rfl, rfl, rfl, fun a => by
      simp only [Result.toState, SymState.toState, k1.res, MachineState.getMem, memEval, Addr.eval,
        E.eval, BinOp.eval]; rfl⟩
  even := by decide

theorem kb_entry : kb.entry = 0x1000 := rfl

end ShrincsGolfCandidate.BigRung.M.Main.KEYGEN
