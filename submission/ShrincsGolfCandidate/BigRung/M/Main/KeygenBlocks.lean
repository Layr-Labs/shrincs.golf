/-
M.Main.KeygenBlocks (KEYGEN-M). Path blocks of keygen's `_start` (13 instructions) on the keygen image. With the
generated instances, the only place where keygen code addresses appear.

    _start: j SETUP; li a1,0; li a2,-1; li a3,0; jal gp,STREE
    SETUP (appended): s5 := sp - 640 = 0xFFFD80 (keygen has no data, so sp = 2^24); store entry-3 fields 0-3, 6-8 at s5; j _start+4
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

/-- Memory after keygen's setup: the seven layer-3 entry fields `OTSKEY`/`STREE` read, at `entryAddr 3 =
0xFFFD80` (offsets 0, 8, 16, 24, 48, 56, 64), over the initial memory. -/
def kmem (s : MachineState) (a : Word) : Word :=
  if a = 0xFFFDC0 then 448 else if a = 0xFFFDB8 then 230 else if a = 0xFFFDB0 then 4800 else
  if a = 0xFFFD98 then 31 else if a = 0xFFFD90 then 24 else if a = 0xFFFD88 then 9 else
  if a = 0xFFFD80 then 3 else s.getMem a

theorem kmem_low (s : MachineState) (a : Word) (h : a.toNat < 16776288) : kmem s a = s.getMem a := by
  unfold kmem
  repeat (rw [if_neg (by rintro rfl; exact absurd h (by decide))])

structure Blocks (image : Image) where
  entry : Word
  streeEntry : Word
  call : ∀ s : MachineState, s.pc = entry → s.getReg .x2 = 0x1000000 → ∃ t, Steps image s 20 20 t ∧ t.pc = streeEntry ∧
    t.getReg .x21 = s.getReg .x2 + 0xfffffffffffffd80 ∧ t.getReg .x11 = s.getReg .x11 ∧ t.getReg .x12 = 0xffffffffffffffff ∧
    t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x3 = entry + 0x14 ∧ ∀ a, t.getMem a = kmem s a
  out : ∀ s : MachineState, s.pc = entry + 0x14 → ∃ t, Steps image s 7 7 t ∧
    fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
    ∀ a, t.getMem a = if a = 72 then s.getMem 8200 else if a = 64 then s.getMem 8192 else s.getMem a
  even : (entry + 0x14).toNat % 2 = 0

-- generated-style: addresses of the keygen image
shrincs_block k0 := pathRun {} keygenImage 0x1290 23 0x1000 SymState.init
shrincs_block k1 := pathRun {} keygenImage 0x1034 9 0x1014 SymState.init

def kb : Blocks keygenImage where
  entry := 0x1000
  streeEntry := 0x1290
  call s hpc hx2 := ⟨_, (block k0 s hpc (by simp [k0.res, Oblig.holds, Addr.eval, E.eval, hx2]; decide)).1,
    rfl, rfl, rfl, rfl, rfl, rfl, fun a => by
      simp only [Result.toState, SymState.toState, k0.res, MachineState.getMem, memEval, Addr.eval,
        E.eval, BinOp.eval]; rw [hx2]; rfl⟩
  out s hpc := by
    have h := block k1 s hpc (by simp [k1.res])
    exact ⟨_, h.1, h.2 rfl, rfl, rfl, fun a => by
      simp only [Result.toState, SymState.toState, k1.res, MachineState.getMem, memEval, Addr.eval,
        E.eval, BinOp.eval]; rfl⟩
  even := by decide

theorem kb_entry : kb.entry = 0x1000 := rfl

end ShrincsGolfCandidate.BigRung.M.Main.KEYGEN
