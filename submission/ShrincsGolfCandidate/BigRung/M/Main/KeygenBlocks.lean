/-
M.Main.KeygenBlocks (KEYGEN-M). Path blocks of keygen's `_start` (13 instructions) on the keygen image. With the
generated instances, the only place where keygen code addresses appear.

    _start: j INIT; [INIT, in the slots of REC: s5 := 0xFFFFE0; write the seven halfword fields of layer entry 3
            (three lui/addi/sw, one li/sh); j _start+4]; li a1,0; li a2,-1; li a3,0; jal gp,STREE
            lui t1,LV; ld/sd LV[0] -> PK (two doublewords); li a0,0; li t0,1; ecall (HALT)
-/
import ShrincsGolfCandidate.BigRung.Image.Keygen
import ShrincsGolfCandidate.BigRung.M.Lib.Block
import ShrincsGolfCandidate.BigRung.M.Lib.CntInit

namespace ShrincsGolfCandidate.BigRung.M.Main.KEYGEN

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (keygenImage)
open ShrincsGolfCandidate.BigRung.M.Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

/-- The three doublewords keygen's entry block writes at `0xFFFFE0` (fields 0..3; 6, 7; 8 of entry 3). -/
def keyDw : ℕ → Word
  | 0 => 0x001f001800090003
  | 1 => 0x00e612c000000000
  | _ => 448

def kseed : List Word := [BitVec.ofNat 64 16777184, BitVec.ofNat 64 16777192, BitVec.ofNat 64 16777200]

structure Blocks (image : Image) where
  entry : Word
  streeEntry : Word
  call : ∀ s : MachineState, s.pc = entry → (∀ k ∈ kseed, s.getMem k = 0) → ∃ t, Steps image s 19 19 t ∧
    t.pc = streeEntry ∧
    t.getReg .x21 = BitVec.ofNat 64 16777184 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 0xffffffffffffffff ∧
    t.getReg .x13 = 0 ∧ t.getReg .x3 = entry + 0x14 ∧
    (∀ k < 3, t.getMem (BitVec.ofNat 64 (16777184 + 8 * k)) = keyDw k) ∧
    ∀ a, a.toNat < 16777184 → t.getMem a = s.getMem a
  out : ∀ s : MachineState, s.pc = entry + 0x14 → ∃ t, Steps image s 7 7 t ∧
    fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
    ∀ a, t.getMem a = if a = 72 then s.getMem 8200 else if a = 64 then s.getMem 8192 else s.getMem a
  even : (entry + 0x14).toNat % 2 = 0

-- generated-style: addresses of the keygen image
shrincs_block k0 := pathRun {} keygenImage 0x1290 40 0x1000 (Lib.CntInit.seedOf kseed)
shrincs_block k1 := pathRun {} keygenImage 0x1034 9 0x1014 SymState.init

theorem k0_vals : ∀ k < 3, Lib.CntInit.lookW k0.res.st.mem (BitVec.ofNat 64 (16777184 + 8 * k)) =
    some (keyDw k) := by decide

theorem k0_below : Lib.CntInit.keysBelow 16777184 k0.res.st.mem = true := by decide

def kb : Blocks keygenImage where
  entry := 0x1000
  streeEntry := 0x1290
  call s hpc hz := ⟨_, Lib.CntInit.block_seedOf k0 s hpc hz (by simp [k0.res]), rfl, rfl, rfl, rfl, rfl, rfl,
    fun k hk => Lib.CntInit.lookW_sound s _ _ _ (k0_vals k hk),
    fun a ha => Lib.CntInit.memEval_below s _ _ a k0_below ha⟩
  out s hpc := by
    have h := block k1 s hpc (by simp [k1.res])
    exact ⟨_, h.1, h.2 rfl, rfl, rfl, fun a => by
      simp only [Result.toState, SymState.toState, k1.res, MachineState.getMem, memEval, Addr.eval,
        E.eval, BinOp.eval]; rfl⟩
  even := by decide

theorem kb_entry : kb.entry = 0x1000 := rfl

end ShrincsGolfCandidate.BigRung.M.Main.KEYGEN
