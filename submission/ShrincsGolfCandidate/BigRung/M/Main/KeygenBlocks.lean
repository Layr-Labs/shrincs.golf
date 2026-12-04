import ShrincsGolfCandidate.BigRung.Image.LayerLoaded
/-
M.Main.KeygenBlocks (KEYGEN-M). Path blocks of keygen's `_start` (13 instructions) on the keygen image. With the
generated instances, the only place where keygen code addresses appear.

    _start: jump to the top-layer initializer, then set the tree arguments and call STREE.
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
  call : ∀ s : MachineState, s.pc = entry → s.getReg .x2 = 0x1000000 → s.getReg .x11 = 0 → s.getReg .x13 = 0 →
    ∃ t, Steps image s 20 20 t ∧ t.pc = streeEntry ∧
    t.getReg .x21 = 0xfffd80 ∧ t.getReg .x11 = 0 ∧ t.getReg .x12 = 0xffffffffffffffff ∧
    t.getReg .x13 = 0 ∧ t.getReg .x3 = entry + 0x14 ∧
    (∀ a : Word, a.toNat < 16776288 → t.getMem a = s.getMem a) ∧
    ShrincsGolfCandidate.BigRung.Image.LayerLoaded 3 t
  out : ∀ s : MachineState, s.pc = entry + 0x14 → ∃ t, Steps image s 7 7 t ∧
    fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
    ∀ a, t.getMem a = if a = 72 then s.getMem 8200 else if a = 64 then s.getMem 8192 else s.getMem a
  even : (entry + 0x14).toNat % 2 = 0

-- generated-style: addresses of the keygen image
/-- The loader sets the stack to the top of RAM when the static data has length zero. -/
private def kgEntryState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 0x1000000) }

private theorem kgEntryState_eq (s : MachineState) (pc : s.pc = 0x1000)
    (sp : s.getReg .x2 = 0x1000000) : kgEntryState.toState s 0x1000 = s := by
  rw [← pc]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> first | rfl | exact sp.symm

shrincs_block k0 := pathRun {} keygenImage 0x1290 22 0x1000 kgEntryState
shrincs_block k1 := pathRun {} keygenImage 0x1034 9 0x1014 SymState.init

def kb : Blocks keygenImage where
  entry := 0x1000
  streeEntry := 0x1290
  call s hpc hsp hx11 hx13 := by
    have h := pathRun_sound {} keygenImage 0x1290 s _ _ _ _ k0 (by simp [k0.res])
    rw [kgEntryState_eq s hpc hsp] at h
    refine ⟨_, h.1, rfl, rfl, hx11, rfl, hx13, rfl, ?_, ?_⟩
    · intro a ha
      have hne : ∀ k ∈ ([0xfffd80, 0xfffd88, 0xfffd90, 0xfffd98, 0xfffdb0, 0xfffdb8, 0xfffdc0] : List Word), a ≠ k := by
        intro k hk heq
        rw [heq] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ha
      apply Result.toState_getMem_frame
      intro pair member
      simp only [k0.res, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne _ (by simp [Addr.eval])
    · intro j hj hread
      rcases hread with ⟨k, heq, hk⟩
      subst j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with h | h | h | h | h | h | h <;> rw [h] <;> rfl
  out s hpc := by
    have h := block k1 s hpc (by simp [k1.res])
    exact ⟨_, h.1, h.2 rfl, rfl, rfl, fun a => by
      simp only [Result.toState, SymState.toState, k1.res, MachineState.getMem, memEval, Addr.eval,
        E.eval, BinOp.eval]; rfl⟩
  even := by decide

theorem kb_entry : kb.entry = 0x1000 := rfl

end ShrincsGolfCandidate.BigRung.M.Main.KEYGEN
