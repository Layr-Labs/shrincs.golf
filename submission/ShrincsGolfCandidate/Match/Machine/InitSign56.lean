import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.InitializeSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-! The first 48 bytes of `sgData` (`msParams[0..48)`) are written below the data file by three pieces of code, each
ending with a jump to the next: `progA` (in `ht_sign`) moves `sp` down by 48 and writes dwords 0, 1, 2 and 5,
`progB` (in `open_pad`) writes dword 3 and loads the low word of dword 4, `progC` (in `sg_mt_pad`) writes dword 4 and
jumps to the table generator. -/

def progA : List (BitVec 32) := [
  0xfd010113#32, 0x8b0802b7#32, 0x10028293#32, 0x00512023#32, 0x000922b7#32, 0xf7628293#32, 0x00512223#32, 0x31fb62b7#32, 0x6cb28293#32, 0x00512423#32, 0x0f7922b7#32, 0xada28293#32,
  0x00512623#32, 0x062712b7#32, 0x97828293#32, 0x00512823#32, 0x01f002b7#32, 0x0b328293#32, 0x00512a23#32, 0x059702b7#32, 0x60728293#32, 0x02512423#32, 0x2d310293#32, 0x02512623#32,
  0xcf1ff06f#32]
def progB : List (BitVec 32) := [
  0x204992b7#32, 0xb0928293#32, 0x00512c23#32, 0x68fb02b7#32, 0x00928293#32, 0x00512e23#32, 0x1baa32b7#32, 0x32b28293#32, 0xcedfe06f#32]
def progC : List (BitVec 32) := [
  0x02512023#32, 0x07a712b7#32, 0x01928293#32, 0x02512223#32, 0x1380106f#32]

shrincs_block blkA := symRun {} progA 0x34a0#64 26
shrincs_block blkB := symRun {} progB 0x31f0#64 10
shrincs_block blkC := symRun {} progC 0x1efc#64 6

private theorem frameA (s : MachineState) (sp : s.getReg .x2 = 0xfffe10#64)
    (a : Word) (ha : a.toNat < 0xfffde0 ∨ 0xfffdf8 ≤ a.toNat ∧ a.toNat < 0xfffe08 ∨ 0xfffe10 ≤ a.toNat) :
    (blkA.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [blkA.res,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [Addr.eval,E.eval,sp] <;> intro eq <;> rw [eq] at ha <;> revert ha <;> decide

private theorem frameB (s : MachineState) (sp : s.getReg .x2 = 0xfffde0#64)
    (a : Word) (ha : a ≠ 0xfffdf8#64) : (blkB.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [blkB.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq
  rw [eq] at ha
  revert ha
  decide

private theorem frameC (s : MachineState) (sp : s.getReg .x2 = 0xfffde0#64)
    (a : Word) (ha : a ≠ 0xfffe00#64) : (blkC.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [blkC.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq
  rw [eq] at ha
  revert ha
  decide

private theorem merge01 (old : Word) (a b : BitVec 32) :
    replaceWord32 (replaceWord32 old 0 a) 1 b = replaceWord32 (replaceWord32 0#64 0 a) 1 b := by
  unfold replaceWord32
  dsimp only
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_assoc,
    show (~~~(0xFFFFFFFF#64 <<< (0 * 32))) &&& (~~~(0xFFFFFFFF#64 <<< (1 * 32))) = 0#64 by decide,
    BitVec.and_zero, BitVec.and_zero]

private theorem wA0 (s : MachineState) (sp : s.getReg .x2 = 0xfffe10#64) :
    (blkA.res.toState s).getMem 0xfffde0#64 = 0x91f768b080100#64 := by
  have h := Result.toState_getMem_of_read blkA.res s (cfg := {}) (k := ⟨some (.reg .x2), 0xffffffffffffffd0#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffd0#64⟩ = 0xfffde0#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  decide

private theorem wA1 (s : MachineState) (sp : s.getReg .x2 = 0xfffe10#64) :
    (blkA.res.toState s).getMem 0xfffde8#64 = 0xf791ada31fb66cb#64 := by
  have h := Result.toState_getMem_of_read blkA.res s (cfg := {}) (k := ⟨some (.reg .x2), 0xffffffffffffffd8#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffd8#64⟩ = 0xfffde8#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  decide

private theorem wA2 (s : MachineState) (sp : s.getReg .x2 = 0xfffe10#64) :
    (blkA.res.toState s).getMem 0xfffdf0#64 = 0x1f000b306270978#64 := by
  have h := Result.toState_getMem_of_read blkA.res s (cfg := {}) (k := ⟨some (.reg .x2), 0xffffffffffffffe0#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffe0#64⟩ = 0xfffdf0#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  decide

private theorem wA5 (s : MachineState) (sp : s.getReg .x2 = 0xfffe10#64) :
    (blkA.res.toState s).getMem 0xfffe08#64 = 0x10000b305970607#64 := by
  have h := Result.toState_getMem_of_read blkA.res s (cfg := {}) (k := ⟨some (.reg .x2), 0xfffffffffffffff8#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0xfffffffffffffff8#64⟩ = 0xfffe08#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  rw [sp]
  decide

private theorem wB (s : MachineState) (sp : s.getReg .x2 = 0xfffde0#64) :
    (blkB.res.toState s).getMem 0xfffdf8#64 = 0x68fb000920498b09#64 := by
  have h := Result.toState_getMem_of_read blkB.res s (cfg := {}) (k := ⟨some (.reg .x2), 0x18#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0x18#64⟩ = 0xfffdf8#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  decide

private theorem wC (s : MachineState) (sp : s.getReg .x2 = 0xfffde0#64) (h5 : s.getReg .x5 = 0x1baa332b#64) :
    (blkC.res.toState s).getMem 0xfffe00#64 = 0x7a710191baa332b#64 := by
  have h := Result.toState_getMem_of_read blkC.res s (cfg := {}) (k := ⟨some (.reg .x2), 0x20#64⟩) (os := []) rfl trivial
  have ha : Addr.eval s ⟨some (.reg .x2), 0x20#64⟩ = 0xfffe00#64 := by
    change s.getReg .x2 + _ = _
    rw [sp]; decide
  rw [ha] at h
  rw [h]
  change replaceWord32 (replaceWord32 _ 0 _) 1 _ = _
  rw [merge01]
  dsimp only [E.eval, BinOp.eval]
  rw [h5]
  decide

theorem run {image : Image} (hA : CodeAt image 0x34a0#64 progA) (hB : CodeAt image 0x31f0#64 progB)
    (hC : CodeAt image 0x1efc#64 progC)
    (s : MachineState) (hp : s.pc = 0x34a0#64) (sp : s.getReg .x2 = 0xfffe10#64) :
    ∃ t, Steps image s 39 39 t ∧ t.pc = 0x3044#64 ∧ t.getReg .x2 = 0xfffde0#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧
      (∀ a : Word, a.toNat < 0xfffde0 ∨ 0xfffe10 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      t.getMem 0xfffde0#64 = 0x91f768b080100#64 ∧
      t.getMem 0xfffde8#64 = 0xf791ada31fb66cb#64 ∧
      t.getMem 0xfffdf0#64 = 0x1f000b306270978#64 ∧
      t.getMem 0xfffdf8#64 = 0x68fb000920498b09#64 ∧
      t.getMem 0xfffe00#64 = 0x7a710191baa332b#64 ∧
      t.getMem 0xfffe08#64 = 0x10000b305970607#64 := by
  have sA := symRun_sound blkA hA s hp (by
    simp only [Result.obligs, blkA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    decide)
  let a := blkA.res.toState s
  have a2 : a.getReg .x2 = 0xfffde0#64 := by
    change s.getReg .x2 + 0xffffffffffffffd0#64 = _
    rw [sp]; decide
  have sB := symRun_sound blkB hB a rfl (by
    simp only [Result.obligs, blkB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a2]
    decide)
  let b := blkB.res.toState a
  have b2 : b.getReg .x2 = 0xfffde0#64 := a2
  have b5 : b.getReg .x5 = 0x1baa332b#64 := by
    rw [Result.toState_getReg]; rfl
  have sC := symRun_sound blkC hC b rfl (by
    simp only [Result.obligs, blkC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b2]
    decide)
  let t := blkC.res.toState b
  have fB (x : Word) (hx : x ≠ 0xfffdf8#64) (hx' : x ≠ 0xfffe00#64) : t.getMem x = a.getMem x :=
    (frameC b b2 x hx').trans (frameB a a2 x hx)
  refine ⟨t, sA.trans (sB.trans sC), rfl, b2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : x ≠ 0xfffdf8#64 := by
      intro e; have hn : x.toNat = 0xfffdf8 := congrArg BitVec.toNat e; omega
    have h2 : x ≠ 0xfffe00#64 := by
      intro e; have hn : x.toNat = 0xfffe00 := congrArg BitVec.toNat e; omega
    exact (fB x h1 h2).trans (frameA s sp x (by omega))
  · exact (fB _ (by decide) (by decide)).trans (wA0 s sp)
  · exact (fB _ (by decide) (by decide)).trans (wA1 s sp)
  · exact (fB _ (by decide) (by decide)).trans (wA2 s sp)
  · exact (frameC b b2 _ (by decide)).trans (wB a a2)
  · exact wC b b2 b5
  · exact (fB _ (by decide) (by decide)).trans (wA5 s sp)

end ShrincsGolfCandidate.S2769.Machine.InitializeSign
