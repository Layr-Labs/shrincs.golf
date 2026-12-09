import ShrincsGolfCandidate.M167_2832.Machine.RvTactic

namespace ShrincsGolfCandidate.S2769.Machine.SignTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8000

def firstCode : List (BitVec 32) :=
  [0x01028293#32, 0x26512a23#32, 0x26512823#32, 0x0102d293#32, 0x5e40006f#32]

def secondCode : List (BitVec 32) := [0x00128293#32, 0x26511923#32, 0x34d0006f#32]

shrincs_block firstRun := symRun {} firstCode 0x1efc#64 6
shrincs_block secondRun := symRun {} secondCode 0x24f0#64 4

private theorem firstFrame (s : MachineState) (sp : s.getReg .x2 = 0xfffd80#64)
    (a : Word) (ha : a ≠ 0xfffff0#64) : (firstRun.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [firstRun.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq
  rw [eq] at ha
  revert ha
  decide

private theorem secondFrame (s : MachineState) (sp : s.getReg .x2 = 0xfffd80#64)
    (a : Word) (ha : a ≠ 0xfffff0#64) : (secondRun.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [secondRun.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]
  intro eq
  rw [eq] at ha
  revert ha
  decide

private theorem merge (old : Word) :
    replaceWord32 (replaceWord32 old 1 0x87644068#32) 0 0x87644068#32 = 0x8764406887644068#64 := by
  simp only [replaceWord32]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  rw [show (~~~(0xffffffff#64 <<< (1 * 32 : Nat))) &&&
    (~~~(0xffffffff#64 <<< (0 * 32 : Nat))) = 0#64 by decide,
    BitVec.and_zero, BitVec.zero_or] <;> decide

private theorem firstWord (s : MachineState) (sp : s.getReg .x2 = 0xfffd80#64)
    (h5 : s.getReg .x5 = 0xffffffff87644058#64) :
    (firstRun.res.toState s).getMem 0xfffff0#64 = 0x8764406887644068#64 := by
  change (if (0xfffff0#64 : Word) = s.getReg .x2 + 624#64 then
    replaceWord32 (replaceWord32 (s.getMem (s.getReg .x2 + 624#64)) 1
      ((s.getReg .x5 + 16#64).truncate 32)) 0 ((s.getReg .x5 + 16#64).truncate 32)
    else s.getMem 0xfffff0#64) = _
  rw [sp, h5, if_pos (by decide)]
  rw [show ((0xffffffff87644058#64 : Word) + 16#64).truncate 32 = 0x87644068#32 by decide +kernel]
  exact merge _

private theorem secondWord (s : MachineState) (sp : s.getReg .x2 = 0xfffd80#64)
    (h5 : s.getReg .x5 = 0x0000ffffffff8764#64)
    (old : s.getMem 0xfffff0#64 = 0x8764406887644068#64) :
    (secondRun.res.toState s).getMem 0xfffff0#64 = 0x8764406887654068#64 := by
  change (if (0xfffff0#64 : Word) = s.getReg .x2 + 624#64 then
    replaceHalfword (s.getMem (s.getReg .x2 + 624#64)) 1 ((s.getReg .x5 + 1#64).truncate 16)
    else s.getMem 0xfffff0#64) = _
  rw [sp, show (0xfffd80#64 : Word) + 624#64 = 0xfffff0#64 by decide, if_pos rfl, old, h5] <;> decide

theorem restore {image : Image}
    (hcA : CodeAt image 0x1efc#64 firstCode) (hcB : CodeAt image 0x24f0#64 secondCode)
    (s : MachineState) (hp : s.pc = 0x1efc#64) (sp : s.getReg .x2 = 0xfffd80#64)
    (h5 : s.getReg .x5 = 0xffffffff87644058#64) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = 0x3044#64 ∧ t.getReg .x2 = 0xfffd80#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ (∀ a : Word, a ≠ 0xfffff0#64 → t.getMem a = s.getMem a) ∧
      t.getMem 0xfffff0#64 = 0x8764406887654068#64 := by
  have sA := symRun_sound firstRun hcA s hp (by
    simp only [Result.obligs, firstRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    decide)
  let v := firstRun.res.toState s
  have vsp : v.getReg .x2 = 0xfffd80#64 := sp
  have v5 : v.getReg .x5 = 0x0000ffffffff8764#64 := by
    change (s.getReg .x5 + 16#64) >>> 16 = _
    rw [h5] <;> decide
  have sB := symRun_sound secondRun hcB v rfl (by
    simp only [Result.obligs, secondRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vsp]
    decide)
  let t := secondRun.res.toState v
  have st : Steps image s 8 8 t := sA.trans sB
  exact ⟨t, st, rfl, vsp, rfl,
    fun a ha => (secondFrame v vsp a ha).trans (firstFrame s sp a ha),
    secondWord v vsp v5 (firstWord s sp h5)⟩

end ShrincsGolfCandidate.S2769.Machine.SignTail
