-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Plain

/-! Relocatable jumps, two-way tests, direct calls, link returns, and the
    reconstruction of the original stack value where the caller reads x2. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign
variable {a b : Image} {s : MachineState} {h : Hash}
  {i j l g w k d : Nat} {z : Word} {x y : Reg} {op : Test}

def atDist (i j : Nat) := BitVec.ofInt 21 (4 * ((j : Int) - (i : Int)))
def near (i j : Nat) : Bool := decide (j < i + 2^18 ∧ i ≤ j + 2^18)

theorem offset (base : Nat) (ok : near i j = true) :
    addr (base+i) + signExtend21 (atDist i j) = addr (base+j) := by
  unfold near at ok
  have hi := of_decide_eq_true ok
  unfold signExtend21 BitVec.signExtend atDist
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  unfold addr
  have eq : ((4096 + 4*(base+i) : Nat) : Int) + 4*((j:Int)-↑i) =
      ((4096 + 4*(base+j) : Nat) : Int) := by omega
  simpa only [BitVec.ofInt_add, BitVec.ofInt_natCast] using congrArg (BitVec.ofInt 64) eq

theorem go (ok : near i j = true)
    (f : Here a (l+i) (.JAL .x0 (atDist i j))) :
    Step a h (stamp s (l+i) g z) (stamp s (l+j) g z) 1 := by
  apply stepOf f rfl
  change some ((stamp s (l+i) g z).setPC (addr (l+i) + signExtend21 (atDist i j))) = _
  rw [offset l ok]
  rfl

theorem forkStep (rx : ordinaryReg x = true) (ry : ordinaryReg y = true)
    (f : Here a i (op.code x y)) :
    Step a h (stamp s i g z)
      (stamp s (if op.eval (s.getReg x) (s.getReg y) then i+2 else i+1) g z) 1 := by
  have pc : (stamp s i g z).pc = addr i := rfl
  have eq : addr i + signExtend13 8 = addr (i+2) := (addr_skip i 2).symm
  have one : instructionCycles (.base (op.code x y)) = 1 := by cases op <;> rfl
  rw [← one]
  apply stepOf f rfl
  cases op <;>
    simp only [Test.code, Test.eval, ordinaryStep, memoryArgumentsValid, memAccess, ↓reduceIte,
      execInstrBr, stamp_read rx, stamp_read ry, pc, eq, ← addr_succ, Bool.not_eq_true] <;>
    split <;> simp_all only <;> rfl

def link (i j : Nat) := Instr.JAL .x2 (atDist i j)
def back : Instr := .JALR .x0 .x2 0

theorem callStep (ok : near i j = true) (f : Here a i (link i j)) :
    Step a h (stamp s i g z) (stamp s j g (addr (i+1))) 1 := by
  apply stepOf f rfl
  have target : addr i + signExtend21 (atDist i j) = addr j := by
    simpa only [Nat.zero_add] using offset 0 ok
  change some (((stamp s i g z).setReg .x2 (addr i + 4)).setPC
    (addr i + signExtend21 (atDist i j))) = _
  rw [target, ← addr_succ, stamp_x2]

theorem aligned (i : Nat) : addr i &&& ~~~(1#64) = addr i := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
  by_cases e : n = 0
  · subst n
    have low : (addr i).getLsbD 0 = false := by
      rw [addr, BitVec.getLsbD_ofNat]
      simp [Nat.testBit_zero]
      omega
    rw [low, Bool.false_and]
  · simp [e, hn]

theorem returnStep (f : Here a i back) :
    Step a h (stamp s i g (addr j)) (stamp s j g (addr j)) 1 := by
  apply stepOf f rfl
  change some ((stamp s i g (addr j)).setPC ((addr j + signExtend12 0) &&& ~~~(1#64))) = _
  rw [show signExtend12 0 = 0 from rfl, add_zero, aligned]
  rfl

def fromStack (x y : Reg) : Instr :=
  if y = .x0 then .ADDI x .x2 0 else .ADD x .x2 y

def restore (x y : Reg) : Code :=
  [.LUI .x2 0xfd1, .ADDI .x2 .x2 0xd50, fromStack x y]

theorem stackStep (rx : ordinaryReg x = true) (ry : ordinaryReg y = true)
    (f : Here a i (fromStack x y)) :
    Step a h (stamp s i g stack)
      (stamp ((s.setReg x (stack + s.getReg y)).setPC (s.pc+4)) (i+1) g stack) 1 := by
  have cp : (stamp s i g stack).pc + 4 = addr (i+1) := (addr_succ i).symm
  have sp : (stamp s i g stack).getReg .x2 = stack := rfl
  unfold fromStack at f
  split at f
  · next e =>
    subst y
    apply stepOf f rfl
    change some (((stamp s i g stack).setReg x (stack + (s.getReg .x0))).setPC
      ((stamp s i g stack).pc + 4)) = _
    rw [cp, stamp_set _ rx]
  · apply stepOf f rfl
    change some (((stamp s i g stack).setReg x
      ((stamp s i g stack).getReg .x2 + (stamp s i g stack).getReg y)).setPC
      ((stamp s i g stack).pc + 4)) = _
    rw [cp, stamp_read ry, sp, stamp_set _ rx]

theorem reload (rx : ordinaryReg x = true) (ry : ordinaryReg y = true)
    (left : Here a i (fromStack x y)) (right : Located b j (restore x y))
    (tail : ∀ t, Refines a b h k d (stamp t (i+1) g stack) (stamp t (j+3) g stack)) :
    Refines a b h (k+1) (d+2) (stamp s i g stack) (stamp s j g z) := by
  have first : Step b h (stamp s j g z) (stamp s (j+1) g 0xfd1000) 1 := by
    apply stepOf right.head rfl
    change some (((stamp s j g z).setReg .x2 0xfd1000).setPC (addr j + 4)) = _
    rw [← addr_succ, stamp_x2]
  have second : Step b h (stamp s (j+1) g 0xfd1000) (stamp s (j+2) g stack) 1 := by
    apply stepOf right.tail.head rfl
    change some (((stamp s (j+1) g 0xfd1000).setReg .x2
      (0xfd1000 + signExtend12 0xd50)).setPC (addr (j+1) + 4)) = _
    have val : 0xfd1000 + signExtend12 0xd50 = stack := by decide +kernel
    rw [val, ← addr_succ, stamp_x2]
  exact inserted first (inserted second (together (stackStep rx ry left)
    (stackStep rx ry right.tail.tail.head) le_rfl (tail _)))

end A156.Shrink
