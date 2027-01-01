-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TraceStep

/-! Local state correspondence for the straight-line RV64IM subset. The only
    volatile register in the translated program is x2, used as a return link. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

def stack : Word := 0xfd0d50

def stamp (s : MachineState) (i g : Nat) (z : Word) :=
  place (s.setReg .x2 z) i g

def ordinaryReg (r : Reg) : Bool := r != .x2 && r != .x31

def plain : Instr → Bool
  | .ADD r x y | .SUB r x y | .SLL r x y | .SRL r x y | .OR r x y | .XOR r x y
  | .AND r x y | .MUL r x y | .MULHU r x y | .DIVU r x y | .REMU r x y | .SLTU r x y =>
    ordinaryReg r && ordinaryReg x && ordinaryReg y
  | .ADDI r x _ | .XORI r x _ | .SLLI r x _ | .SRLI r x _ | .SLTIU r x _ | .ANDI r x _
  | .LD r x _ | .LHU r x _ | .SD r x _ | .SH r x _ => ordinaryReg r && ordinaryReg x
  | .LUI r _ => ordinaryReg r
  | _ => false

variable {a b : Image} {s t u : MachineState} {h : Hash}
  {i j g w k d : Nat} {z : Word} {op : Instr} {r : Reg} {xs : Code}

theorem stamp_read (good : ordinaryReg r = true) : (stamp s i g z).getReg r = s.getReg r := by
  simp only [ordinaryReg, Bool.and_eq_true, bne_iff_ne] at good
  rw [stamp, get_place good.2, MachineState.getReg_setReg_ne _ _ _ _ good.1.symm]

theorem overwrite (s : MachineState) (r : Reg) (x y : Word) :
    (s.setReg r x).setReg r y = s.setReg r y := by
  by_cases hz : r = .x0
  · subst r; rfl
  have replace (t : MachineState) (v : Word) :
      t.setReg r v = { t with regs := fun q ↦ if q == r then v else t.regs q } := by
    cases r <;> first | exact absurd rfl hz | rfl
  rw [replace, replace, replace]
  congr 1
  funext q
  split <;> simp_all

theorem stamp_x2 (v : Word) :
    ((stamp s i g z).setReg .x2 v).setPC (addr j) = stamp s j g v := by
  rw [stamp, write_place (by decide), overwrite]
  rfl

theorem stamp_set (v : Word) (good : ordinaryReg r = true) :
    ((stamp s i g z).setReg r v).setPC (addr j) =
      stamp ((s.setReg r v).setPC (s.pc+4)) j g z := by
  simp only [ordinaryReg, Bool.and_eq_true, bne_iff_ne] at good
  rw [stamp, write_place good.2]
  suffices e : (s.setReg .x2 z).setReg r v = (s.setReg r v).setReg .x2 z by
    rw [e]
    rfl
  by_cases h0 : r = .x0
  · subst r; rfl
  simp only [MachineState.setReg]
  congr 1
  funext q
  by_cases e : q = r
  · subst q; simp [good.1]
  · simp [e]

theorem plain_ne (ok : plain op = true) : op ≠ .ECALL := by
  rintro rfl
  contradiction

theorem ticks (op : Instr) : 1 ≤ instructionCycles (.base op) := by
  cases op <;> simp [instructionCycles]

theorem passive (ok : plain op = true) (s : MachineState) (i g : Nat) (z : Word) :
    ordinaryStep (stamp s i g z) (.base op) =
    if memoryArgumentsValid s op then some (stamp (execInstrBr s op) (i+1) g z) else none := by
  have pc : (stamp s i g z).pc + 4 = addr (i+1) := (addr_succ i).symm
  have rd (r : Reg) (e : ordinaryReg r = true) := stamp_read (s:=s) (i:=i) (g:=g) (z:=z) e
  have write (r : Reg) (v : Word) (e : ordinaryReg r = true) :=
    stamp_set (s:=s) (i:=i) (j:=i+1) (g:=g) (z:=z) v e
  have get (p : Word) : (stamp s i g z).getMem p = s.getMem p := rfl
  have half (p : Word) : (stamp s i g z).getHalfword p = s.getHalfword p := rfl
  cases op <;> simp only [plain, Bool.and_eq_true] at ok <;> try contradiction
  all_goals
    try obtain ⟨_, _⟩ := ok
    simp_all only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ↓reduceIte]
    all_goals rfl


theorem march (left : Located a i xs) (right : Located b j xs)
    (ok : xs.all plain = true)
    (tail : ∀ t, Refines a b h k d (stamp t (i+xs.length) g stack)
      (stamp t (j+xs.length) w z)) :
    Refines a b h (k+xs.length) d (stamp s i g stack) (stamp s j w z) := by
  induction xs generalizing i j s with
  | nil => exact tail s
  | cons op xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨p, q⟩ := ok
    have l := passive p s i g stack
    have r := passive p s j w z
    by_cases v : memoryArgumentsValid s op = true
    · rw [if_pos v] at l r
      rw [List.length_cons, ← Nat.add_assoc]
      apply together (stepOf left.head rfl l) (stepOf right.head rfl r) (ticks op)
      apply ih left.tail right.tail q
      simpa only [List.length_cons, Nat.add_right_comm i 1, Nat.add_right_comm j 1,
        ← Nat.add_assoc] using tail
    · rw [if_neg v] at l r
      exact matchedEnd (fault left.head rfl (plain_ne p) l) (fault right.head rfl (plain_ne p) r)

theorem marchFails (left : Located a i xs) (ok : xs.all plain = true)
    (tail : ∀ t, Fails a h (stamp t (i+xs.length) g stack) 1) :
    Fails a h (stamp s i g stack) 1 := by
  induction xs generalizing i s with
  | nil => exact tail s
  | cons op xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨p, q⟩ := ok
    have l := passive p s i g stack
    by_cases v : memoryArgumentsValid s op = true
    · rw [if_pos v] at l
      apply Fails.beforeAny (stepOf left.head rfl l) (ticks op)
      apply ih left.tail q
      simpa only [List.length_cons, Nat.add_right_comm i 1, ← Nat.add_assoc] using tail
    · rw [if_neg v] at l
      exact Fails.terminal (fault left.head rfl (plain_ne p) l)

theorem hashOrHalt (left : Here a i .ECALL) (right : Here b j .ECALL)
    (tail : ∀ t, Refines a b h k d (stamp t (i+1) g stack) (stamp t (j+1) g z)) :
    Refines a b h (k+1) d (stamp s i g stack) (stamp s j g z) := by
  by_cases v : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
  · have tx (m : Nat) (x : Word) :
        writeHash (stamp s m g x) (h (hashInput (stamp s m g x))) =
        stamp (writeHash s (h (hashInput s))) (m+1) g x := by
      rw [stamp, stamp, place, place, addr_succ]
      rfl
    have l := hashStep (h:=h) (s:=stamp s i g stack) left rfl v.1 v.2
    have r := hashStep (h:=h) (s:=stamp s j g z) right rfl v.1 v.2
    rw [tx] at l r
    exact together l r (by unfold Query.blocks; omega) (tail _)
  · exact matchedEnd (stopStep (s:=stamp s i g stack) left rfl v)
      (stopStep (s:=stamp s j g z) right rfl v)

end A156.Shrink
