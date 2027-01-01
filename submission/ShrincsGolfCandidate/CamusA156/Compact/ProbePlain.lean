-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Literal

/-! A loop uses x21 for a shift count while the old unrolled sequence uses a
    constant. None of the common load or arithmetic operations observes x21. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace A156.Shrink.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g k d : Nat} {z v u : Word} {r : Reg} {op : Instr}

def withCounter (s : MachineState) (v : Word) := s.setReg .x21 v
def duo (s : MachineState) (u v : Word) := withCounter (s.setReg .x19 u) v

theorem identity19 (s : MachineState) : s.setReg .x19 (s.getReg .x19) = s := by
  cases s
  simp only [MachineState.setReg]
  congr 1
  funext x
  by_cases e : x = .x19
  · subst x; rfl
  · simp [e]

theorem identity21 (s : MachineState) : s.setReg .x21 (s.getReg .x21) = s := by
  cases s
  simp only [MachineState.setReg]
  congr 1
  funext x
  by_cases e : x = .x21
  · subst x; rfl
  · simp [e]

theorem swap (s : MachineState) (n : r ≠ .x21) (u v : Word) :
    (withCounter s v).setReg r u = withCounter (s.setReg r u) v := by
  by_cases e : r = .x0
  · subst r; rfl
  unfold withCounter
  simp only [MachineState.setReg]
  congr 1
  funext x
  by_cases er : x = r
  · subst x; simp [n]
  · simp [er]

theorem duo_patch (s : MachineState) (x y v : Word) :
    duo (duo s x y) (s.getReg .x19) v = withCounter s v := by
  rw [duo, duo, swap _ (by decide), overwrite, identity19]
  exact overwrite _ _ _ _

theorem passCounter (s : MachineState) (v u : Word) :
    withCounter (withCounter s u) v = withCounter s v := overwrite _ _ _ _

def free (r : Reg) : Bool := r != .x21
def spare : Instr → Bool
  | .ADD r x y | .OR r x y | .XOR r x y => free r && free x && free y
  | .SLLI r x _ | .ANDI r x _ | .LD r x _ | .LHU r x _ => free r && free x
  | _ => false

theorem invariant (ok : spare op = true) (s : MachineState) (v : Word) :
    memoryArgumentsValid (withCounter s v) op = memoryArgumentsValid s op ∧
    execInstrBr (withCounter s v) op = withCounter (execInstrBr s op) v := by
  have rd (r : Reg) (n : r ≠ .x21) : (withCounter s v).getReg r = s.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ n.symm
  have get (p : Word) : (withCounter s v).getMem p = s.getMem p := rfl
  have half (p : Word) : (withCounter s v).getHalfword p = s.getHalfword p := rfl
  cases op <;> simp only [spare, free, Bool.and_eq_true, bne_iff_ne] at ok <;> try contradiction
  all_goals
    simp only [memoryArgumentsValid, memAccess, execInstrBr]
    first
    | obtain ⟨⟨r, x⟩, y⟩ := ok
      rw [rd _ x, rd _ y, swap _ r]
      exact ⟨trivial, rfl⟩
    | obtain ⟨r, x⟩ := ok
      simp only [rd _ x, get, half, swap _ r]
      exact ⟨trivial, rfl⟩

theorem togetherCounter {xs : Code} (left : Located a i xs) (right : Located b j xs)
    (ok : xs.all plain = true) (indep : xs.all spare = true)
    (tail : ∀ t, Refines a b h k d (stamp t (i+xs.length) g stack)
      (stamp (withCounter t v) (j+xs.length) g z)) :
    Refines a b h k d (stamp s i g stack) (stamp (withCounter s v) j g z) := by
  induction xs generalizing i j s with
  | nil => exact tail s
  | cons op xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok indep
    obtain ⟨p, q⟩ := ok
    have l := passive p s i g stack
    have rr := passive p (withCounter s v) j g z
    have e := invariant indep.1 s v
    rw [e.1, e.2] at rr
    by_cases valid : memoryArgumentsValid s op = true
    · rw [if_pos valid] at l rr
      refine Refines.mono (together (k:=k) (stepOf left.head rfl l)
        (stepOf right.head rfl rr) (ticks op) ?_) (by omega) le_rfl
      apply ih left.tail right.tail q indep.2
      simpa only [List.length_cons, Nat.add_right_comm i 1, Nat.add_right_comm j 1,
        ← Nat.add_assoc] using tail
    · rw [if_neg valid] at l rr
      exact matchedEnd (fault left.head rfl (plain_ne p) l)
        (fault right.head rfl (plain_ne p) rr)

def middle : Code :=
  [.ANDI .x19 .x19 15, .SLLI .x19 .x19 1, .ADD .x15 .x11 .x17, .ADD .x15 .x15 .x19,
   .LHU .x16 .x15 0, .SLLI .x17 .x16 5, .ADD .x18 .x10 .x17, .LD .x19 .x18 0,
   .LD .x20 .x18 8, .XOR .x19 .x19 .x12, .XOR .x20 .x20 .x13, .OR .x19 .x19 .x20]

theorem shifts {src : Reg} {index : BitVec 6} (which : src = .x12 ∨ src = .x13)
    (shift : v.toNat % 64 = index.toNat)
    (old : Here a i (.SRLI .x19 src index))
    (new : Here b j (.SRL .x19 src .x21)) :
    let t := s.setReg .x19 (s.getReg src >>> index.toNat)
    Step a h (stamp s i g stack) (stamp t (i+1) g stack) 1 ∧
    Step b h (stamp (duo s u v) j g z) (stamp (withCounter t v) (j+1) g z) 1 := by
  dsimp only
  constructor
  · apply writeOp old (by decide) _ rfl
    rcases which with rfl | rfl <;> rfl
  · let value := s.getReg src >>> index.toNat
    have q : withCounter (s.setReg .x19 value) v = (duo s u v).setReg .x19 value := by
      rw [duo, swap _ (by decide), overwrite]
    rw [q]
    apply writeOp new (by decide) _ rfl
    change some (((stamp (duo s u v) j g z).setReg .x19
      ((stamp (duo s u v) j g z).getReg src >>> (v.toNat % 64))).setPC (addr j + 4)) = _
    rw [shift]
    rcases which with rfl | rfl <;> rfl

end A156.Shrink.Probe
