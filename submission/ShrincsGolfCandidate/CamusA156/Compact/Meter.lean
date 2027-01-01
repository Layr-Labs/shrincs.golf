-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Plain

/-! Charge several consecutive, query-free pieces at entry.  If the combined
    charge fails, the original must either fault in the intervening code or fail
    at one of its own checks, without issuing a query. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

def subtractFee (n : Nat) : Instr := .ADDI .x31 .x31 (BitVec.ofInt 12 (-↑n))
def compactFee (n : Nat) : Code := [subtractFee n, .BGE .x31 .x0 8, .EBREAK]

def mid (s : MachineState) (i g n : Nat) (z : Word) := charged (s.setReg .x2 z) i g n

variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g w k d n : Nat} {z : Word} {xs : Code}

theorem paidStep (f : Here a i (subtractFee n)) (small : n ≤ 2048) :
    Step a h (stamp s i g z) (mid s i g n z) 1 := by
  apply stepOf f rfl
  change some (((stamp s i g z).setReg .x31
      ((stamp s i g z).getReg .x31 + signExtend12 (BitVec.ofInt 12 (-↑n)))).setPC
    ((stamp s i g z).pc + 4)) = _
  rw [stamp, cash_place, rest_eq g n small, pc_place, ← addr_succ]
  unfold place mid charged
  simp only [MachineState.setReg, MachineState.setPC]
  congr 2
  funext reg
  split <;> simp_all

theorem paidJump {v : BitVec 13} {l : Nat} (f : Here a (i+1) (.BGE .x31 .x0 v))
    (target : addr (i+1) + signExtend13 v = addr l)
    (small : n ≤ 2048) (hg : g < 2^36) (yes : n ≤ g) :
    Step a h (mid s i g n z) (stamp s l (g-n) z) 1 := by
  apply stepOf f rfl
  have cmp : (rest g n).slt 0 = false := by
    rw [rest_sign g n hg small, decide_eq_false (by omega)]
  change some (if ¬ (rest g n).slt 0 = true then
    (mid s i g n z).setPC (addr (i+1) + signExtend13 v)
    else (mid s i g n z).setPC (addr (i+1) + 4)) = _
  rw [if_pos (by simp only [cmp, Bool.false_eq_true, not_false_eq_true]), target, mid, charged, rest_nonneg g n yes]
  rfl

theorem oldYes (l : Located a i (debit n)) (small : n ≤ 2048)
    (hg : g < 2^36) (yes : n ≤ g) :
    Step a h (mid s i g n z) (stamp s (i+5) (g-n) z) 1 :=
  paidJump l.tail.head (addr_skip (i+1) 4).symm small hg yes

theorem newYes (l : Located a i (compactFee n)) (small : n ≤ 2048)
    (hg : g < 2^36) (yes : n ≤ g) :
    Step a h (mid s i g n z) (stamp s (i+3) (g-n) z) 1 :=
  paidJump l.tail.head (addr_skip (i+1) 2).symm small hg yes

theorem deniedJump {v : BitVec 13} (f : Here a (i+1) (.BGE .x31 .x0 v))
    (small : n ≤ 2048) (hg : g < 2^36) (no : g < n) :
    Step a h (mid s i g n z) ((mid s i g n z).setPC (addr (i+2))) 1 := by
  apply stepOf f rfl
  have cmp : (rest g n).slt 0 = true := by
    rw [rest_sign g n hg small, decide_eq_true no]
  change some (if ¬ (rest g n).slt 0 = true then
    (mid s i g n z).setPC (addr (i+1) + signExtend13 v)
    else (mid s i g n z).setPC (addr (i+1) + 4)) = _
  rw [if_neg (not_not.mpr cmp), ← addr_succ]

theorem rejected (l : Located a i (A156.Sign.stop true)) (p : s.pc = addr i) :
    Fails a h s 1 := by
  let u := (s.setReg .x5 1).setPC (s.pc + 4)
  let v := (u.setReg .x10 1).setPC (u.pc + 4)
  have q : u.pc = addr (i+1) := by change s.pc + 4 = _; rw [p, ← addr_succ]
  have r : v.pc = addr (i+2) := by change u.pc + 4 = _; rw [q, ← addr_succ]
  have left : Step a h s u 1 := stepOf l.head p rfl
  have right : Step a h u v 1 := stepOf l.tail.head q rfl
  apply Fails.beforeAny left le_rfl
  apply Fails.beforeAny right le_rfl
  apply Fails.terminal
  intro f
  rw [stopStep l.tail.tail.head r (by simp [v, u, MachineState.getReg, MachineState.setReg,
    MachineState.setPC])]
  rfl

abbrev Charges := List (Code × Nat)

def extra : Charges → Nat
  | [] => 0
  | (_, n) :: cs => n + extra cs

def oldTail : Charges → Code
  | [] => []
  | (l, n) :: cs => l ++ (debit n ++ oldTail cs)

def newTail : Charges → Code
  | [] => []
  | (l, _) :: cs => l ++ newTail cs

def safeCharges (cs : Charges) : Bool := cs.all fun r ↦ r.1.all plain

variable {cs : Charges}

theorem laterFails (left : Located a i (oldTail cs)) (ok : safeCharges cs = true)
    (small : extra cs ≤ 2048) (hg : g < 2^36) (low : g < extra cs) :
    Fails a h (stamp s i g stack) 1 := by
  induction cs generalizing s i g with
  | nil => rw [extra] at low; omega
  | cons row cs ih =>
    obtain ⟨l, n⟩ := row
    rw [oldTail, Located.append, Located.append] at left
    rw [extra] at low small
    simp only [safeCharges, List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨before, meter, next⟩ := left
    refine marchFails before ok.1 fun t ↦ ?_
    have hn : n ≤ 2048 := by omega
    apply Fails.beforeAny (paidStep meter.head hn) le_rfl
    by_cases e : n ≤ g
    · apply Fails.beforeAny (oldYes meter hn hg e) le_rfl
      exact ih next ok.2 (by omega) (by omega) (by omega)
    · apply Fails.beforeAny (deniedJump meter.tail.head hn hg (by omega : g < n)) le_rfl
      exact rejected meter.tail.tail rfl


theorem laterPasses (left : Located a i (oldTail cs)) (right : Located b j (newTail cs))
    (ok : safeCharges cs = true) (small : extra cs ≤ 2048)
    (hg : g < 2^36) (enough : extra cs ≤ g)
    (tail : ∀ t, Refines a b h k (d + 2 * cs.length)
      (stamp t (i+(oldTail cs).length) (g-extra cs) stack)
      (stamp t (j+(newTail cs).length) (g-extra cs) z)) :
    Refines a b h k d (stamp s i g stack) (stamp s j (g-extra cs) z) := by
  induction cs generalizing s i j g d with
  | nil => exact tail s
  | cons row cs ih =>
    obtain ⟨l, n⟩ := row
    rw [oldTail, Located.append, Located.append] at left
    rw [newTail, Located.append] at right
    rw [extra] at enough small ⊢
    simp only [safeCharges, List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨before, meter, next⟩ := left
    have hn : n ≤ 2048 := by omega
    have yes : n ≤ g := by omega
    refine Refines.mono (march (k:=k) before right.1 ok.1 ?_) (by omega) le_rfl
    intro t
    refine Refines.mono (original (paidStep meter.head hn)
      (original (k:=k) (oldYes meter hn hg yes) ?_)) (by omega) le_rfl
    rw [← Nat.sub_sub]
    refine ih next right.2 ok.2 (by omega) (by omega) (by omega) ?_
    intro t'
    have eq : (debit n).length = 5 := rfl
    specialize tail t'
    rw [oldTail, newTail, List.length_append, List.length_append, List.length_append, eq,
      List.length_cons, extra, ← Nat.sub_sub] at tail
    rw [show d + 2 * (cs.length+1) = d + 1 + 1 + 2 * cs.length by omega] at tail
    simpa only [Nat.add_assoc, eq] using tail

def oldBill (n : Nat) (cs : Charges) : Code := debit n ++ oldTail cs
def newBill (n : Nat) (cs : Charges) : Code := compactFee (n + extra cs) ++ newTail cs

theorem bill (left : Located a i (oldBill n cs)) (right : Located b j (newBill n cs))
    (ok : safeCharges cs = true) (small : n + extra cs ≤ 2048) (hg : g < 2^36)
    (tail : ∀ t w, w < 2^36 → Refines a b h k (d + 2 * cs.length)
      (stamp t (i+(oldBill n cs).length) w stack)
      (stamp t (j+(newBill n cs).length) w z)) :
    Refines a b h (k+1) d (stamp s i g stack) (stamp s j g z) := by
  rw [oldBill, Located.append] at left
  rw [newBill, Located.append] at right
  have hn : n ≤ 2048 := by omega
  refine together (paidStep left.1.head hn) (paidStep right.1.head small) le_rfl ?_
  by_cases e : n + extra cs ≤ g
  · have yes : n ≤ g := by omega
    refine Refines.mono (together (k:=k) (oldYes left.1 hn hg yes) (newYes right.1 small hg e)
      le_rfl ?_) (by omega) le_rfl
    rw [← Nat.sub_sub]
    refine laterPasses left.2 right.2 ok (by omega) (by omega) (by omega) ?_
    intro t
    have l : (debit n).length = 5 := rfl
    have r : (compactFee (n + extra cs)).length = 3 := rfl
    simpa only [oldBill, newBill, List.length_append, l, r, Nat.add_assoc] using
      tail t (g-n-extra cs) (by omega)
  · have no : g < n + extra cs := by omega
    have q := deniedJump (s:=s) (z:=z) (h:=h) right.1.tail.head small hg no
    by_cases f : n ≤ g
    · refine Refines.mono (together (k:=k) (oldYes left.1 hn hg f) q le_rfl ?_) (by omega) le_rfl
      exact Fails.breakpoint (laterFails left.2 ok (by omega) (by omega) (by omega))
        right.1.tail.tail.head rfl
    · have p := deniedJump (s:=s) (z:=stack) (h:=h) left.1.tail.head hn hg (by omega : g < n)
      refine Refines.mono (together (k:=k) p q le_rfl ?_) (by omega) le_rfl
      exact Fails.breakpoint (rejected left.1.tail.tail rfl) right.1.tail.tail.head rfl

end A156.Shrink
