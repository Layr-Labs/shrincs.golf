-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.ProbeRoll

/-! Rolling the two halves of the same probe into a pair of loops. We validate
    the shift and signed loop condition on every iteration of the finite schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace A156.Shrink.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign
variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g k d p m n idx : Nat} {z v u : Word} {r : Reg} {inc : BitVec 12}

def unrolled (r : Reg) (p : Nat) : Nat → Nat → Code
  | _, 0 => []
  | idx, n+1 => oldOne r idx p n ++ unrolled r p (idx+4) n

def schedule (inc : BitVec 12) : Word → Nat → Nat → Bool
  | _, _, 0 => true
  | v, idx, n+1 =>
    let w := v + signExtend12 inc
    decide (v.toNat % 64 = (BitVec.ofNat 6 idx).toNat) &&
      (w.slt 0 == decide (n ≠ 0)) && schedule inc w (idx+4) n

theorem measured (r : Reg) (p idx n : Nat) :
    (unrolled r p idx n).length = 18*n := by
  induction n generalizing idx with
  | zero => rfl
  | succ n ih =>
    rw [unrolled, List.length_append, ih, Nat.mul_succ, Nat.add_comm]
    rfl

theorem runs (which : r = .x12 ∨ r = .x13)
    (ok : schedule inc v idx (n+1) = true)
    (pathA : Located a i (unrolled r p idx (n+1)))
    (pathB : Located b j (loop r m inc))
    (leave : Located b (j+13+m) escape)
    (fit : 18*n + p + 1 < 2^18) (hm : m = 25 ∨ m = 7)
    (yes : ∀ t, Refines a b h k d
      (stamp t (i+18*(n+1)+p) g stack) (stamp t (j+13+m+8) g z))
    (no : ∀ t w v, t.getReg .x21 = 0 → Refines a b h k d
      (stamp t (i+18*(n+1)) g stack) (stamp (duo t w v) (j+17) g z)) :
    Refines a b h (k+1) d (stamp s i g stack) (stamp (duo s u v) j g z) := by
  induction n generalizing idx i s v u with
  | zero =>
    rw [unrolled, Located.append] at pathA
    rw [schedule, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    refine one which ok.1.1 pathA.1 pathB leave fit hm ok.1.2 yes ?_
    intros t w e
    exact no _ _ _ e
  | succ n ih =>
    rw [unrolled, Located.append] at pathA
    rw [schedule, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    refine one which ok.1.1 pathA.1 pathB leave fit hm ok.1.2 yes ?_
    intro t w _
    have eq : i+18*(n+1+1) = i+18+18*(n+1) := by omega
    rw [eq] at yes no
    exact (ih (s:=t) (u:=w) (i:=i+18) ok.2 pathA.2 (by omega) yes no).mono (by omega) le_rfl

def cleanup : Code := [.SRLI .x19 .x13 60, .ADDI .x21 .x0 0, skip 4]

theorem clean (l : Here a i (.SRLI .x19 .x13 60)) (q : Located b j cleanup)
    (zero : s.getReg .x21 = 0)
    (tail : ∀ t, Refines a b h k d (stamp t (i+1) g stack) (stamp t (j+6) g z)) :
    Refines a b h k (d+2) (stamp s i g stack) (stamp (duo s u v) j g z) := by
  let x := s.getReg .x13 >>> (60:Nat)
  let t := s.setReg .x19 x
  have left : Step a h (stamp s i g stack) (stamp t (i+1) g stack) 1 :=
    writeOp (v:=x) (r:=.x19) l (by decide) rfl rfl
  have first : Step b h (stamp (duo s u v) j g z)
      (stamp (withCounter t v) (j+1) g z) 1 := by
    have e : (duo s u v).setReg .x19 x = withCounter t v := by
      rw [duo, swap _ (by decide), overwrite]
    rw [← e]
    exact writeOp (v:=x) (r:=.x19) q.head (by decide) rfl rfl
  have second : Step b h (stamp (withCounter t v) (j+1) g z)
      (stamp t (j+2) g z) 1 := by
    have f := assign (s:=withCounter t v) (h:=h) (g:=g) (z:=z) (by decide) q.tail.head
    have zt : signExtend12 0 = t.getReg .x21 := zero.symm
    rw [zt, withCounter, overwrite, identity21] at f
    exact f
  exact (together left first le_rfl
    (inserted second (inserted (jump (by decide) q.tail.tail.head) (tail t)))).mono (by omega) le_rfl

def old : Code :=
  unrolled .x12 276 0 16 ++ (unrolled .x13 6 0 15 ++ [.SRLI .x19 .x13 60])

def rolled : Code :=
  [.ADDI .x21 .x0 4032] ++ (loop .x12 25 4 ++ ([.ADDI .x21 .x0 3136] ++
  (loop .x13 7 68 ++ (cleanup ++ escape))))

theorem oldSize : old.length = 559 := by
  rw [old, List.length_append, List.length_append, measured, measured]
  rfl

theorem size : rolled.length = 42 := rfl

theorem beginLoop {x : BitVec 12} (p : Here b j (.ADDI .x21 .x0 x)) :
    Step b h (stamp (duo s u v) j g z)
      (stamp (duo s u (signExtend12 x)) (j+1) g z) 1 := by
  have f := assign (s:=duo s u v) (h:=h) (g:=g) (z:=z) (by decide) p
  simpa only [duo,withCounter,overwrite] using f

theorem roll (left : Located a i old) (right : Located b j rolled)
    (endProbe : ∀ t, Refines a b h k d (stamp t (i+564) g stack) (stamp t (j+47) g z))
    (tail : ∀ t, Refines a b h k d (stamp t (i+559) g stack) (stamp t (j+42) g z)) :
    Refines a b h (k+1) (d+4) (stamp s i g stack) (stamp s j g z) := by
  rw [old, Located.append, measured, Located.append, measured] at left
  rw [rolled, Located.append, Located.append, Located.append, Located.append,
      Located.append] at right
  obtain ⟨l12,l13,last⟩ := left
  obtain ⟨init12,r12,init13,r13,flush,done⟩ := right
  have entry : Step b h (stamp s j g z)
      (stamp (duo s (s.getReg .x19) (signExtend12 4032)) (j+1) g z) 1 := by
    rw [duo, identity19]
    exact assign (by decide) init12.head
  refine inserted entry (runs (n:=15) (i:=i) (j:=j+1) (.inl rfl) (by decide)
    l12 r12 done (by decide) (.inl rfl) ?_ ?_)
  · intro t
    exact (endProbe t).mono le_rfl (by omega)
  intro t w w' _
  refine inserted (beginLoop init13.head) ?_
  refine Refines.mono (runs (k:=k) (n:=14) (i:=i+288) (j:=j+19) (.inr rfl)
    (by decide) l13 r13 done (by decide) (.inr rfl) ?_ ?_) (by omega) le_rfl
  · intro t
    exact (endProbe t).mono le_rfl (by omega)
  · intro t _ _ zero
    exact clean last.head flush zero tail

end A156.Shrink.Probe
