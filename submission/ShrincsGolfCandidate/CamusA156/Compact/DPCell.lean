-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPPlan

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def second (d : Bool) (j : Nat) := if d then -w (8*j) else w (8*j)
def bump (d : Bool) (q : Nat) := if d then q-8 else q+8
def bytes (d : Bool) := 8 * stride d

def cell (d : Bool) (j : Nat) : Code :=
  if d then [.LD .x9 .x3 (lo12 (8*j)),.LD .x10 .x5 (-lo12 (8*j)),
    .MUL .x11 .x9 .x10,.MULHU .x12 .x9 .x10,
    .ADD .x6 .x6 .x11,.SLTU .x11 .x6 .x11,.ADD .x7 .x7 .x12,
    .ADD .x7 .x7 .x11,.SD .x4 .x6 (lo12 (16*j)),.SD .x4 .x7 (lo12 (16*j+8))]
  else [.LD .x9 .x3 (lo12 (8*j)),.LD .x10 .x5 (lo12 (8*j)),.ADD .x6 .x6 .x9,
    .SUB .x6 .x6 .x10,.SD .x4 .x6 (lo12 (8*j))]

def width (d : Bool) := if d then 10 else 5

structure Ports (s : MachineState) (d : Bool) (back j p q r n : Nat) (l h : Word) : Prop where
  ra : s.getReg .x1 = addr back
  x : s.getReg .x3 + w (8*j) = w p
  y : s.getReg .x5 + second d j = w q
  z : s.getReg .x4 + w (bytes d*j) = w r
  stop : s.getReg .x8 = w (p+8*n)
  lo : s.getReg .x6 = l
  hi : s.getReg .x7 = h

variable {im : Image} {s t : MachineState} {d : Bool} {back i j p q r n x y z u : Nat}
  {l h l' h' : Word}

theorem Ports.inc (a : Ports s d back j p q r (n+1) l h)
    (ge : 8 ≤ q)
    (r1 : t.getReg .x1 = s.getReg .x1)
    (r3 : t.getReg .x3 = s.getReg .x3)
    (r4 : t.getReg .x4 = s.getReg .x4)
    (r5 : t.getReg .x5 = s.getReg .x5)
    (r8 : t.getReg .x8 = s.getReg .x8)
    (r6 : t.getReg .x6 = l') (r7 : t.getReg .x7 = h') :
    Ports t d back (j+1) (p+8) (bump d q) (r+bytes d) n l' h' := by
  refine ⟨r1.trans a.ra,?_,?_,?_,?_,r6,r7⟩
  · rw [r3,Nat.mul_add,Nat.mul_one,← w_add,← add_assoc,a.x,w_add]
  · have e := a.y
    rw [r5]
    cases d
    · simp only [second,bump,↓reduceIte,Bool.false_eq_true] at e ⊢
      rw [Nat.mul_add,Nat.mul_one,← w_add,← add_assoc,e,w_add]
    · simp only [second,bump,↓reduceIte] at e ⊢
      rw [Nat.mul_add,Nat.mul_one,← w_add,neg_add,← add_assoc,e,dec ge]
  · rw [r4,Nat.mul_add,Nat.mul_one,← w_add,← add_assoc,a.z,w_add]
  · rw [r8,a.stop,show p+8*(n+1)=p+8+8*n by omega]

structure Space (d : Bool) (p q r : Nat) : Prop where
  px : p%8=0
  py : q%8=0
  pz : r%8=0
  cx : p+8 ≤ 2^24
  cy : q+8 ≤ 2^24
  cz : r+bytes d ≤ 2^24
  first : 8 ≤ q

theorem offsets (j : Fin 8) :
    signExtend12 (lo12 (8*j.val)) = w (8*j.val) ∧
    signExtend12 (-lo12 (8*j.val)) = -w (8*j.val) ∧
    signExtend12 (lo12 (16*j.val)) = w (16*j.val) ∧
    signExtend12 (lo12 (16*j.val+8)) = w (16*j.val+8) := by
  revert j
  decide +kernel

theorem simple (loc : Located im i (cell false j)) (hj : j < 8)
    (a : Ports s false back j p q r (n+1) l h) (sp : Space false p q r)
    (rx : rd s p = w x) (ry : rd s q = w y)
    (eq : rise l (w x) (w y) = w z) :
    ∃ t, Goes im i (i+5) s t 5 ∧ Wrote s t r [z] ∧
      Ports t false back (j+1) (p+8) (q+8) (r+8) n (w z) h := by
  have off := (offsets ⟨j,hj⟩).1
  change signExtend12 (lo12 (8*j)) = w (8*j) at off
  have xx : s.getReg .x3 + signExtend12 (lo12 (8*j)) = w p := by rw [off];exact a.x
  have yy : s.getReg .x5 + signExtend12 (lo12 (8*j)) = w q := by rw [off];exact a.y
  have zz : s.getReg .x4 + signExtend12 (lo12 (8*j)) = w r := by rw [off];exact a.z
  have good : safeSeq s (cell false j) := by
    refine ⟨?_,?_,rfl,rfl,?_,trivial⟩
    · change accessValid (s.getReg .x3 + signExtend12 (lo12 (8*j))) 8 = true
      rw [xx]; exact access sp.cx sp.px
    · change accessValid (s.getReg .x5 + signExtend12 (lo12 (8*j))) 8 = true
      rw [yy]; exact access sp.cy sp.py
    · change accessValid (s.getReg .x4 + signExtend12 (lo12 (8*j))) 8 = true
      rw [zz]; exact access sp.cz sp.pz
  have val : (run s (cell false j)).getReg .x6 = w z := by
    change rise (s.getReg .x6) (s.getMem (s.getReg .x3 + signExtend12 (lo12 (8*j))))
      (s.getMem (s.getReg .x5 + signExtend12 (lo12 (8*j)))) = _
    rw [xx,yy,a.lo]
    exact (congrArg₂ (rise l) rx ry).trans eq
  refine ⟨_,straight loc rfl good,Wrote.single sp.pz sp.cz ?_,
    a.inc sp.first rfl rfl rfl rfl rfl val a.hi⟩
  change (s.setMem (s.getReg .x4 + signExtend12 (lo12 (8*j))) ((run s (cell false j)).getReg .x6)).mem = _
  rw [zz,val]
  rfl

end DP
end A156.Compact
