-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPCell

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def multiply (j : Nat) : Code :=
  [.LD .x9 .x3 (lo12 (8*j)),.LD .x10 .x5 (-lo12 (8*j)),
   .MUL .x11 .x9 .x10,.MULHU .x12 .x9 .x10]
def addWide : Code :=
  [.ADD .x6 .x6 .x11,.SLTU .x11 .x6 .x11,.ADD .x7 .x7 .x12,.ADD .x7 .x7 .x11]
def storeWide (j : Nat) : Code :=
  [.SD .x4 .x6 (lo12 (16*j)),.SD .x4 .x7 (lo12 (16*j+8))]

variable {im : Image} {s t : MachineState} {back i j p q r n x y z u : Nat} {l h : Word}

theorem product (loc : Located im i (multiply j)) (hj : j < 8)
    (a : Ports s true back j p q r n l h) (sp : Space true p q r)
    (rx : rd s p = w x) (ry : rd s q = w y) :
    ∃ t, Goes im i (i+4) s t 10 ∧ t.mem = s.mem ∧ Ports t true back j p q r n l h ∧
      t.getReg .x11 = w x * w y ∧ t.getReg .x12 = rv64_mulhu (w x) (w y) := by
  obtain ⟨o1,o2,_,_⟩ := offsets ⟨j,hj⟩
  have xx : s.getReg .x3 + signExtend12 (lo12 (8*j)) = w p := by rw [o1];exact a.x
  have yy : s.getReg .x5 + signExtend12 (-lo12 (8*j)) = w q := by rw [o2];exact a.y
  have good : safeSeq s (multiply j) := by
    refine ⟨?_,?_,rfl,rfl,trivial⟩
    · change accessValid (s.getReg .x3 + signExtend12 (lo12 (8*j))) 8 = true
      rw [xx]; exact access sp.cx sp.px
    · change accessValid (s.getReg .x5 + signExtend12 (-lo12 (8*j))) 8 = true
      rw [yy]; exact access sp.cy sp.py
  refine ⟨run s (multiply j),straight loc rfl good,rfl,⟨a.ra,a.x,a.y,a.z,a.stop,a.lo,a.hi⟩,?_,?_⟩
  · change s.getMem (s.getReg .x3 + signExtend12 (lo12 (8*j))) *
       s.getMem (s.getReg .x5 + signExtend12 (-lo12 (8*j))) = _
    rw [xx,yy]
    exact congrArg₂ (· * ·) rx ry
  · change rv64_mulhu (s.getMem (s.getReg .x3 + signExtend12 (lo12 (8*j))))
      (s.getMem (s.getReg .x5 + signExtend12 (-lo12 (8*j)))) = _
    rw [xx,yy]
    exact congrArg₂ rv64_mulhu rx ry

theorem accumulate (loc : Located im i addWide) (a : Ports s true back j p q r n l h)
    (px : s.getReg .x11 = w x * w y) (py : s.getReg .x12 = rv64_mulhu (w x) (w y))
    (eq : low l (w x) (w y) = w z) (eq' : high l h (w x) (w y) = w u) :
    ∃ t, Goes im i (i+4) s t 4 ∧ t.mem = s.mem ∧ Ports t true back j p q r n (w z) (w u) := by
  refine ⟨run s addWide,straight loc rfl ⟨rfl,rfl,rfl,rfl,trivial⟩,
    rfl,a.ra,a.x,a.y,a.z,a.stop,?_,?_⟩
  · change s.getReg .x6 + s.getReg .x11 = _
    rw [a.lo,px];exact eq
  · change s.getReg .x7 + s.getReg .x12 +
      (if (s.getReg .x6+s.getReg .x11).ult (s.getReg .x11) then 1 else 0 : Word) = _
    rw [a.hi,py,a.lo,px];exact eq'

theorem record (loc : Located im i (storeWide j)) (hj : j < 8)
    (a : Ports s true back j p q r (n+1) (w z) (w u)) (sp : Space true p q r) :
    ∃ t, Goes im i (i+2) s t 2 ∧ Wrote s t r [z,u] ∧
      Ports t true back (j+1) (p+8) (q-8) (r+16) n (w z) (w u) := by
  obtain ⟨_,_,o3,o4⟩ := offsets ⟨j,hj⟩
  have zz : s.getReg .x4 + signExtend12 (lo12 (16*j)) = w r := by rw [o3];exact a.z
  have uu : s.getReg .x4 + signExtend12 (lo12 (16*j+8)) = w (r+8) := by
    rw [o4,← w_add,← add_assoc,← o3,zz,w_add]
  have cap : r + 16 ≤ 2^24 := sp.cz
  have al := sp.pz
  have good : safeSeq s (storeWide j) := by
    refine ⟨?_,?_,trivial⟩
    · change accessValid (s.getReg .x4 + signExtend12 (lo12 (16*j))) 8 = true
      rw [zz]; exact access (by omega) al
    · change accessValid (s.getReg .x4 + signExtend12 (lo12 (16*j+8))) 8 = true
      rw [uu]; exact access (by omega) (by omega)
  have one : Wrote s (wr s r (w z)) r [z] := Wrote.single al (by omega) rfl
  refine ⟨run s (storeWide j),straight loc rfl good,one.cons (Wrote.single (by omega) (by omega) ?_),
    a.inc sp.first rfl rfl rfl rfl rfl a.lo a.hi⟩
  change ((s.setMem (s.getReg .x4 + signExtend12 (lo12 (16*j))) (s.getReg .x6)).setMem
    (s.getReg .x4 + signExtend12 (lo12 (16*j+8))) (s.getReg .x7)).mem = _
  rw [zz,uu,a.lo,a.hi]
  rfl

theorem double (loc : Located im i (cell true j)) (hj : j < 8)
    (a : Ports s true back j p q r (n+1) l h) (sp : Space true p q r)
    (rx : rd s p = w x) (ry : rd s q = w y)
    (eq : low l (w x) (w y) = w z) (eq' : high l h (w x) (w y) = w u) :
    ∃ t, Goes im i (i+10) s t 16 ∧ Wrote s t r [z,u] ∧
      Ports t true back (j+1) (p+8) (q-8) (r+16) n (w z) (w u) := by
  change Located im i (multiply j ++ (addWide ++ storeWide j)) at loc
  obtain ⟨s1,g1,m1,a1,px,py⟩ := product (front loc) hj a sp rx ry
  obtain ⟨s2,g2,m2,a2⟩ := accumulate (front (after loc)) a1 px py eq eq'
  obtain ⟨s3,g3,m3,a3⟩ := record (after (after loc)) hj a2 sp
  exact ⟨_,(g1.trans g2).trans g3,m3.left (m2.trans m1),a3⟩
end DP
end A156.Compact
