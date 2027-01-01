-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeCalc

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
variable {im : Image} {s : MachineState} {p z q n b v k : Nat} {prev cnt : Word} {d : Shape}

def store : Code := [.SD .x6 .x14 0,.SD .x6 .x11 8,.SD .x6 .x12 16,.SD .x6 .x16 24,
    .SD .x6 .x17 32,.SD .x6 .x18 40]
def bump : Code := [.ADDI .x3 .x3 1,.ADDI .x6 .x6 48,.ADD .x8 .x8 .x15]

theorem put {r : Reg} {imm : BitVec 12}
    (loc : Here im b (.SD .x6 r imm)) (off : signExtend12 imm = w k)
    (ptr : s.getReg .x6 = w q) (reg : s.getReg r = w v) (al : (q+k)%8=0)
    (lim : q+k+8 ≤ 2^24) :
    Goes im b (b+1) s (wr s (q+k) (w v)) 1 ∧ Wrote s (wr s (q+k) (w v)) (q+k) [v] := by
  have e : s.getReg .x6 + signExtend12 imm = w (q+k) := by rw [ptr,off,w_add]
  refine ⟨?_,Wrote.single al lim rfl⟩
  apply Goes.one loc
  have safe : memoryArgumentsValid (s.setPC (addr b)) (.SD .x6 r imm) = true := by
    change accessValid (s.getReg .x6 + signExtend12 imm) 8 = true
    rw [e]
    exact access lim al
  simp only [ordinaryStep,safe,↓reduceIte,execInstrBr,MachineState.getReg_setPC,reg,e,
    show (s.setPC (addr b)).pc = addr b from rfl,←addr_succ]
  rfl

theorem nat_word (x : Word) : w x.toNat = x := by simp [w]

theorem store_ok (loc : Located im b store) (a : Ports s p z q n) (h : Phase5 s d prev cnt)
    (al : q%8=0) (sp : q+48 ≤ 2^24) :
    ∃ u, Goes im b (b+6) s u 6 ∧ Fixed s u ∧ Wrote s u q (d.row prev cnt) ∧
      Ports u p z q n ∧ Phase5 u d prev cnt := by
  let x0 := (d.w0 prev).toNat
  let x1 := (d.w1 prev cnt).toNat
  let x2 := d.cap
  let x3 := d.w3.toNat
  let x4 := (d.w4 cnt).toNat
  let x5 := (d.w5 cnt).toNat
  let s1 := wr s q (w x0)
  let s2 := wr s1 (q+8) (w x1)
  let s3 := wr s2 (q+16) (w x2)
  let s4 := wr s3 (q+24) (w x3)
  let s5 := wr s4 (q+32) (w x4)
  let s6 := wr s5 (q+40) (w x5)
  obtain ⟨g0,w0⟩ := put (s:=s) (k:=0) (v:=x0) loc.head rfl a.dst
    (h.r14.trans (nat_word _).symm) al (by omega)
  obtain ⟨g1,w1⟩ := put (s:=s1) (k:=8) (v:=x1) loc.tail.head rfl a.dst
    (h.r11.trans (nat_word _).symm) (by omega) (by omega)
  obtain ⟨g2,w2⟩ := put (s:=s2) (k:=16) (v:=x2) loc.tail.tail.head rfl a.dst h.r12
    (by omega) (by omega)
  obtain ⟨g3,w3⟩ := put (s:=s3) (k:=24) (v:=x3) loc.tail.tail.tail.head rfl a.dst
    (h.r16.trans (nat_word _).symm) (by omega) (by omega)
  obtain ⟨g4,w4⟩ := put (s:=s4) (k:=32) (v:=x4) loc.tail.tail.tail.tail.head rfl a.dst
    (h.r17.trans (nat_word _).symm) (by omega) (by omega)
  obtain ⟨g5,w5⟩ := put (s:=s5) (k:=40) (v:=x5) loc.tail.tail.tail.tail.tail.head rfl a.dst
    (h.r18.trans (nat_word _).symm) (by omega) (by omega)
  exact ⟨s6,((((g0.trans g1).trans g2).trans g3).trans g4).trans g5,⟨rfl,fun _ _ => rfl⟩,
    w0.cons (w1.cons (w2.cons (w3.cons (w4.cons w5)))),⟨a.src,a.data,a.stop,a.dst⟩,
    ⟨h.r7,h.r8,h.r11,h.r12,h.r14,h.r15,h.r16,h.r17,h.r18⟩⟩

theorem bump_ok (loc : Located im b bump) (a : Ports s p z q (n+1)) (h : Phase5 s d prev cnt) :
    Goes im b (b+3) s (run s bump) 3 ∧ Fixed s (run s bump) ∧ (run s bump).mem = s.mem ∧
      Args (run s bump) (p+1) z (q+48) n (d.base prev) (d.count cnt+d.leaf) := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,rfl,?_,a.data,?_,?_,h.r7,?_⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change s.getReg .x3 + w 1 = _
    rw [a.src,w_add]
  · change s.getReg .x5 = _
    rw [a.stop,show p+(n+1)=p+1+n by omega]
  · change s.getReg .x6 + w 48 = _
    rw [a.dst,w_add]
  · change s.getReg .x8 + s.getReg .x15 = _
    rw [h.r8,h.r15]

end Trees
end A156.Compact
