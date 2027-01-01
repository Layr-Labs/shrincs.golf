-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Pick
import ShrincsGolfCandidate.CamusA156.Compact.Write

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign

def hi20 (x : Nat) := BitVec.ofNat 20 ((x+2048)/4096)
def lo12 (x : Nat) := BitVec.ofNat 12 x
def load (r : Reg) (x : Nat) : Code := [.LUI r (hi20 x), .ADDI r r (lo12 x)]
def constant (x : Nat) : Word :=
  BitVec.signExtend 64 (BitVec.zeroExtend 32 (hi20 x) <<< 12) + signExtend12 (lo12 x)
def enc (x : Nat) : Bool := constant x == w x

theorem const_eq {x : Nat} (h : enc x = true) : constant x = w x := beq_iff_eq.mp h

namespace Copy
variable {im : Image} {s t : MachineState} {b p q n v : Nat} {xs : List Nat}

def args (p q n : Nat) := load .x3 p ++ load .x4 q ++ load .x5 (q+8*n)
def pass : Code := [.LD .x6 .x3 0,.SD .x4 .x6 0,.ADDI .x3 .x3 8,.ADDI .x4 .x4 8]
def loop : Code := pass ++ [.BNE .x4 .x5 (bOff 4 0)]
def code (p q n : Nat) := args p q n ++ loop
def ready (p q n : Nat) := enc p && enc q && enc (q+8*n)

structure Fit (p q n : Nat) : Prop where
  inAl : p%8=0
  outAl : q%8=0
  inB : p+8*n ≤ 2^24
  outB : q+8*n ≤ 2^24
  sep : p+8*n ≤ q ∨ q+8*n ≤ p

structure At (s : MachineState) (p q n : Nat) : Prop where
  fit : Fit p q n
  src : s.getReg .x3 = w p
  dst : s.getReg .x4 = w q
  stop : s.getReg .x5 = w (q+8*n)

theorem beginCopy (loc : Located im b (args p q n)) (f : Fit p q n) (valid : ready p q n = true)
    (s : MachineState) :
    Goes im b (b+6) s (run s (args p q n)) 6 ∧ Fixed s (run s (args p q n)) ∧
    (run s (args p q n)).mem = s.mem ∧ At (run s (args p q n)) p q n := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true] at valid
  have g : Goes im b (b+6) s (run s (args p q n)) 6 :=
    straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine ⟨g,⟨rfl,?_⟩,rfl,f,const_eq valid.1.1,const_eq valid.1.2,const_eq valid.2⟩
  intro x hx
  cases x <;> first | contradiction | rfl

theorem step (loc : Located im b loop) (h : At s p q (n+1)) (read : rd s p = w v) :
    Goes im b (if n=0 then b+5 else b) s (run s pass) 5 ∧ Fixed s (run s pass) ∧
    Wrote s (run s pass) q [v] ∧ At (run s pass) (p+8) (q+8) n := by
  have a := h.fit.inAl
  have c := h.fit.outAl
  have u := h.fit.inB
  have e := h.fit.outB
  have d := h.fit.sep
  have x : s.getReg .x3 + signExtend12 0 = w p := by
    rw [h.src,show signExtend12 0 = 0 from rfl,add_zero]
  have y : s.getReg .x4 + signExtend12 0 = w q := by
    rw [h.dst,show signExtend12 0 = 0 from rfl,add_zero]
  have good : safeSeq s pass := by
    refine ⟨?_,?_,rfl,rfl,trivial⟩
    · change accessValid (s.getReg .x3 + signExtend12 0) 8 = true
      rw [x]
      exact access (by omega) a
    · change accessValid (s.getReg .x4 + signExtend12 0) 8 = true
      rw [y]
      exact access (by omega) c
  have f : At (run s pass) (p+8) (q+8) n := by
    refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,?_,?_,?_⟩
    · change s.getReg .x3 + w 8 = _
      rw [h.src,w_add]
    · change s.getReg .x4 + w 8 = _
      rw [h.dst,w_add]
    · change s.getReg .x5 = _
      rw [h.stop,show q+8*(n+1)=q+8+8*n by omega]
  unfold loop at loc
  have back := neStep (b:=b) (i:=4) (j:=0) (x:=.x4) (y:=.x5) (after loc).head rfl (run s pass)
  have ne : w (q+8) ≠ w (q+8+8*n) ↔ n ≠ 0 := by
    simp only [ne_eq,w_eq (a:=q+8) (b:=q+8+8*n) (by omega) (by omega)]
    omega
  simp only [f.dst,f.stop,ne,ite_not,Nat.add_zero] at back
  refine ⟨(straight (front loc) rfl good).trans back,⟨rfl,?_⟩,Wrote.single c (by omega) ?_,f⟩
  · intro r hr
    cases r <;> first | contradiction | rfl
  · change (s.setMem (s.getReg .x4 + signExtend12 0) (s.getMem (s.getReg .x3 + signExtend12 0))).mem = _
    rw [x,y,← read]
    rfl

theorem fill (loc : Located im b loop) (h : At s p q xs.length) (src : Words s p xs) :
    ∃ t, Goes im (if xs.length=0 then b+5 else b) (b+5) s t (5*xs.length) ∧ Fixed s t ∧
      Wrote s t q xs := by
  induction xs generalizing s p q with
  | nil =>
    exact ⟨s,.refl,.refl,.nil h.fit.outAl h.fit.outB⟩
  | cons v xs ih =>
    rw [List.length_cons] at h
    obtain ⟨head,rest⟩ := Words.cons.mp src
    obtain ⟨g,f,wrt,next⟩ := step loc h head
    have read : Words (run s pass) (p+8) xs := by
      have u := h.fit.inB
      have d := h.fit.sep
      apply rest.localize wrt.window.plain (by omega)
      rw [List.length_singleton]
      omega
    obtain ⟨t,g',f',wrt'⟩ := ih next read
    rw [List.length_cons]
    exact ⟨_,(g.trans g').relax (by omega),f.trans f',wrt.cons wrt'⟩

theorem sound (loc : Located im b (code p q n)) (valid : ready p q n = true)
    (fit : Fit p q n) (pos : 0 < n) (len : xs.length = n) (src : Words s p xs) :
    ∃ t, Goes im b (b+11) s t (6+5*n) ∧ Fixed s t ∧ Wrote s t q xs := by
  subst n
  unfold code at loc
  obtain ⟨g,f,eq,h⟩ := beginCopy (front loc) fit valid s
  obtain ⟨t,g',f',wrt⟩ := fill (after loc) h (src.copy eq)
  rw [if_neg (by omega)] at g'
  exact ⟨_,g.trans g',f.trans f',wrt.left eq⟩

end Copy
end A156.Compact
