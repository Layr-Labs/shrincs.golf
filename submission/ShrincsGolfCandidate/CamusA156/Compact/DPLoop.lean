-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPCell

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def updates (d : Bool) : Code :=
  [.ADDI .x3 .x3 64,.ADDI .x4 .x4 (if d then 128 else 64),.ADDI .x5 .x5 (if d then -64 else 64)]

def footer (d : Bool) : Code :=
  updates d ++ [.BNE .x3 .x8 (bOff (width d*8+3) 0),.JALR .x0 .x1 0]

def body (d : Bool) : Nat → Code
  | 0 => footer d
  | n+1 => cell d (8-(n+1)) ++ body d n

def kernel (d : Bool) := body d 8
def start (d : Bool) (b j n : Nat) := if n = 0 then b+width d*8+4 else b+width d*j

variable {im : Image} {s t : MachineState} {d : Bool} {back i j p q r n b : Nat}
  {l h : Word}

theorem kernel_at (loc : Located im b (kernel d)) (j : Nat) (hj : j ≤ 8) :
    Located im (b+width d*j) (body d (8-j)) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,kernel,Nat.sub_zero] using loc
  | succ j ih =>
    specialize ih (by omega)
    rw [show 8-j=8-(j+1)+1 by omega,body] at ih
    have e := after ih
    rw [Nat.mul_succ,← Nat.add_assoc]
    have len : ∀ k, (cell d k).length = width d := by intro k;cases d <;> rfl
    rw [len] at e
    exact e

theorem cell_at (loc : Located im b (kernel d)) (hj : j < 8) :
    Located im (b+width d*j) (cell d j) := by
  have a := kernel_at loc j (by omega)
  rw [show 8-j=8-(j+1)+1 by omega,body,show 8-(8-(j+1)+1)=j by omega] at a
  exact front a

theorem foot_at (loc : Located im b (kernel d)) :
    Located im (b+width d*8) (footer d) := kernel_at loc 8 le_rfl

theorem ret (loc : Located im b (kernel d)) (ra : s.getReg .x1 = addr back) :
    Goes im (b+width d*8+4) back s s 1 := by
  have f := foot_at loc
  unfold footer at f
  apply Goes.one (after f).tail.head
  change some (s.setPC ((s.getReg .x1 + signExtend12 0) &&& ~~~(1#64))) = _
  rw [ra,show signExtend12 0 = 0 from rfl,add_zero,Shrink.aligned]

theorem wrap (loc : Located im b (kernel d)) (a : Ports s d back 8 p q r n l h)
    (bound : p+8*n ≤ 2^24) :
    ∃ t, Goes im (b+width d*8) (start d b 0 n) s t 4 ∧ t.mem = s.mem ∧
      Ports t d back 0 p q r n l h := by
  have f := foot_at loc
  unfold footer at f
  let t := run s (updates d)
  have g : Goes im (b+width d*8) (b+width d*8+3) s t 3 :=
    straight (front f) rfl ⟨rfl,rfl,rfl,trivial⟩
  have x : t.getReg .x3 = w p := a.x
  have y : t.getReg .x5 = w q := by cases d <;> exact a.y
  have z : t.getReg .x4 = w r := by cases d <;> exact a.z
  have k : Ports t d back 0 p q r n l h := by
    refine ⟨a.ra,?_,?_,?_,a.stop,a.lo,a.hi⟩
    · exact (add_zero _).trans x
    · rw [show second d 0 = 0 by cases d <;> rfl,add_zero,y]
    · rw [Nat.mul_zero,show w 0 = 0 from rfl,add_zero,z]
  have e : Here im (b+(width d*8+3)) (.BNE .x3 .x8 (bOff (width d*8+3) 0)) := by
    rw [← Nat.add_assoc]; exact (after f).head
  have o : close (width d*8+3) 0 = true := by cases d <;> rfl
  have br := neStep (b:=b) e o t
  have ne : w p ≠ w (p+8*n) ↔ n ≠ 0 := by
    rw [ne_eq,w_eq (by omega) (by omega)]
    omega
  simp only [x,k.stop,ne,ite_not,Nat.add_zero,← Nat.add_assoc] at br
  refine ⟨t,g.trans (m:=1) ?_,rfl,k⟩
  unfold start
  rw [Nat.mul_zero,Nat.add_zero]
  exact br

theorem roll (loc : Located im b (kernel d)) (hj : j < 8)
    (mod : (j+1+n)%8 = 0) (a : Ports s d back (j+1) p q r n l h)
    (bound : p+8*n ≤ 2^24) :
    ∃ t, Goes im (b+width d*j+width d) (start d b ((j+1)%8) n) s t (4*((j+1)/8)) ∧
      t.mem = s.mem ∧ Ports t d back ((j+1)%8) p q r n l h := by
  rw [Nat.add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one]
  by_cases e : j+1 = 8
  · rw [e] at a ⊢
    exact wrap loc a bound
  · rw [Nat.mod_eq_of_lt (by omega : j+1 < 8),Nat.div_eq_of_lt (by omega : j+1 < 8),start,
      if_neg (by omega)]
    exact ⟨s,.refl,rfl,a⟩

end DP
end A156.Compact
