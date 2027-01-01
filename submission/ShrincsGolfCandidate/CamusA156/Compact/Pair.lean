-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Lookup
import ShrincsGolfCandidate.CamusA156.Compact.Write

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root

variable {im : Image} {s t u : MachineState} {b z p n i : Nat}

theorem Stable.fixed (h : Stable s t) : Fixed s t :=
  h.toKeep.restrict (by intro r hr;cases r <;> first | contradiction | rfl)

def low : Code := [.ADDI .x16 .x8 0,.ADDI .x3 .x3 1,.ADDI .x19 .x0 1]
def high : Code := [.SLLI .x8 .x8 32,.ADD .x16 .x16 .x8,.SD .x17 .x16 0,
  .ADDI .x17 .x17 8,.ADDI .x3 .x3 1,.ADDI .x19 .x0 0]
def pairs : Code := lookup ++
  (.BNE .x19 .x0 (bOff 38 43) :: (low ++
  (.JAL .x0 (Shrink.atDist 42 0) :: (high ++ [.BNE .x17 .x18 (bOff 49 0)]))))
def pair (i : Nat) := Setup.twin (Alphabet.datum (2*i)) (Alphabet.datum (2*i+1))
def pages (i n : Nat) := (List.range' i n).map pair

structure At (s : MachineState) (z p n i : Nat) : Prop where
  table : Table s z
  sep : z+408 ≤ p
  align : p%8=0
  space : p+8*n ≤ 2^24
  index : s.getReg .x3 = w (2*i)
  data : s.getReg .x4 = w z
  dest : s.getReg .x17 = w p
  last : s.getReg .x18 = w (p+8*n)
  flag : s.getReg .x19 = 0

theorem first (loc : Located im b pairs) (h : At s z p n i) (hi : i < 8112) :
    ∃ u, Goes im b b s u 778 ∧ Fixed s u ∧ u.mem = s.mem ∧
      u.getReg .x3 = w (2*i+1) ∧ u.getReg .x4 = w z ∧
      u.getReg .x16 = w (Alphabet.datum (2*i)) ∧ u.getReg .x17 = w p ∧
      u.getReg .x18 = w (p+8*n) ∧ u.getReg .x19 = 1 := by
  unfold pairs at loc
  obtain ⟨t,g,k,out⟩ := lookup_ok (front loc) (by omega) h.table h.index h.data
  have l := after loc
  have branch0 := neStep (b:=b) (i:=38) (j:=43) (x:=.x19) (y:=.x0) l.head rfl t
  rw [k.get (x:=.x19) rfl,h.flag,get_zero,if_neg (by simp)] at branch0
  have keep : Fixed t (run t low) := by
    refine ⟨rfl,?_⟩
    intro x hx
    cases x <;> first | contradiction | rfl
  have step : Goes im (b+39) (b+42) t (run t low) 3 :=
    straight (front l.tail) rfl ⟨rfl,rfl,rfl,trivial⟩
  have back := jump (b:=b) (i:=42) (j:=0) rfl (after l.tail).head (run t low)
  refine ⟨_,((g.trans branch0).trans step).trans back,k.fixed.trans keep,k.memory,?_,
    (k.get (x:=.x4) rfl).trans h.data,?_,(k.get (x:=.x17) rfl).trans h.dest,
    (k.get (x:=.x18) rfl).trans h.last,rfl⟩
  · change t.getReg .x3 + w 1 = _
    rw [k.get (x:=.x3) rfl,h.index,w_add]
  · change t.getReg .x8 + (0:Word) = _
    rw [add_zero,out,datum (by omega)]

theorem high_step (loc : Located im b high) (h : At s z p (n+1) i)
    (m : t.mem = s.mem) (idx : t.getReg .x3 = w (2*i+1)) (base : t.getReg .x4 = w z)
    (one : t.getReg .x16 = w (Alphabet.datum (2*i))) (two : t.getReg .x8 = w (Alphabet.datum (2*i+1)))
    (dest : t.getReg .x17 = w p) (last : t.getReg .x18 = w (p+8*(n+1))) :
    Goes im b (b+6) t (run t high) 6 ∧ Fixed t (run t high) ∧
    Wrote s (run t high) p [pair i] ∧ At (run t high) z (p+8) n (i+1) := by
  have a := h.align
  have lim := h.space
  have sep := h.sep
  have eq : t.getReg .x17 + signExtend12 0 = w p := by
    rw [dest,show signExtend12 0 = 0 from rfl,add_zero]
  have prod : t.getReg .x16 + (t.getReg .x8 <<< 32) = w (pair i) := by
    rw [one,two,w_shl,w_add,pair,Setup.twin,Nat.mul_comm _ (2^32)]
  have effect : (run t high).mem = (wr t p (w (pair i))).mem := by
    change (t.setMem (t.getReg .x17 + signExtend12 0)
      (t.getReg .x16 + (t.getReg .x8 <<< 32))).mem = _
    rw [eq,prod]
    rfl
  have wrt : Wrote s (run t high) p [pair i] := (Wrote.single a (by omega) effect).left m
  refine ⟨straight loc rfl ⟨rfl,rfl,?_,rfl,rfl,rfl,trivial⟩,⟨rfl,?_⟩,wrt,
    ⟨h.table.space,h.table.align,wrt.after h.table.data (by rw [size];omega)⟩,
    by omega,by omega,by omega,?_,base,?_,?_,rfl⟩
  · change accessValid (t.getReg .x17 + signExtend12 0) 8 = true
    rw [eq]
    exact access (by omega) a
  · intro x hx
    cases x <;> first | contradiction | rfl
  · change t.getReg .x3 + w 1 = _
    rw [idx,w_add,show 2*i+1+1=2*(i+1) by omega]
  · change t.getReg .x17 + w 8 = _
    rw [dest,w_add]
  · change t.getReg .x18 = _
    rw [last,show p+8*(n+1)=p+8+8*n by omega]

end Root
end A156.Compact
