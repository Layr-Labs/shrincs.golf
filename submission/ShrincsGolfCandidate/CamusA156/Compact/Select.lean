-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Pick

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root
open A156.Fts
open A156.VerifyWalk.Ranks (foldDigits)
variable {im : Image} {s t u : MachineState} {b j z acc a p d r fuel : Nat}

theorem select (loc : Located im b pick) (hj : j < 6) (ha : a ≤ 16)
    (h : Trial s z j acc a p d r) (count : fuel+d = min 10 a) :
    ∃ t, Goes im b (b+11) s t (11*fuel+6) ∧ Stable s t ∧
      Trial t z j acc a p (pickDigit (choices j a p) fuel d r).1
        (pickDigit (choices j a p) fuel d r).2 := by
  induction fuel generalizing s d r
  all_goals
    have L : Located im (b+2) (probe ++ ([.BLTU .x5 .x13 (bOff 5 11)] ++ (advance ++
        [.JAL .x0 (Shrink.atDist 10 0)]))) := loc.tail.tail
    have top := eqStep (b:=b) (i:=0) (j:=11) (x:=.x10) (y:=.x11) loc.head rfl s
    have lim := ltStep (b:=b) (i:=1) (j:=11) (x:=.x6) (y:=.x12) loc.tail.head rfl s
    have hp : parity j p d < 2 := Nat.mod_lt _ (by decide)
    have hd := h.limit
    simp only [h.digit,h.base.cap,w_eq (a:=d) (b:=10) (by omega) (by decide)] at top
    rw [h.key,h.base.two,w_nat (by omega),w_nat (by decide)] at lim
  case zero =>
    rw [pickDigit]
    by_cases ten : d = 10
    · rw [if_pos ten] at top
      exact ⟨s,top.relax (by decide),.refl,h⟩
    · rw [if_neg ten] at top
      rw [if_pos (by omega)] at lim
      exact ⟨s,(top.trans lim).relax (by decide),.refl,h⟩
  case succ fuel ih =>
    rw [if_neg (by omega)] at top
    rw [if_neg (by omega)] at lim
    obtain ⟨read,st,h',key,hk⟩ := probe_step (front L) h hj ha
    have L' : Located im (b+5) ([.BLTU .x5 .x13 (bOff 5 11)] ++ advance ++
        [.JAL .x0 (Shrink.atDist 10 0)]) := after L
    have test := ltStep (b:=b) (i:=5) (j:=11) (x:=.x5) (y:=.x13) L'.head rfl (run s probe)
    have hr := h.less
    rw [h'.rank,key,w_nat (by omega),w_nat (by omega)] at test
    have pre := (top.trans lim).trans read
    rw [pickDigit]
    by_cases yes : r < choices j a p d
    · simp only [if_pos yes] at test ⊢
      exact ⟨_,(pre.trans test).relax (by omega),st,h'⟩
    · simp only [if_neg yes] at test ⊢
      have locA : Located im (b+6) (advance ++ [.JAL .x0 (Shrink.atDist 10 0)]) := L'.tail
      obtain ⟨step,st',h''⟩ := advance_step (front locA) h' hj ha (by omega) key (by omega)
      have back := jump (b:=b) (i:=10) (j:=0) rfl (after locA).head (run (run s probe) advance)
      obtain ⟨t,g,f,t'⟩ := ih h'' (by omega)
      exact ⟨_,((((pre.trans test).trans step).trans back).trans g).relax (by omega),
        (st.trans st').trans f,t'⟩

def rotate : Code :=
  [.SLL .x13 .x10 .x9,.ADD .x8 .x8 .x13,.ADDI .x9 .x9 4,.ADDI .x14 .x14 68,
   .XORI .x7 .x7 1,.ADDI .x10 .x0 0]
def digits : Code := pick ++ (rotate ++ [.BNE .x9 .x15 (bOff 17 0)])

theorem rotate_step (loc : Located im b rotate) (h : Trial s z j acc a p d r)
    (hj : j < 6) :
    Goes im b (b+6) s (run s rotate) 6 ∧ Stable s (run s rotate) ∧
    Trial (run s rotate) z (j+1) (acc+d*2^(4*j)) (a-d) (parity j p d) 0 r := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,⟨⟨rfl,?_⟩,rfl⟩,
    ⟨h.base.table.copy rfl,?_,?_,?_,h.base.cap,h.base.two,?_,h.base.stop⟩,
    h.rank,?_,rfl,h.less,Nat.zero_le _⟩
  · intro x hx
    cases x <;> first | rfl | contradiction
  · change s.getReg .x7 ^^^ w 1 = _
    rw [h.base.odd]
    interval_cases j <;> decide +kernel
  · change s.getReg .x8 + (s.getReg .x10 <<< ((s.getReg .x9).toNat%64)) = _
    rw [h.base.sum,h.digit,h.base.shift,w_nat (by omega),Nat.mod_eq_of_lt (by omega),w_shl,w_add]
  · change s.getReg .x9 + w 4 = _
    rw [h.base.shift,w_add,show 4*j+4=4*(j+1) by omega]
  · change s.getReg .x14 + w 68 = _
    rw [h.base.ptr,w_add,show z+68*j+68=z+68*(j+1) by omega]
  · change s.getReg .x6 = _
    rw [h.key]
    simp only [Nat.sub_zero,parity,ite_self,Nat.add_zero,Nat.mod_mod]

end Root
end A156.Compact
