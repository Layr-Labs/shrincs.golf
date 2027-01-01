-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Tokens

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
variable {im : Image} {s : MachineState} {p z q n i b : Nat} {xs : List Nat} {prev cnt : Word}

def address : Code := [.LBU .x9 .x3 0,.SLLI .x9 .x9 5,.ADD .x9 .x4 .x9]
def fetchRow : Code := [.LD .x10 .x9 0,.LD .x11 .x9 8,.LD .x12 .x9 16,.LD .x13 .x9 24]
def fetchShape := address ++ fetchRow

structure Loaded (s : MachineState) (d : Shape) : Prop where
  addr : s.getReg .x10 = w d.addr
  kids : s.getReg .x11 = w d.kids
  cap : s.getReg .x12 = w d.cap
  info : s.getReg .x13 = w d.info

theorem address_ok (loc : Located im b address) (arg : Args s p z q (xs.length+1) prev cnt)
    (h : Context s p z q (i::xs)) :
    Goes im b (b+3) s (run s address) 3 ∧ (run s address).getReg .x9 = w (z+32*i) := by
  have l := h.srcEnd
  have u := h.space
  rw [List.length_cons] at l u
  have e : s.getReg .x3 + signExtend12 0 = w p := by
    rw [arg.src,show signExtend12 0 = 0 from rfl,add_zero]
  refine ⟨straight loc rfl ⟨?_,rfl,rfl,trivial⟩,?_⟩
  · change accessValid (s.getReg .x3 + signExtend12 0) 1 = true
    rw [e]
    exact access (by omega) (by omega)
  · change s.getReg .x4 + ((s.getByte (s.getReg .x3 + signExtend12 0)).zeroExtend 64 <<< 5) = _
    have x : (s.getByte (w p)).zeroExtend 64 = w i := by
      rw [← h.src.head]
      unfold w
      rw [BitVec.ofNat_toNat]
    rw [e,x,arg.data,w_shl,w_add,Nat.mul_comm i]
    rfl

theorem fetch_ok {d : Shape} (loc : Located im b fetchRow) (ptr : s.getReg .x9 = w p)
    (ok : p%8=0) (bound : p+32 ≤ 2^24) (read : Words s p d.words) :
    Goes im b (b+4) s (run s fetchRow) 4 ∧ Loaded (run s fetchRow) d := by
  have a : s.getReg .x9 + signExtend12 0 = w p := by rw [ptr,show signExtend12 0 = 0 from rfl,add_zero]
  have c : s.getReg .x9 + signExtend12 8 = w (p+8) := by rw [ptr]; exact w_add p 8
  have e : s.getReg .x9 + signExtend12 16 = w (p+16) := by rw [ptr]; exact w_add p 16
  have f : s.getReg .x9 + signExtend12 24 = w (p+24) := by rw [ptr]; exact w_add p 24
  refine ⟨straight loc rfl ⟨?_,?_,?_,?_,trivial⟩,?_,?_,?_,?_⟩
  · change accessValid (s.getReg .x9 + signExtend12 0) 8 = true
    rw [a]; exact access (by omega) ok
  · change accessValid (s.getReg .x9 + signExtend12 8) 8 = true
    rw [c]; exact access (by omega) (by omega)
  · change accessValid (s.getReg .x9 + signExtend12 16) 8 = true
    rw [e]; exact access (by omega) (by omega)
  · change accessValid (s.getReg .x9 + signExtend12 24) 8 = true
    rw [f]; exact access (by omega) (by omega)
  · change s.getMem (s.getReg .x9 + signExtend12 0) = _
    rw [a]; exact read 0 (by simp [Shape.words])
  · change s.getMem (s.getReg .x9 + signExtend12 8) = _
    rw [c]; exact read 1 (by simp [Shape.words])
  · change s.getMem (s.getReg .x9 + signExtend12 16) = _
    rw [e]; exact read 2 (by simp [Shape.words])
  · change s.getMem (s.getReg .x9 + signExtend12 24) = _
    rw [f]; exact read 3 (by simp [Shape.words])

theorem read_ok (loc : Located im b fetchShape) (arg : Args s p z q (xs.length+1) prev cnt)
    (h : Context s p z q (i::xs)) :
    ∃ t, Goes im b (b+7) s t 7 ∧ Fixed s t ∧ t.mem = s.mem ∧
      Args t p z q (xs.length+1) prev cnt ∧ Loaded t (record i) := by
  have lim := h.tabEnd
  have u := h.space
  have a := h.align
  have v := h.valid
  rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at v
  unfold fetchShape at loc
  obtain ⟨g,ptr⟩ := address_ok (front loc) arg h
  have data : Words (run s address) (z+32*i) (record i).words :=
    (in_table (ds:=shapes) (i:=i) h.data (by rw [shapes_len];exact v.1)).copy rfl
  obtain ⟨gg,post⟩ := fetch_ok (after loc) ptr (by omega) (by omega) data
  refine ⟨_,g.trans gg,⟨rfl,?_⟩,rfl,⟨arg.src,arg.data,arg.stop,arg.dst,arg.last,arg.count⟩,post⟩
  intro x hx
  cases x <;> first | contradiction | rfl

end Trees
end A156.Compact
