-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Pair

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root

variable {im : Image} {s t : MachineState} {b z p n i : Nat}

theorem pair_step (loc : Located im b pairs) (h : At s z p (n+1) i) (hi : i < 8112) :
    ∃ u, Goes im b (if n=0 then b+50 else b) s u 1559 ∧ Fixed s u ∧
      Wrote s u p [pair i] ∧ At u z (p+8) n (i+1) := by
  obtain ⟨v,g,k,mem,idx,base,one,dest,last,flag⟩ := first loc h hi
  unfold pairs at loc
  obtain ⟨t,g',k',two⟩ := lookup_ok (front loc) (by omega) (h.table.copy mem) idx base
  rw [datum (by omega)] at two
  have l := after loc
  have taken := neStep (b:=b) (i:=38) (j:=43) (x:=.x19) (y:=.x0) l.head rfl t
  rw [k'.get (x:=.x19) rfl,flag,get_zero,if_pos (by decide)] at taken
  have tail := (after l.tail).tail
  obtain ⟨step,f,wrt,next⟩ := high_step (front tail) h (k'.memory.trans mem)
    ((k'.get (x:=.x3) rfl).trans idx) ((k'.get (x:=.x4) rfl).trans base)
    ((k'.get (x:=.x16) rfl).trans one) two
    ((k'.get (x:=.x17) rfl).trans dest) ((k'.get (x:=.x18) rfl).trans last)
  have back := neStep (b:=b) (i:=49) (j:=0) (x:=.x17) (y:=.x18) (after tail).head rfl (run t high)
  have lim := h.space
  have ne : w (p+8) ≠ w (p+8+8*n) ↔ n ≠ 0 := by
    simp only [ne_eq,w_eq (a:=p+8) (b:=p+8+8*n) (by omega) (by omega)]
    omega
  simp only [next.dest,next.last,ne,ite_not,Nat.add_zero] at back
  exact ⟨_,(((g.trans g').trans taken).trans step).trans back,(k.trans k'.fixed).trans f,wrt,next⟩

theorem fill (loc : Located im b pairs) (h : At s z p n i) (hi : i+n ≤ 8112) :
    ∃ t, Goes im (if n=0 then b+50 else b) (b+50) s t (1559*n) ∧ Fixed s t ∧
      Wrote s t p (pages i n) := by
  induction n generalizing s p i with
  | zero =>
    simpa only [pages,List.range'_zero,List.map_nil,↓reduceIte,Nat.mul_zero] using
      (show ∃ t, Goes im (b+50) (b+50) s t 0 ∧ Fixed s t ∧ Wrote s t p [] from
        ⟨s,.refl,.refl,.nil h.align h.space⟩)
  | succ n ih =>
    obtain ⟨t,g,k,wrt,next⟩ := pair_step loc h (by omega)
    obtain ⟨u,g',k',wrt'⟩ := ih next (by omega)
    have pgs : pages i (n+1) = pair i :: pages (i+1) n := by
      rw [pages,List.range'_succ,List.map_cons]; rfl
    rw [pgs]
    exact ⟨u,(g.trans g').relax (by omega),k.trans k',wrt.cons wrt'⟩

def tailPages := (List.range' 8112 115).map pair
theorem pages_len (i n : Nat) : (pages i n).length = n := by
  simp only [pages,List.length_map,List.length_range']
theorem tail_len : tailPages.length=115 := pages_len _ _
theorem split : Alphabet.pages = pages 0 8112 ++ tailPages := by
  unfold Alphabet.pages pages tailPages
  rw [← List.map_append,List.range_eq_range']
  have r := List.range'_append (s:=0) (m:=8112) (n:=115) (step:=1)
  simp only [Nat.zero_add,Nat.one_mul] at r
  rw [r]
  rfl

end Root
end A156.Compact
