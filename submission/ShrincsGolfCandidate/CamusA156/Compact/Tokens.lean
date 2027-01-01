-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeData
import ShrincsGolfCandidate.CamusA156.Compact.Copy

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
open ShrincsGolfCandidate.M167_2832.Machine.Rv (byteOffset_eq)
variable {s t : MachineState} {p z q n i a b : Nat} {xs ys ws : List Nat}

def Tokens (s : MachineState) (p : Nat) (xs : List Nat) : Prop :=
  ∀ k (hk : k < xs.length), (s.getByte (w (p+k))).toNat = xs[k]

theorem Tokens.read (data : Words s p ws) (al : p%8=0) (bound : p+8*ws.length ≤ 2^24) :
    Tokens s p (stream ws) := by
  induction ws generalizing p with
  | nil => intro k hk; simp [stream] at hk
  | cons v ws ih =>
    obtain ⟨head,tail⟩ := Words.cons.mp data
    rw [List.length_cons] at bound
    intro k hk
    let first8 := (List.range 8).map fun j => (extractByte (w v) j).toNat
    have size : first8.length=8 := by simp [first8]
    have e : stream (v::ws) = first8 ++ stream ws := List.flatMap_cons
    simp only [e] at hk ⊢
    by_cases h : k < first8.length
    · rw [List.getElem_append_left h,MachineState.getByte,align_nat (by omega),byteOffset_eq,
          w_nat (by omega),show (p+k)%8=k by omega,show p+k-k=p by omega]
      change (extractByte (rd s p) k).toNat = _
      rw [head]
      simp only [first8,List.getElem_map,List.getElem_range]
    · have a := ih tail (by omega) (by omega)
      rw [List.length_append] at hk
      rw [List.getElem_append_right (by omega),show p+k=p+8+(k-first8.length) by omega]
      exact a _ _

theorem Tokens.take (d : Tokens s p xs) (n : Nat) : Tokens s p (xs.take n) := by
  intro k hk
  rw [List.getElem_take]
  exact d _ _

theorem Tokens.head (d : Tokens s p (i::xs)) : (s.getByte (w p)).toNat = i :=
  d 0 (by simp)
theorem Tokens.tail (d : Tokens s p (i::xs)) : Tokens s (p+1) xs := by
  intro k hk
  rw [show p+1+k=p+(k+1) by omega]
  exact d (k+1) (by simp only [List.length_cons];omega)
theorem Tokens.before (d : Tokens s p xs) (h : Window s t a b) (e : p+xs.length ≤ a)
    (bound : a ≤ 2^24) : Tokens t p xs := by
  intro k hk
  rw [← d k hk,MachineState.getByte,MachineState.getByte,align_nat (by omega)]
  have m := h (p+k-(p+k)%8) (by omega) (by omega)
  unfold rd at m
  rw [m]

theorem in_table {ds : List Shape} (h : Words s z (ds.flatMap Shape.words)) (hi : i < ds.length) :
    Words s (z+32*i) (ds.getD i ⟨0,0,0,0⟩).words := by
  induction ds generalizing i z with
  | nil => simp at hi
  | cons d ds ih =>
    rw [List.flatMap_cons,Words.append] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have eq : d.words.length=4 := rfl
      rw [List.length_cons] at hi
      rw [eq] at h
      rw [show z+32*(i+1)=z+8*4+32*i by omega,List.getD_cons_succ]
      exact ih h.2 (by omega)

structure Args (s : MachineState) (p z q n : Nat) (prev cnt : Word) : Prop where
  src : s.getReg .x3 = w p
  data : s.getReg .x4 = w z
  stop : s.getReg .x5 = w (p+n)
  dst : s.getReg .x6 = w q
  last : s.getReg .x7 = prev
  count : s.getReg .x8 = cnt

structure Context (s : MachineState) (p z q : Nat) (xs : List Nat) : Prop where
  src : Tokens s p xs
  data : Words s z records
  srcEnd : p+xs.length ≤ q
  tabEnd : z+4032 ≤ q
  align : z%8=0
  dest : q%8=0
  space : q+48*xs.length ≤ 2^24
  valid : xs.all (· < 126) = true

theorem Context.next {i : Nat} (h : Context s p z q (i::xs)) {vs : List Nat}
    (e : Wrote s t q vs) (_len : vs.length=6) : Context t (p+1) z (q+48) xs := by
  obtain ⟨src,data,l,r,al,d,sp,val⟩ := h
  rw [List.length_cons] at l sp
  rw [List.all_cons,Bool.and_eq_true] at val
  exact ⟨src.tail.before e.window (by omega) (by omega),e.after data (by rw [records_len];omega),
    by omega,by omega,al,by omega,by omega,val.2⟩

end Trees
end A156.Compact
