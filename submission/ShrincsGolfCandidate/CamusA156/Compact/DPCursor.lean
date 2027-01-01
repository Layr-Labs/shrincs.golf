-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPBook
import ShrincsGolfCandidate.CamusA156.Compact.DPLoad

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP

structure Cursor (s : MachineState) (n : Nat) : Prop where
  size : n ≤ 25392
  known : ∀ i, i < n → rd s (pos i) = w (book.getD i 0)
  free : ∀ i, n ≤ i → i < 25202 → rd s (pos i) = w 0

attribute [local irreducible] book orig
variable {s t : MachineState} {b i j n m p : Nat}

theorem element (hk : i < (slice p n).length) :
    (slice p n)[i] = book.getD (p+i) 0 := by
  have e := hk
  rw [slice,List.length_take,List.length_drop] at e
  unfold slice at hk ⊢
  rw [List.getElem_take,List.getElem_drop,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega),Option.getD_some]

theorem Cursor.read (c : Cursor s m) (fit : p+n ≤ m) : Words s (pos p) (fast p n) := by
  rw [fast_eq]
  intro k hk
  have len := slice_len (fit.trans c.size)
  rw [element hk,show pos p+8*k = pos (p+k) by unfold pos;omega]
  exact c.known _ (by omega)

theorem Cursor.pad (c : Cursor s m) (inc : m ≤ n) (size : n ≤ 25202)
    (z : (fast m (n-m)).all (· == 0) = true) : Cursor s n := by
  refine ⟨by omega,?_,fun i hi hj => c.free _ (by omega) hj⟩
  intro i hi
  by_cases v : i < m
  · exact c.known _ v
  rw [fast_eq] at z
  have h : i-m < (slice m (n-m)).length := by rw [slice_len (by omega)];omega
  have e := beq_iff_eq.mp (List.all_eq_true.mp z _ (List.getElem_mem h))
  rw [element h,show m+(i-m)=i by omega] at e
  rw [e]
  exact c.free _ (by omega) (by omega)

theorem Cursor.extend (c : Cursor s m) (size : m+n ≤ 25392)
    (g : Wrote s t (pos m) (fast m n)) : Cursor t (m+n) := by
  rw [fast_eq] at g
  have len := slice_len size
  have e := g.window
  rw [len] at e
  refine ⟨size,?_,?_⟩
  · intro i hi
    by_cases u : i < m
    · exact (e _ (by unfold pos;omega) (by unfold pos;omega)).trans (c.known i u)
    · have h : i-m < (slice m n).length := by omega
      have good := g.words _ h
      rw [element h,show m+(i-m)=i by omega,
        show pos m + 8*(i-m) = pos i by unfold pos;omega] at good
      exact good
  · intro i hi top
    exact (e _ (by unfold pos;omega) (by unfold pos;omega)).trans (c.free i (by omega) top)

theorem Cursor.finish (c : Cursor s 25392) : Rebuilt.Clock.Local.Layer.StaticData s := by
  intro i hi
  have h : i < book.length := by rw [book_len];omega
  rw [book_at i h]
  have r := c.known i (by omega)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] at r
  exact r
end DP
end A156.Compact
