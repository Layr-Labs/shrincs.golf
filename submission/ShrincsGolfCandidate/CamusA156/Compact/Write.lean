-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Loader

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign

/-! Word-aligned memory frames also preserve every unaligned RAM key. -/
def Window (s t : MachineState) (lo hi : Nat) : Prop :=
  ∀ a, a < 2^64 → (a%8 ≠ 0 ∨ a < lo ∨ hi ≤ a) → rd t a = rd s a

structure Wrote (s t : MachineState) (p : Nat) (xs : List Nat) : Prop where
  aligned : p%8 = 0
  limit : p+8*xs.length ≤ 2^24
  window : Window s t p (p+8*xs.length)
  words : Words t p xs

def saved : Reg → Bool
  | .x0 | .x1 | .x2 | .x29 | .x30 | .x31 => true
  | _ => false

abbrev Fixed := Keep saved
variable {s t u : MachineState} {p q l k r x y v n : Nat} {as bs : List Nat}

theorem Window.refl : Window s s l r := fun _ _ _ => rfl
theorem Window.plain (h : Window s t l r) : Local s t l r :=
  fun _ hr ho => h _ hr (.inr ho)
theorem Window.copy (e : t.mem = s.mem) : Window s t l r := fun _ _ _ => congrFun e _
theorem Window.trans (h : Window s t l r) (g : Window t u l r) : Window s u l r :=
  fun a hr ho => (g a hr ho).trans (h a hr ho)
theorem Window.widen (h : Window s t p q) (a : l ≤ p) (b : q ≤ r) : Window s t l r :=
  fun _ h' o => h _ h' (by omega)
theorem Window.join (h : Window s t l k) (g : Window t u k r) (a : l ≤ k) (b : k ≤ r) : Window s u l r :=
  fun _ h' o => (g _ h' (by omega)).trans (h _ h' (by omega))
theorem Window.one (a : p%8=0) (b : p+8 ≤ 2^24) (v : Word) : Window s (wr s p v) p (p+8) := by
  intro q h e
  rw [rd_wr (by omega) h,if_neg (by omega)]
theorem Window.one' (a : p%8=0) (b : p+8 ≤ 2^24) (e : t.mem = (wr s p (w v)).mem) :
    Window s t p (p+8) := (Window.one a b _).trans (.copy e)
theorem Wrote.nil (a : p%8=0) (b : p ≤ 2^24) : Wrote s s p [] :=
  ⟨a,b,.refl,by intro k hk; simp at hk⟩
theorem Wrote.single (a : p%8=0) (b : p+8 ≤ 2^24)
    (e : t.mem = (wr s p (w v)).mem) : Wrote s t p [v] := by
  refine ⟨a,b,Window.one' a b e,?_⟩
  apply Words.copy _ e
  rintro (_|k) hk
  · exact rd_here
  · simp at hk
theorem Wrote.left (h : Wrote t u p as) (e : t.mem = s.mem) : Wrote s u p as :=
  ⟨h.aligned,h.limit,(Window.copy e).trans h.window,h.words⟩
theorem Wrote.right (h : Wrote s t p as) (e : u.mem = t.mem) : Wrote s u p as :=
  ⟨h.aligned,h.limit,h.window.trans (.copy e),h.words.copy e⟩
theorem Wrote.append (h : Wrote s t p as) (g : Wrote t u (p+8*as.length) bs) :
    Wrote s u p (as++bs) := by
  have a := h.limit
  have b := g.limit
  refine ⟨h.aligned,by rw [List.length_append];omega,?_,Words.append.mpr ⟨?_,g.words⟩⟩
  · rw [List.length_append,Nat.mul_add,←Nat.add_assoc]
    exact h.window.join g.window (by omega) (by omega)
  · exact h.words.localize g.window.plain (by omega) (Or.inl le_rfl)
theorem Wrote.cons (h : Wrote s t p [v]) (g : Wrote t u (p+8) bs) :
    Wrote s u p (v::bs) := h.append g
theorem Wrote.after (h : Wrote s t p as) (g : Words s q bs)
    (e : q+8*bs.length ≤ p) : Words t q bs :=
  g.localize h.window.plain (by have := h.limit; omega) (Or.inl e)

theorem Words.unique (h : Words s p as) (g : Words t p as)
    (a : p%8=0) (hx : x%8=0) (x1 : p ≤ x) (x2 : x < p+8*as.length) :
    rd s x = rd t x := by
  have e : (x-p)/8 < as.length := by omega
  have eq := (h _ e).trans (g _ e).symm
  rwa [show p+8*((x-p)/8) = x by omega] at eq

theorem Words.repeat (s : MachineState) (p n v : Nat) :
    Words s p (List.replicate n v) ↔ ∀ k, k < n → rd s (p+8*k) = w v := by
  constructor
  · intro h k hk
    have e := h k (by simp only [List.length_replicate];exact hk)
    rwa [List.getElem_replicate] at e
  · intro h k hk
    rw [List.length_replicate] at hk
    rw [List.getElem_replicate]
    exact h k hk

theorem Words.slice (h : Words s p as) (q n : Nat) :
    Words s (p+8*q) ((as.drop q).take n) := by
  intro k hk
  have a := hk
  rw [List.length_take,List.length_drop] at a
  rw [List.getElem_take,List.getElem_drop,show p+8*q+8*k=p+8*(q+k) by omega]
  exact h _ _

end A156.Compact
