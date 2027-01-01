-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPLoop
import ShrincsGolfCandidate.CamusA156.Compact.DPWide

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def Source (d : Bool) (s : MachineState) (r : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | q,y::ys => q%8=0 ∧ 8 ≤ q ∧ q+8 ≤ r ∧ rd s q = w y ∧ Source d s r (bump d q) ys

variable {im : Image} {s t : MachineState} {d : Bool} {back i j p q r n b x y : Nat}
  {l h out : Word} {xs ys zs ws : List Nat}

theorem Source.wrote (a : Source d s r q ys) (m : Wrote s t r zs) :
    Source d t (r+8*zs.length) q ys := by
  induction ys generalizing q with
  | nil => trivial
  | cons y ys ih =>
    rw [Source] at a ⊢
    obtain ⟨al,lo,hi,read,more⟩ := a
    have limit := m.limit
    exact ⟨al,lo,by omega,(m.window q (by omega) (by omega)).trans read,ih more⟩

theorem Source.forward (m : Words s q ys) (al : q%8=0) (lo : 8 ≤ q) (hi : q+8*ys.length ≤ r) :
    Source false s r q ys := by
  induction ys generalizing q with
  | nil => trivial
  | cons y ys ih =>
    rw [List.length_cons] at hi
    obtain ⟨a,b⟩ := Words.cons.mp m
    rw [Source]
    exact ⟨al,lo,by omega,a,ih (q:=q+8) b (by omega) (by omega) (by omega)⟩

theorem Source.backward (m : Words s q ys.reverse) (al : q%8=0) (lo : 8 ≤ q) (hi : q+8*ys.length ≤ r) :
    Source true s r (q+8*ys.length-8) ys := by
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    rw [List.reverse_cons,Words.append,List.length_reverse] at m
    rw [List.length_cons] at hi ⊢
    have e := (Words.cons.mp m.2).1
    rw [show q+8*(ys.length+1)-8=q+8*ys.length by omega,Source]
    exact ⟨by omega,by omega,by omega,e,ih m.1 (by omega)⟩

theorem one (loc : Located im b (kernel d)) (hj : j < 8)
    (a : Ports s d back j p q r (xs.length+1) l h)
    (ax : p%8=0) (ay : q%8=0) (az : r%8=0)
    (cx : p+8 ≤ r) (cy : q+8 ≤ r) (cz : r+8*zs.length ≤ 2^24) (lo : 8 ≤ q)
    (rx : rd s p = w x) (ry : rd s q = w y)
    (ok : scan d out l h (x::xs) (y::ys) zs = true) :
    ∃ t pre post l' h', zs = pre ++ post ∧
      Goes im (b+width d*j) (b+width d*j+width d) s t (unitCost d) ∧ Wrote s t r pre ∧
      Ports t d back (j+1) (p+8) (bump d q) (r+8*pre.length) xs.length l' h' ∧
      scan d out l' h' xs ys post = true := by
  cases zs with
  | nil => simp [scan] at ok
  | cons z zs =>
    cases d with
    | false =>
      simp only [scan,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at ok
      rw [List.length_cons] at cz
      have sp : Space false p q r :=
        ⟨ax,ay,az,by omega,by omega,by change r+8 ≤ _;omega,lo⟩
      obtain ⟨t,g,m,a'⟩ := simple (cell_at loc hj) hj a sp rx ry ok.1
      exact ⟨t,[z],zs,w z,h,rfl,g,m,a',ok.2⟩
    | true =>
      cases zs with
      | nil => simp [scan] at ok
      | cons u us =>
        simp only [scan,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at ok
        rw [List.length_cons,List.length_cons] at cz
        have sp : Space true p q r :=
          ⟨ax,ay,az,by omega,by omega,by change r+16 ≤ _;omega,lo⟩
        obtain ⟨t,g,m,a'⟩ := double (cell_at loc hj) hj a sp rx ry ok.1.1 ok.1.2
        exact ⟨t,[z,u],us,w z,w u,rfl,g,m,a',ok.2⟩

end DP
end A156.Compact
