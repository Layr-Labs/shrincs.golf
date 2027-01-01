-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPSources

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def loopCost (d : Bool) (j n : Nat) := unitCost d*n + 4*((j+n)/8) + 1

variable {im : Image} {s t : MachineState} {d : Bool} {back j p q r n b : Nat}
  {l h out : Word} {xs ys zs : List Nat}

theorem execute (loc : Located im b (kernel d)) (hj : j < 8)
    (div : (j+xs.length)%8 = 0)
    (a : Ports s d back j p q r xs.length l h)
    (x : Source false s r p xs) (y : Source d s r q ys)
    (al : r%8 = 0) (stop : p+8*xs.length ≤ r) (cap : r+8*zs.length ≤ 2^24)
    (ok : scan d out l h xs ys zs = true) :
    ∃ t, Goes im (start d b j xs.length) back s t (loopCost d j xs.length) ∧
      Wrote s t r zs ∧ t.getReg .x6 = out := by
  induction xs generalizing j s p q r l h ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp only [scan,beq_iff_eq,Bool.false_eq_true] at ok
    have g := ret loc a.ra
    simp only [List.length_nil,start,↓reduceIte,loopCost,Nat.mul_zero,Nat.add_zero,
      Nat.div_eq_of_lt hj,Nat.zero_add]
    exact ⟨s,g,.nil al cap,a.lo.trans ok⟩
  | cons v vs ih =>
    cases ys with
    | nil => cases zs <;> simp [scan] at ok
    | cons u us =>
      rw [List.length_cons] at a div stop ⊢
      rw [Source] at x y
      obtain ⟨px,_,cx,rx,xs'⟩ := x
      obtain ⟨py,lo,cy,ry,ys'⟩ := y
      obtain ⟨v1,pre,post,l',h',eq,g,m,a1,ok'⟩ := one loc hj a px py al cx cy cap lo rx ry ok
      rw [eq,List.length_append] at cap
      obtain ⟨v2,g2,e,a2⟩ := roll loc hj (by omega) a1 (by omega)
      have m2 := m.right e
      have fw : Source false v2 (r+8*pre.length) (p+8) vs := xs'.wrote m2
      have bw := ys'.wrote m2
      obtain ⟨v3,g3,m3,a3⟩ := ih (by omega) (by omega) a2 fw bw (by omega) (by omega) (by omega) ok'
      rw [start,if_neg (by omega),eq]
      refine ⟨v3,((g.trans g2).trans g3).relax ?_,m2.append m3,a3⟩
      unfold loopCost
      rw [Nat.mul_succ]
      omega
end DP
end A156.Compact
