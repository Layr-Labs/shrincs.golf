-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPCursor

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP

def Task.valid (t : Task) (k b m : Nat) : Bool :=
  t.encodable && Shrink.near (b+10) (t.dest k) &&
  decide (0 < t.n ∧ t.a+t.n ≤ t.dst ∧ t.b+t.n ≤ t.dst ∧
    m ≤ t.dst ∧ t.dst ≤ 25202 ∧ t.stop ≤ 25392) &&
  (fast m (t.dst-m)).all (· == 0)

def engines := kernel false ++ kernel true

variable {im : Image} {s v : MachineState} {k b m : Nat} {t : Task} {l : Word}
attribute [local irreducible] book orig

theorem at_engine (loc : Located im k engines) (d : Bool) :
    Located im (origin k d) (kernel d) := by
  unfold engines at loc
  cases d
  · exact front loc
  · exact after loc

theorem backward (y : Words v (pos t.b) t.ys) (len : t.ys.length = t.n)
    (fit : t.b+t.n ≤ t.dst) :
    Source t.pair v t.r t.q (if t.pair then t.ys.reverse else t.ys) := by
  unfold Task.q Task.r
  cases t.pair
  · exact Source.forward (q:=pos t.b) (ys:=t.ys) y (by unfold pos;omega) (by unfold pos;omega) (by unfold pos;omega)
  · have r := Source.backward (ys:=t.ys.reverse) (q:=pos t.b) (s:=v) (r:=pos t.dst)
      (by rw [List.reverse_reverse];exact y) (by unfold pos;omega) (by unfold pos;omega)
      (by rw [List.length_reverse];unfold pos;omega)
    rw [List.length_reverse,len] at r
    exact r

theorem job (e : Located im k engines) (loc : Located im b (t.call k b))
    (c : Cursor s m) (ok : t.valid k b m = true)
    (lo : s.getReg .x6 = l) (values : check t l = true) :
    ∃ u, Goes im b (b+11) s u t.cycles ∧ Window s u 0xfce680 (2^24) ∧
      Cursor u t.stop ∧ u.getReg .x6 = t.out := by
  simp only [Task.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨enc,near⟩,posN,ax,ay,startD,endD,total⟩,zero⟩ := ok
  unfold Task.stop at total
  have padded := c.pad startD endD zero
  obtain ⟨v,g,ev,h⟩ := prepare loc enc near lo
  have x : Words v (pos t.a) t.xs := (padded.read ax).copy ev
  have y : Words v (pos t.b) t.ys := (padded.read ay).copy ev
  have u : t.xs.length = t.n := by rw [Task.xs,fast_eq,slice_len (by omega)]
  have w : t.ys.length = t.n := by rw [Task.ys,fast_eq,slice_len (by omega)]
  have z : t.zs.length = stride t.pair*t.n := by rw [Task.zs,fast_eq,slice_len total]
  have fw : Source false v t.r t.p t.xs :=
    Source.forward (q:=pos t.a) (ys:=t.xs) x (by unfold pos;omega) (by unfold pos;omega) (by unfold Task.r pos;omega)
  have bw := backward y w ay
  have len : t.p+8*t.xs.length ≤ t.r := by unfold Task.p Task.r pos;omega
  have cap : t.r+8*t.zs.length ≤ 2^24 := by unfold Task.r pos;omega
  have div : (t.j+t.xs.length)%8 = 0 := by rw [u];exact (skip_ok t.n).2
  have hj : t.j < 8 := (skip_ok t.n).1
  rw [← u] at h
  unfold check at values
  obtain ⟨a,g2,result,acc⟩ := execute (at_engine e t.pair) hj div h fw bw
    (by unfold Task.r pos;omega) len cap values
  rw [start,u,if_neg (by omega)] at g2
  have done := result.left ev
  have window := done.window
  rw [z] at window
  exact ⟨a,g.trans g2,window.widen (by unfold Task.r pos;omega) (by unfold Task.r pos;omega),
    padded.extend total done,acc⟩

end DP
end A156.Compact
