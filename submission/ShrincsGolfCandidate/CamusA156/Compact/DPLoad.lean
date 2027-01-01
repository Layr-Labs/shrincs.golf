-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPScan

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
def pos (i : Nat) := 0xfce680 + 8*i
def Task.p (t : Task) := pos t.a
def Task.q (t : Task) := if t.pair then pos t.b + 8*t.n-8 else pos t.b
def Task.r (t : Task) := pos t.dst
def Task.j (t : Task) := skip t.n
def Task.x0 (t : Task) := t.p - 8*t.j
def Task.y0 (t : Task) := if t.pair then t.q + 8*t.j else t.q - 8*t.j
def Task.z0 (t : Task) := t.r - bytes t.pair*t.j
def Task.endp (t : Task) := t.p + 8*t.n
def Task.args (t : Task) :=
  load .x3 t.x0 ++ load .x4 t.z0 ++ load .x5 t.y0 ++ load .x8 t.endp ++
  [.ADDI .x6 (if t.reset then .x0 else .x6) 0,.ADDI .x7 .x0 0]

def Task.encodable (t : Task) :=
  enc t.x0 && enc t.z0 && enc t.y0 && enc t.endp

def origin (k : Nat) (d : Bool) := if d then k+45 else k
def Task.dest (t : Task) (k : Nat) := origin k t.pair + width t.pair*t.j
def Task.call (t : Task) (k b : Nat) := t.args ++ [.JAL .x1 (Shrink.atDist (b+10) (t.dest k))]

variable {im : Image} {s : MachineState} {i j b k : Nat} {t : Task} {l : Word}

theorem skip_ok (n : Nat) : skip n < 8 ∧ (skip n + n)%8 = 0 := by
  unfold skip
  omega

theorem link (ok : Shrink.near i j = true)
    (f : Here im i (.JAL .x1 (Shrink.atDist i j))) (s : MachineState) :
    Goes im i j s (s.setReg .x1 (addr (i+1))) 1 := by
  apply Goes.one f
  have go : addr i + signExtend21 (Shrink.atDist i j) = addr j := by
    simpa only [Nat.zero_add] using Shrink.offset 0 ok
  change some (((s.setPC (addr i)).setReg .x1 (addr i + 4)).setPC
    (addr i + signExtend21 (Shrink.atDist i j))) = _
  rw [go,← addr_succ,pcWrite]

theorem arith (t : Task) :
    w t.x0 + w (8*t.j) = w t.p ∧
    w t.y0 + second t.pair t.j = w t.q ∧
    w t.z0 + w (bytes t.pair*t.j) = w t.r := by
  have h : t.j < 8 := (skip_ok t.n).1
  have p : 128 ≤ t.p := by unfold Task.p pos;omega
  have q : 128 ≤ t.q := by unfold Task.q pos;split <;> omega
  have r : 128 ≤ t.r := by unfold Task.r pos;omega
  refine ⟨?_,?_,?_⟩
  · rw [Task.x0,w_add,Nat.sub_add_cancel (by omega)]
  · unfold Task.y0 second
    split
    · rw [← w_add,add_neg_cancel_right]
    · rw [w_add,Nat.sub_add_cancel (by omega)]
  · rw [Task.z0,w_add,Nat.sub_add_cancel]
    unfold bytes stride
    split <;> omega

theorem prepare (loc : Located im b (t.call k b)) (en : t.encodable = true)
    (near : Shrink.near (b+10) (t.dest k) = true) (lo : s.getReg .x6 = l) :
    ∃ v, Goes im b (t.dest k) s v 11 ∧ v.mem = s.mem ∧
      Ports v t.pair (b+11) t.j t.p t.q t.r t.n (if t.reset then 0 else l) 0 := by
  unfold Task.call at loc
  simp only [Task.encodable,Bool.and_eq_true] at en
  let a := run s t.args
  have g : Goes im b (b+10) s a 10 :=
    straight (front loc) rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have jump := link near (after loc).head a
  have f : a.getReg .x6 = if t.reset then 0 else l := by
    unfold a Task.args
    cases t.reset
    · change s.getReg .x6 + signExtend12 0 = l
      rw [show signExtend12 0 = 0 from rfl,add_zero,lo]
    · rfl
  obtain ⟨x,y,z⟩ := arith t
  refine ⟨_,g.trans jump,rfl,rfl,?_,?_,?_,const_eq en.2,f,rfl⟩
  · change constant t.x0 + _ = _
    rwa [const_eq en.1.1.1]
  · change constant t.y0 + _ = _
    rwa [const_eq en.1.2]
  · change constant t.z0 + _ = _
    rwa [const_eq en.1.1.2]
end DP
end A156.Compact
