-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.TreeStore
import ShrincsGolfCandidate.CamusA156.Compact.TreeCheck

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Trees
variable {im : Image} {s : MachineState} {p z q n i b : Nat} {prev cnt : Word} {xs : List Nat}

def body : Code := fetchShape ++ (calculate ++ (store ++ (bump ++ [.BNE .x3 .x5 (bOff 49 0)])))

theorem step (loc : Located im b body) (a : Args s p z q (xs.length+1) prev cnt)
    (c : Context s p z q (i::xs)) :
    ∃ u, Goes im b (if xs.length=0 then b+50 else b) s u 62 ∧ Fixed s u ∧
      Wrote s u q ((record i).row prev cnt) ∧
      Args u (p+1) z (q+48) xs.length ((record i).base prev)
        ((record i).count cnt+(record i).leaf) := by
  have lim := c.space
  have sep := c.srcEnd
  rw [List.length_cons] at lim sep
  unfold body at loc
  obtain ⟨r,g1,k1,m1,a1,h1⟩ := read_ok (front loc) a c
  have l1 := after loc
  obtain ⟨t,g2,k2,m2,a2,h2⟩ := calc_ok (front l1) a1 h1
  have l2 := after l1
  obtain ⟨v,g3,k3,wrt,a3,h3⟩ := store_ok (front l2) a2 h2 c.dest (by omega)
  have l3 := after l2
  obtain ⟨g4,k4,m4,a4⟩ := bump_ok (front l3) a3 h3
  have back := neStep (b:=b) (i:=49) (j:=0) (x:=.x3) (y:=.x5) (after l3).head rfl (run v bump)
  have ne : w (p+1) ≠ w (p+1+xs.length) ↔ xs.length ≠ 0 := by
    simp only [ne_eq,w_eq (a:=p+1) (b:=p+1+xs.length) (by omega) (by omega)]
    omega
  simp only [a4.src,a4.stop,ne,ite_not,Nat.add_zero] at back
  exact ⟨_,(((g1.trans g2).trans g3).trans g4).trans back,((k1.trans k2).trans k3).trans k4,
    (wrt.left (m2.trans m1)).right m4,a4⟩

theorem fill (loc : Located im b body) (a : Args s p z q xs.length prev cnt)
    (c : Context s p z q xs) :
    ∃ t, Goes im (if xs.length=0 then b+50 else b) (b+50) s t (62*xs.length) ∧
      Fixed s t ∧ Wrote s t q (expand xs prev cnt) := by
  induction xs generalizing p q prev cnt s with
  | nil => exact ⟨s,.refl,.refl,.nil c.dest c.space⟩
  | cons i xs ih =>
    obtain ⟨t,g,f,wrt,next⟩ := step loc a c
    obtain ⟨u,g',f',wrt'⟩ := ih next (c.next wrt rfl)
    rw [List.length_cons,expand]
    exact ⟨_,(g.trans g').relax (by omega),f.trans f',wrt.append wrt'⟩

def init (p z q n : Nat) := load .x3 p ++ load .x4 z ++ load .x5 (p+n) ++ load .x6 q ++
  [.ADDI .x7 .x0 0,.ADDI .x8 .x0 0]
def code (p z q n : Nat) := init p z q n ++ body
def valid (p z q n : Nat) := enc p && enc z && enc (p+n) && enc q

theorem sound (loc : Located im b (code p z q n)) (h : valid p z q n = true)
    (len : xs.length = n) (pos : 0 < n) (c : Context s p z q xs) :
    ∃ t, Goes im b (b+60) s t (10+62*n) ∧ Fixed s t ∧ Wrote s t q (expand xs 0 0) := by
  subst n
  unfold code at loc
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  let t := run s (init p z q xs.length)
  have g : Goes im b (b+10) s t 10 :=
    straight (front loc) rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have f : Fixed s t := by
    refine ⟨rfl,?_⟩
    intro r hr
    cases r <;> first | contradiction | rfl
  have a : Args t p z q xs.length 0 0 :=
    ⟨const_eq h.1.1.1,const_eq h.1.1.2,const_eq h.1.2,const_eq h.2,rfl,rfl⟩
  have c' : Context t p z q xs := by
    refine ⟨?_,c.data.copy rfl,c.srcEnd,c.tabEnd,c.align,c.dest,c.space,c.valid⟩
    exact fun k hk => c.src k hk
  obtain ⟨_,g',f',wrt⟩ := fill (after loc) a c'
  rw [if_neg (by omega)] at g'
  exact ⟨_,g.trans g',f.trans f',wrt.left rfl⟩

end Trees
end A156.Compact
