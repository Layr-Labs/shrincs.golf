-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Spill

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Spill
variable {im : Image} {s t : MachineState} {b i : Nat} {rs : List Reg}

theorem restore_ok (loc : Located im b (restore rs i)) (p : s.getReg .x2 = w ptr)
    (hi : i+rs.length ≤ 12) (nz : Reg.x0 ∉ rs) (np : Reg.x2 ∉ rs)
    (old : MachineState) (buf : Words s (a i) (vals old rs)) :
    ∃ u, Goes im b (b+2*rs.length) s u (2*rs.length) ∧ fixed u = fixed s ∧
      (∀ x, u.regs x = if x ∈ rs then old.regs x else s.regs x) ∧
      Wrote s u (a i) (List.replicate rs.length 0) := by
  induction rs generalizing i s b with
  | nil =>
    exact ⟨s,.refl,rfl,by simp,.nil (aligned _) (by unfold a ptr; omega)⟩
  | cons r rs ih =>
    rw [List.length_cons] at hi
    rw [List.mem_cons,not_or] at nz np
    have h : i < 12 := by omega
    have nr := Ne.symm nz.1
    obtain ⟨value,rest⟩ := Words.cons.mp buf
    rw [show w (old.regs r).toNat = old.regs r by simp [w]] at value
    have g := read loc.head p h
    rw [value] at g
    let v := s.setReg r (old.regs r)
    have ptr' : v.getReg .x2 = w ptr := by
      change (s.setReg r _).regs .x2 = _
      rw [reg_set _ _ nr,if_neg np.1]
      exact p
    have g' := store loc.tail.head ptr' h
    let t := wr v (a i) 0
    have head : Wrote s t (a i) [0] := by
      apply Wrote.single (aligned _) (limit h)
      unfold t v wr
      simp only [MachineState.setMem,mem_set]
      rfl
    have rest' : Words t (a (i+1)) (vals old rs) := by
      rw [next]
      refine rest.localize head.window.plain ?_ (.inr le_rfl)
      simp only [List.length_map,a,ptr]
      omega
    obtain ⟨u,go,f,e,wrt⟩ := ih (s:=t) loc.tail.tail ptr' (by omega) nz.2 np.2 rest'
    rw [next] at wrt
    rw [List.length_cons,show b+2*(rs.length+1)=b+1+1+2*rs.length by omega,List.replicate_succ]
    refine ⟨_,((g.trans g').trans go).relax (by omega),f.trans (fixed_set _ _ _),?_,head.cons wrt⟩
    intro x
    rw [e,show t.regs x=(s.setReg r (old.regs r)).regs x from rfl,reg_set _ _ nr]
    by_cases hx : x=r <;> simp [hx]

def regs : List Reg := [.x3,.x4,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15]
def zeros := List.replicate 12 0

theorem restored {v : MachineState} (e : Words s ptr zeros)
    (g : Window s t ptr (ptr+8*12)) (a : Wrote t v ptr zeros) : v.mem = s.mem := by
  funext x
  suffices rd v x.toNat = rd s x.toNat by
    rwa [rd,rd,show w x.toNat=x by simp [w]] at this
  by_cases hr : x.toNat%8=0 ∧ ptr ≤ x.toNat ∧ x.toNat < ptr+8*12
  · exact a.words.unique e (by decide) hr.1 hr.2.1 hr.2.2
  have out : x.toNat%8 ≠ 0 ∨ x.toNat < ptr ∨ ptr+8*12 ≤ x.toNat := by omega
  exact (a.window _ x.isLt out).trans (g _ x.isLt out)

end Spill
end A156.Compact
