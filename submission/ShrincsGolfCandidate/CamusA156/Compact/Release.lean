-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.RestoreRam
import ShrincsGolfCandidate.CamusA156.Compact.Bundle

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Depot
open A156.Shrink (stamp stack)
attribute [local irreducible] Close.image
variable {im : Image} {b : Nat} {s : MachineState} {sk : SecretKey} {msg : ShrincsGolf.Message}

def resets (xs : List Reg) : Code := xs.map fun r => .ADDI r .x0 0
def cleared : List Reg := [.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28]
def wipe : Code := resets cleared
def release := wipe ++ (load .x2 origin ++ enter)

theorem shut {r : Reg} (hr : r ≠ .x0) (x : Reg) :
    (s.setReg r 0).regs x = if x = r then 0 else s.regs x := by
  cases r <;> first | contradiction | simp only [MachineState.setReg,beq_iff_eq]

theorem reset_ok {xs : List Reg} (loc : Located im b (resets xs)) (s : MachineState)
    (good : Reg.x0 ∉ xs) :
    ∃ t, Goes im b (b+xs.length) s t xs.length ∧ fixed t = fixed s ∧ t.mem = s.mem ∧
      ∀ x, t.regs x = if x ∈ xs then 0 else s.regs x := by
  induction xs generalizing s b with
  | nil => exact ⟨s,.refl,rfl,rfl,by simp⟩
  | cons r xs ih =>
    rw [List.mem_cons,not_or] at good
    have hr := Ne.symm good.1
    have atHead : Here im b (.ADDI r .x0 0) := loc.head
    have go : Goes im b (b+1) s (s.setReg r 0) 1 := by
      apply Goes.one atHead
      change some (((s.setPC (addr b)).setReg r 0).setPC (addr b+4)) = _
      rw [pcWrite,←addr_succ]
    have fr : fixed (s.setReg r 0) = fixed s := by cases r <;> rfl
    have mem : (s.setReg r 0).mem = s.mem := by cases r <;> rfl
    obtain ⟨t,g,f,m,e⟩ := ih loc.tail (s.setReg r 0) good.2
    rw [List.length_cons,show b+(xs.length+1)=b+1+xs.length by omega]
    refine ⟨t,(go.trans g).relax (by omega),f.trans fr,m.trans mem,?_⟩
    intro x
    rw [e,shut hr]
    by_cases h : x=r <;> simp [h]

theorem release_ok (loc : Located im b release) (s : MachineState) :
    ∃ t, Goes im b (b+30) s t 30 ∧ fixed t = fixed s ∧ t.mem = s.mem ∧
      ∀ x, t.regs x = if x = .x2 then stack else if x = .x31 then w allowance else
        if saved x then s.regs x else 0 := by
  unfold release at loc
  obtain ⟨u,g,h,m,r⟩ := reset_ok (xs:=cleared) (front loc) s (by decide)
  let v := run u (load .x2 origin ++ enter)
  have g' : Goes im (b+26) (b+30) u v 4 :=
    straight (after loc) rfl ⟨rfl,rfl,rfl,rfl,trivial⟩
  refine ⟨v,g.trans g',h,m,?_⟩
  intro x
  cases x
  · exact r .x0
  · exact r .x1
  · exact (show constant origin = stack by decide +kernel)
  · exact r .x3
  · exact r .x4
  · exact r .x5
  · exact r .x6
  · exact r .x7
  · exact r .x8
  · exact r .x9
  · exact r .x10
  · exact r .x11
  · exact r .x12
  · exact r .x13
  · exact r .x14
  · exact r .x15
  · exact r .x16
  · exact r .x17
  · exact r .x18
  · exact r .x19
  · exact r .x20
  · exact r .x21
  · exact r .x22
  · exact r .x23
  · exact r .x24
  · exact r .x25
  · exact r .x26
  · exact r .x27
  · exact r .x28
  · exact r .x29
  · exact r .x30
  · exact (show (1023:Word) <<< (26:Nat) = w allowance by decide +kernel)

theorem restored_state {a c : MachineState} (loc : Located im b release) (f : Fixed a s)
    (e : s.mem = c.mem) (ac : fixed a = fixed c)
    (fa : ∀ x, x ≠ .x2 → a.regs x = 0) (fc : ∀ x, x ≠ .x2 → c.regs x = 0) :
    Goes im b (b+30) s (stamp c 2 allowance stack) 30 := by
  obtain ⟨t,g,h,m,r⟩ := release_ok loc s
  refine g.finish (state_eq (t:=stamp c 2 allowance stack) ?_ ?_ (m.trans e) _)
  · exact h.trans (f.frame.trans ac)
  · intro x
    rw [r]
    by_cases x2 : x = .x2
    · subst x; rfl
    by_cases x31 : x = .x31
    · subst x; rfl
    simp only [if_neg x2,if_neg x31,stamp,place,MachineState.setPC,MachineState.setReg,
      beq_iff_eq,fc x x2]
    split
    · next k => exact (f.same x k).trans (fa x x2)
    · rfl

def start := 14355
def header : Code := [.JAL .x0 (Shrink.atDist 0 start),.EBREAK]
def loader := build ++ (release ++ [.JAL .x0 (Shrink.atDist (start+241) 2)])
def delta := 1+price+30+1

theorem run_loader (head : Located im 0 header) (loc : Located im start loader)
    (d : im.data=data) (sk : SecretKey) (msg : ShrincsGolf.Message) :
    Goes im 0 2 (first im sk msg) (stamp (first Close.image sk msg) 2 allowance stack) delta := by
  unfold loader at loc
  have go := jumpAbs (i:=0) (j:=start) (by decide) head.head (first im sk msg)
  obtain ⟨s,g,k,m⟩ := ready (front loc) d sk msg
  have tail := after loc
  have fa := sign_init im sk msg
  have fc := sign_init Close.image sk msg
  have rel := restored_state (front tail) k m (fa.1.trans fc.1.symm) fa.2 fc.2
  have back := jumpAbs (i:=start+241) (j:=2) (by decide) (after tail).head
    (stamp (first Close.image sk msg) 2 allowance stack)
  exact ((go.trans g).trans rel).trans back

end Depot
end A156.Compact
