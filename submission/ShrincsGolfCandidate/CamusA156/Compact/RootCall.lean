-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Unspill

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Spill
variable {im : Image} {s t : MachineState} {b i : Nat}

def args : Code := load .x4 tableAddr ++ [.ADDI .x3 .x16 4,.SUB .x3 .x3 .x4,.SRLI .x3 .x3 2]
def body : Code := args ++ Root.lookup
def code : Code := load .x2 ptr ++ (spill regs 0 ++ (body ++ (restore regs 0 ++ load .x2 0xfcd250)))

theorem index_eq (h : i < 16224) (reg : s.getReg .x16 = w (0xfce904 + 4*i)) :
    (run s args).getReg .x3 = w i := by
  change (s.getReg .x16 + w 4 - constant tableAddr) >>> (2:Nat) = _
  have eq : 0xfce904 + 4*i + 4 = 4*i + tableAddr := by unfold tableAddr;omega
  rw [const_eq (x:=tableAddr) (by decide +kernel),reg,w_add,eq,←w_add,add_sub_cancel_right]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_nat (by omega),w_nat (by omega)]
  omega

def global : Reg → Bool
  | .x3 | .x4 => false
  | r => Root.saved r

theorem body_ok (loc : Located im b body) (hi : i < 16224)
    (reg : s.getReg .x16 = w (0xfce904 + 4*i)) (tab : Root.Table s tableAddr) :
    ∃ t, Goes im b (b+43) s t 778 ∧ Keep global s t ∧ t.mem=s.mem ∧
      t.getReg .x8 = w (Root.value i) := by
  unfold body at loc
  have g : Goes im b (b+5) s (run s args) 5 :=
    straight (front loc) rfl ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨t,go,f,e⟩ := Root.lookup_ok (after loc) hi (tab.copy (t:=run s args) rfl) (index_eq hi reg)
    (const_eq (by decide +kernel))
  refine ⟨_,g.trans go,⟨f.frame,?_⟩,f.memory,e⟩
  intro x hx
  have sub : Root.saved x=true := by cases x <;> first | contradiction | rfl
  rw [f.same x sub]
  cases x <;> first | contradiction | rfl

theorem call (loc : Located im b code) (hi : i < 16224)
    (reg : s.getReg .x16 = w (0xfce904 + 4*i)) (sp : s.getReg .x2 = w 0xfcd250)
    (tab : Root.Table s tableAddr) (z : Words s ptr zeros) :
    Goes im b (b+83) s (s.setReg .x8 (w (Root.value i))) 818 := by
  unfold code at loc
  let a := run s (load .x2 ptr)
  have g0 : Goes im b (b+2) s a 2 := straight (front loc) rfl ⟨rfl,rfl,trivial⟩
  have l1 := after loc
  obtain ⟨u,g1,f1,e1,wrt⟩ := spill_ok (s:=a) (front l1) (const_eq (by decide +kernel)) (by decide) (by decide)
  have l2 := after l1
  have t : Root.Table u tableAddr :=
    ⟨tab.space,tab.align,wrt.after (tab.data.copy (t:=a) rfl) (by rw [Root.size];decide)⟩
  have ru : u.getReg .x16 = w (0xfce904+4*i) := (congrFun e1 .x16).trans reg
  obtain ⟨v,g2,f2,m2,out⟩ := body_ok (front l2) hi ru t
  have l3 := after l2
  have sp' : v.getReg .x2 = w ptr := (f2.get (x:=.x2) rfl).trans ((congrFun e1 .x2).trans (const_eq (by decide +kernel)))
  obtain ⟨j,g3,f3,e3,w3⟩ := restore_ok (front l3) sp' (by decide) (by decide) (by decide)
    a (wrt.words.copy m2)
  have seq : Located im (b+81) (load .x2 0xfcd250) := after l3
  have g4 : Goes im (b+81) (b+83) j (run j (load .x2 0xfcd250)) 2 :=
    straight seq rfl ⟨rfl,rfl,trivial⟩
  have mem : j.mem = s.mem := restored z (((Window.copy (s:=s) (t:=a) rfl).trans wrt.window).trans
    (.copy m2)) w3
  apply ((((g0.trans g1).trans g2).trans g3).trans g4).finish
  refine state_eq (s:=run j (load .x2 0xfcd250)) (t:=s.setReg .x8 (w (Root.value i))) (f3.trans (f2.frame.trans f1)) ?_ mem _
  intro x
  have he : (run j (load .x2 0xfcd250)).regs x =
      if x=.x2 then constant 0xfcd250 else j.regs x := by cases x <;> rfl
  rw [he,const_eq (x:=0xfcd250) (by decide +kernel),e3,reg_set _ _ (by decide : Reg.x8 ≠ .x0)]
  by_cases h2 : x = .x2
  · subst x;exact sp.symm
  rw [if_neg h2]
  by_cases h8 : x = .x8
  · subst x;exact out
  rw [if_neg h8]
  split
  next h =>
    have eq : a.regs x = s.regs x := by cases x <;> first | contradiction | rfl
    exact eq
  next h =>
    have same : global x = true := by
      cases x <;> first | rfl | contradiction
    rw [f2.same x same,e1]
    cases x <;> first | contradiction | rfl
end Spill
end A156.Compact
