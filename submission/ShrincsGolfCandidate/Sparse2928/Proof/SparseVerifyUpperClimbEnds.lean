import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperClimbMeaning
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperParent
set_option maxRecDepth 14000
set_option maxHeartbeats 900000

shrincs_block launch := pathRun {} Images.verifyImage 0x1f98 15 0x1ee0 (pin SymState.init .x8 0xffeae8)
shrincs_block leave := symRunAux {} (Images.verifyCode.drop 1010) 0x1fc8 16
  (pin (pin SymState.init .x2 sp) .x8 0xffeae8)

def nodeBase (l:Fin 4):Word:=W (0xffecc8+24*PublicVerify.htStart l)

theorem begin_climb (s:MachineState) (l:Fin 4) (x:Node129) (pc:s.pc=0x1ee0)
    (out:s.getReg .x8=0xffeae8) (count:s.getReg .x23=W (htL l))
    (base:s.getReg .x19=nodeBase l) (layer:s.getReg .x21=W (4096*l.val)) (height:s.getReg .x22=W (htH l))
    (lo:s.getMem 0xffeae8=x.1) (hi:s.getMem 0xffeaf0=x.2.1) (top:s.getMem 0xffeaf8=topBit64 x.2.2):
    let t:=launch.res.toState s
    Steps Images.verifyImage s 15 15 t ∧ t.pc=0x1f98 ∧ valAt t x ∧
    t.getReg .x13=ptr l 0 ∧ t.getReg .x14=iter l.val 0 ∧ t.getReg .x15=ptr l (htH l) ∧
    t.getReg .x16=0x10000000 ∧
    (∀ r:Reg,r∉[Reg.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x22,.x23]→t.getReg r=s.getReg r) ∧
    ∀ a,t.getMem a=s.getMem a := by
  intro t
  refine ⟨path_steps launch trivial (pin_entry (init_entry s pc) out),rfl,⟨lo,hi,top⟩,?_,?_,?_,rfl,?_,fun _=>rfl⟩
  · change ((s.getReg .x23<<<(5:Nat))-(s.getReg .x23<<<(3:Nat))+s.getReg .x19)+16=_
    rw [count,base];clear count base layer height;revert l;decide +kernel
  · change s.getReg .x21+512=_;rw [layer];clear count base layer height;revert l;decide +kernel
  · change ((s.getReg .x23<<<(5:Nat))-(s.getReg .x23<<<(3:Nat))+s.getReg .x19+16)+
      ((s.getReg .x22<<<(5:Nat))-(s.getReg .x22<<<(3:Nat)))=_
    rw [count,base,height];clear count base layer height;revert l;decide +kernel
  · intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | exact out.symm | rfl

def saved (r:Reg) : Option Nat := match r with
  | .x1=>some 1144 | .x8=>some 1136 | .x9=>some 1128 | .x18=>some 1120 | .x19=>some 1112
  | .x20=>some 1104 | .x21=>some 1096 | .x22=>some 1088 | .x23=>some 1080 | .x24=>some 1072
  | .x25=>some 1064 | _=>none

theorem leave_climb (s:MachineState) (x:Node129) (pc:s.pc=0x1fc8) (out:s.getReg .x8=0xffeae8)
    (stack:s.getReg .x2=sp) (v:valAt s x) (ret:s.getMem (sp+1144)=0x21cc):
    let t:=leave.res.toState s
    Steps Images.verifyImage s 16 16 t ∧ t.pc=0x21cc ∧ t.getReg .x2=0xffea70 ∧
    t.getMem 0xffeae8=x.1 ∧ t.getMem 0xffeaf0=x.2.1 ∧ t.getMem 0xffeaf8=0 ∧
    (∀ r n,saved r=some n→t.getReg r=s.getMem (sp+W n)) ∧
    ∀ a:Word,a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat→t.getMem a=s.getMem a := by
  intro t
  have addr:t.pc=s.getMem (sp+1144)&&&~~~1#64 := by rfl
  refine ⟨block_steps leave (codeAt_drop Images.verifyImage 0x1fc8 1010 rfl (by decide)) trivial
    (pin_entry (pin_entry (init_entry s pc) stack) out),?_,rfl,v.1,v.2.1,rfl,?_,?_⟩
  · rw [addr,ret];rfl
  · intro r n h;cases r <;> simp [saved] at h <;> subst n <;> rfl
  · intro a h;exact result_frame_outside_constants leave.res s 0xffeae8 0xffeb00 a h (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb.leave_climb
