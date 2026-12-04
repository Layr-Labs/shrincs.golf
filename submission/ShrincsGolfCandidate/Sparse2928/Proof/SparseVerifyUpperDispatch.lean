import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperIndex
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyWotsStart
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

def pins (l:Fin 4):SymState:=
  pinWord (pin (pin (pin (pin SymState.init .x2 0xffea70) .x25 1) .x20 (W (0xfffdac+4*l.val))) .x21 (W (0xfffe2c+16*l.val)))
    (entryA l) (lengthWord l)
shrincs_block disp0 := pathRun {} Images.verifyImage 0x1448 19 0x2134 (pins 0)
shrincs_block disp1 := pathRun {} Images.verifyImage 0x1448 19 0x2134 (pins 1)
shrincs_block disp2 := pathRun {} Images.verifyImage 0x1448 19 0x2134 (pins 2)
shrincs_block disp3 := pathRun {} Images.verifyImage 0x1448 19 0x2134 (pins 3)
def dispatch:Fin 4→Rv.Result:=![disp0.res,disp1.res,disp2.res,disp3.res]
private theorem valid (l:Fin 4):pathRun {} Images.verifyImage 0x1448 19 0x2134 (pins l)=some (dispatch l):= by
  fin_cases l
  · exact disp0
  · exact disp1
  · exact disp2
  · exact disp3

def low (a:Fin 1024):BitVec 12:=BitVec.ofNat 12 a.val
def remaining (s:MachineState) (pos:Fin (2^36)) (l:Fin 4):Prop:=
  s.getReg .x18=W l.val ∧ s.getReg .x19=tree pos l ∧ s.getReg .x9=W (leaf pos l).val ∧
  s.getReg .x20=W (0xfffdac+4*l.val) ∧ s.getReg .x21=W (0xfffe2c+16*l.val) ∧
  s.getReg .x22=0xffecc8 ∧ s.getReg .x23=W (4-l.val) ∧ s.getReg .x24=W (PublicVerify.htStart l) ∧ s.getReg .x25=1 ∧
  s.getReg .x26=W (htH l) ∧ s.getReg .x27=W (htL l)

theorem issue (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36)) (l:Fin 4) (root:Node129)
    (h:State s p pk pos l root):let t:=(dispatch l).toState s
    Steps Images.verifyImage s 19 22 t ∧ t.getReg .x1=0x2180 ∧ Public t p pk ∧ remaining t pos l ∧
    VerifyWotsRequest.Input t l (low (leaf pos l)) (ctr p l) (tree pos l) root := by
  intro t
  have en:(pins l).toState s 0x2134=s:=pinWord_entry (pin_entry (pin_entry (pin_entry
    (pin_entry (init_entry s h.pc) h.history.returnState.sp) h.one) h.counter) h.table)
    (table s l h.history.data).1
  have steps:=path_steps (valid l) (by fin_cases l <;> trivial) en
  have a:t.getReg .x9=BinOp.eval (.w .add) (rv64_remu (s.getReg .x19) (W (2^htH l))) 0 := by
    fin_cases l <;> rfl
  rw [h.indexReg,childIndex] at a
  rw [(by decide +kernel :∀ n:Fin 1024,BinOp.eval (.w .add) (W n.val) 0=W n.val) _] at a
  have b:t.getReg .x19=s.getReg .x19>>>htH l:=by fin_cases l <;> rfl
  rw [h.indexReg,rootIndex] at b
  have right:t.getReg .x14=(VerifyWireCounterRun.tail s l.succ).signExtend 64:=by fin_cases l <;> rfl
  rw [h.history.counters,counterRead] at right
  have frozen:remaining t pos l:=by
    refine ⟨?_,b,a,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals fin_cases l <;> first | exact h.layer | exact h.node | exact h.remaining | exact h.offset | rfl
  have stk:t.getReg .x2=0xffea70:=by fin_cases l <;> rfl
  have pkR:t.getReg .x8=32:=by fin_cases l <;> exact h.history.pkReg
  have fr (ad:Word) (safe:stackSafe ad):t.getMem ad=s.getMem ad := by
    have z0:ad≠0xffea70:=fun eq=>by subst ad;exact absurd safe (by decide)
    have z1:ad≠0xffea78:=fun eq=>by subst ad;exact absurd safe (by decide)
    have z2:ad≠0xffea80:=fun eq=>by subst ad;exact absurd safe (by decide)
    have equation:t.getMem ad=if ad=0xffea80 then s.getMem 0xffeaf8 else if ad=0xffea78 then s.getMem 0xffeaf0 else
        if ad=0xffea70 then s.getMem 0xffeae8 else ((pins l).toState s 0x2134).getMem ad:=by fin_cases l <;> rfl
    rw [equation,if_neg z2,if_neg z1,if_neg z0,en]
  have path:Steps Images.verifyImage s 19 22 t:=steps.of_eq (by fin_cases l <;> rfl) (by fin_cases l <;> rfl)
  refine ⟨path,by fin_cases l <;> rfl,h.history.move stk pkR fr,frozen,⟨by fin_cases l <;> rfl,stk,?_,?_,?_,?_,right,?_,?_,?_,?_⟩⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · have k:t.getReg .x11=s.getReg .x18:=by fin_cases l <;> rfl
    rw [k,h.layer];exact (by decide +kernel :∀ i:Fin 4,W i.val=(BitVec.ofNat 4 i.val).setWidth 64) l
  · have k:t.getReg .x13=t.getReg .x9:=by fin_cases l <;> rfl
    rw [k,a];exact (by decide +kernel :∀ i:Fin 1024,W i.val=(low i).setWidth 64) _
  · have k:t.getReg .x12=t.getReg .x19:=by fin_cases l <;> rfl
    exact k.trans b
  · fin_cases l <;> exact h.value.1
  · fin_cases l <;> exact h.value.2.1
  · have k:t.getMem 0xffea80=s.getMem 0xffeaf8:=by fin_cases l <;> rfl
    exact k.trans (h.value.2.2.trans ((by decide +kernel :∀ r:BitVec 1,topBit64 r=r.setWidth 64) _))

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.issue
