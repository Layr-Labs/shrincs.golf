import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperDispatch
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 17000
set_option maxHeartbeats 1000000

theorem moveRemaining {s t:MachineState} {pos:Fin (2^36)} {l:Fin 4} (h:remaining s pos l)
    (r:VerifyWotsExit.Saved s t):remaining t pos l:=by
  rcases h with ⟨ly,tr,lf,co,tab,no,re,off,on,ht,len⟩
  exact ⟨(r _ (by decide)).trans ly,(r _ (by decide)).trans tr,(r _ (by decide)).trans lf,
    (r _ (by decide)).trans co,(r _ (by decide)).trans tab,(r _ (by decide)).trans no,
    (r _ (by decide)).trans re,(r _ (by decide)).trans off,(r _ (by decide)).trans on,
    (r _ (by decide)).trans ht,(r _ (by decide)).trans len⟩

shrincs_block skip := symRunAux {} (Images.verifyCode.drop 1127) 0x219c 1 (pin SymState.init .x10 0)
shrincs_block setup := pathRun {} Images.verifyImage 0x1cb0 12 0x219c (pin (pin SymState.init .x10 1) .x2 0xffea70)
theorem rejected (s:MachineState) (pc:s.pc=0x219c) (status:s.getReg .x10=0) (r:VerifyTail.Return s):
    let t:=skip.res.toState s
    Steps Images.verifyImage s 1 1 t ∧ t.pc=0x22e8 ∧ t.getReg .x10=0 ∧ VerifyTail.Return t:=by
  exact ⟨block_steps skip (codeAt_drop Images.verifyImage 0x219c 1127 rfl (by decide)) trivial
    (pin_entry (init_entry s pc) status),rfl,rfl,⟨r.sp,r.innermost,r.outermost⟩⟩

theorem accepted (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36)) (l:Fin 4) (lo hi:Word)
    (pc:s.pc=0x219c) (status:s.getReg .x10=1) (pub:Public s p pk) (reg:remaining s pos l)
    (dig:∀ j:Fin (htL l),VerifyDecodeReadback.read32 s.mem (VerifyWotsBodies.slot j.val)=(W (extractDigit l lo hi j)).truncate 32):
    let t:=setup.res.toState s
    Steps Images.verifyImage s 12 12 t ∧ VerifyVtree.Input t p l (leaf pos l) (tree pos l) lo hi ∧
    Public t p pk ∧ remaining t pos l :=by
  intro t
  rcases reg with ⟨ly,tr,lf,co,tab,no,re,off,on,ht,len⟩
  have e:t.getReg .x16=VerifyUpperClimb.nodeBase l:=by
    change s.getReg .x22+((s.getReg .x24<<<(5:Nat))-(s.getReg .x24<<<(3:Nat)))=_
    rw [no,off]
    exact (by decide +kernel :∀ l:Fin 4,(0xffecc8:Word)+((W (PublicVerify.htStart l)<<<(5:Nat))-
      (W (PublicVerify.htStart l)<<<(3:Nat)))=VerifyUpperClimb.nodeBase l) l
  exact ⟨path_steps setup trivial (pin_entry (pin_entry (init_entry s pc) status) pub.returnState.sp),
    ⟨rfl,rfl,rfl,rfl,ly,tr,lf,rfl,e,pub.data,pub.nodes,dig⟩,pub.move rfl pub.pkReg (fun _ _=>rfl),
    ⟨ly,tr,lf,co,tab,no,re,off,on,ht,len⟩⟩

shrincs_block again := symRunAux {} (Images.verifyCode.drop 1139) 0x21cc 7 SymState.init

def afterPC (l:Fin 4):Word:=if l.val+1=4 then 0x21e8 else 0x214c
def nextOffset (l:Fin 4):Nat:=PublicVerify.htStart l+htL l+htH l

theorem advance (s:MachineState) (pos:Fin (2^36)) (l:Fin 4) (pc:s.pc=0x21cc) (reg:remaining s pos l):
    let t:=again.res.toState s
    Steps Images.verifyImage s 7 7 t ∧ t.pc=afterPC l ∧
    t.getReg .x18=W (l.val+1) ∧ t.getReg .x19=tree pos l ∧ t.getReg .x20=W (0xfffdac+4*(l.val+1)) ∧
    t.getReg .x21=W (0xfffe2c+16*(l.val+1)) ∧ t.getReg .x22=0xffecc8 ∧
    t.getReg .x23=W (4-(l.val+1)) ∧ t.getReg .x24=W (nextOffset l) ∧ t.getReg .x25=1 ∧
    t.mem=s.mem ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x8=s.getReg .x8:=by
  intro t
  rcases reg with ⟨ly,tr,lf,co,tab,no,re,off,on,ht,len⟩
  refine ⟨block_steps again (codeAt_drop Images.verifyImage 0x21cc 1139 rfl (by decide)) trivial (init_entry s pc),
    ?_,?_,tr,?_,?_,no,?_,?_,on,rfl,rfl,rfl⟩
  · have raw:again.res.pc=E.ite .ne (.bin .add (.reg .x23) (.c 0xffffffffffffffff)) (.c 0) (.c 0x214c) (.c 0x21e8):=rfl
    simp only [t, V3.Rv.Result.toState,SymState.toState_pc,raw,E.eval,BinOp.eval,re]
    fin_cases l <;> rfl
  · change BinOp.eval (.w .add) (s.getReg .x18) 1=_;rw [ly];fin_cases l <;> rfl
  · change s.getReg .x20+4=_;rw [co];fin_cases l <;> rfl
  · change s.getReg .x21+16=_;rw [tab];fin_cases l <;> rfl
  · change s.getReg .x23+(-1)=_;rw [re];fin_cases l <;> rfl
  · change BinOp.eval (.w .add) (s.getReg .x26+s.getReg .x24) (s.getReg .x27)=_
    rw [ht,off,len];fin_cases l <;> rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.advance
