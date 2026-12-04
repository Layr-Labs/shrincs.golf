import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLeaf
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks VerifyWotsDigitStep
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

def iter (l j:Nat) : Word := W (512+4096*l+2^28*j)
def test (n:Nat) : Bool := decide (n%2≠0)
def correct (p:Bool) : Word := if p then 0x1f14 else 0x1fa4
def kid (p:Bool) (own sib:Node129) := if p then sib else own
def kid2 (p:Bool) (own sib:Node129) := if p then own else sib
shrincs_block select := symRunAux {} (Images.verifyCode.drop 996) 0x1f90 5 SymState.init
shrincs_block odd := pathRun {} Images.verifyImage 0x1f20 4 0x1f14 SymState.init
shrincs_block even := pathRun {} Images.verifyImage 0x1f20 8 0x1fa4 SymState.init
def reorder (p:Bool) := if p then odd.res else even.res
shrincs_block issue := pathRun {} Images.verifyImage 0 26 0x1f20 (pin SymState.init .x2 sp)
shrincs_block resume := symRunAux {} (Images.verifyCode.drop 990) 0x1f78 6 (pin SymState.init .x2 sp)

theorem choose (s:MachineState) (j:Fin 180) (n:Fin 1024) (x y:Node129)
    (pc:s.pc=0x1f90) (ptr:s.getReg .x13=VerifyWirePayload.slot j+16) (idx:s.getReg .x18=W n.val)
    (left:s.getReg .x11=x.1 ∧ s.getReg .x10=x.2.1 ∧ s.getReg .x12=topBit64 x.2.2)
    (right:s.getMem (VerifyWirePayload.slot j)=y.1 ∧ s.getMem (VerifyWirePayload.slot j+8)=y.2.1 ∧
      s.getMem (VerifyWirePayload.slot j+16)=topBit64 y.2.2) :
    let t:=select.res.toState s
    Steps Images.verifyImage s 5 5 t ∧ t.pc=correct (test n.val) ∧
    t.getReg .x29=y.1 ∧ t.getReg .x28=y.2.1 ∧ t.getReg .x7=topBit64 y.2.2 ∧
      t.getReg .x11=x.1 ∧ t.getReg .x10=x.2.1 ∧ t.getReg .x12=topBit64 x.2.2 := by
  intro t
  have b:=codeAt_drop Images.verifyImage 0x1f90 996 rfl (by decide)
  have ob : select.res.obligs s := by
    simp only [Result.obligs,select.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    clear t s pc idx ptr right left;revert j;decide +kernel
  have addr0 : s.getReg .x13+(-16)=VerifyWirePayload.slot j := by rw [ptr];exact (by decide +kernel : ∀ j:Fin 180,VerifyWirePayload.slot j+16+(-16)=VerifyWirePayload.slot j) j
  have addr8 : s.getReg .x13+(-8)=VerifyWirePayload.slot j+8 := by
    rw [ptr]; exact (by decide +kernel : ∀ j:Fin 180,VerifyWirePayload.slot j+16+(-8)=VerifyWirePayload.slot j+8) j
  have r: t.pc=(if CmpOp.ne.eval (s.getReg .x18 &&& 1) 0 then 0x1f14 else 0x1fa4) := by rfl
  rw [idx] at r
  have bp : (if CmpOp.ne.eval (W n.val &&& 1) 0 then (0x1f14:Word) else 0x1fa4)=correct (test n.val) :=
    (by decide +kernel : ∀ n:Fin 1024, (if CmpOp.ne.eval (W n.val &&& 1) 0 then (0x1f14:Word) else 0x1fa4)=correct (test n.val)) n
  refine ⟨block_steps select b ob (init_entry s pc),r.trans bp,?_,?_,?_,left⟩
  · change s.getMem (s.getReg .x13+(-16))=_;rw [addr0,right.1]
  · change s.getMem (s.getReg .x13+(-8))=_;rw [addr8,right.2.1]
  · change s.getMem (s.getReg .x13)=_;rw [ptr,right.2.2]

theorem order (p:Bool) (s:MachineState) (x y:Node129) (pc:s.pc=correct p)
    (rlo:s.getReg .x29=y.1) (rhi:s.getReg .x28=y.2.1) (rt:s.getReg .x7=topBit64 y.2.2)
    (llo:s.getReg .x11=x.1) (lhi:s.getReg .x10=x.2.1) (lt:s.getReg .x12=topBit64 x.2.2) :
    let t:=(reorder p).toState s
    Steps Images.verifyImage s (if p then 3 else 7) (if p then 3 else 7) t ∧
    t.pc=0x1f20 ∧ t.getReg .x5=(kid p x y).1 ∧ t.getReg .x6=(kid p x y).2.1 ∧
    t.getReg .x17=topBit64 (kid p x y).2.2 ∧ t.getReg .x11=(kid2 p x y).1 ∧
    t.getReg .x10=(kid2 p x y).2.1 ∧ t.getReg .x12=topBit64 (kid2 p x y).2.2 := by
  cases p
  · exact ⟨path_steps even trivial (init_entry s pc),rfl,llo,lhi,lt,rlo,rhi,rt⟩
  · exact ⟨path_steps odd trivial (init_entry s pc),rfl,rlo,rhi,rt,llo,lhi,lt⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperParent
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperParent.choose
