import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperPrologue
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

shrincs_block head := symRunAux {} (Images.verifyCode.drop 842) 0x1d28 3 SymState.init
shrincs_block initLoop := pathRun {} Images.verifyImage 0x1d68 7 0x1d34 (pin SymState.init .x2 sp)

theorem after_clear (s:MachineState) (l:Fin 4) (leaf:Fin 1024) (tree:Word) (pc:s.pc=0x1d28)
    (h:Info s l leaf.val tree):
    let u:=head.res.toState s
    let t:=initLoop.res.toState u
    Steps Images.verifyImage s 10 10 t ∧ t.pc=0x1d68 ∧ t.getReg .x14=0 ∧
    VerifyUpperRound.Control t l leaf.val tree ∧ t.getReg .x8=0xffeae8 ∧ t.getReg .x18=W leaf.val ∧
    t.getReg .x13=W (65536*leaf.val) ∧ t.getReg .x21=W (4096*l.val) ∧ t.getReg .x22=W (htH l) ∧
    ∀ ad,t.getMem ad=s.getMem ad := by
  intro u t
  have first:=block_steps head (codeAt_drop Images.verifyImage 0x1d28 842 rfl (by decide)) trivial (init_entry s pc)
  have p:u.pc=0x1d34:=by
    change (if CmpOp.ge.eval 0 (s.getReg .x23) then _ else _)=_
    rw [h.count];have ok:CmpOp.ge.eval 0 (W (htL l))=false:=
      (by decide +kernel :∀ k:Fin 4,CmpOp.ge.eval 0 (W (htL k))=false) l
    rw [ok];rfl
  have second:=path_steps initLoop trivial (pin_entry (init_entry u p) h.stack)
  have hr:t.getReg .x13=W (65536*leaf.val):=by
    change s.getReg .x18<<<(16:Nat)=_;rw [h.index]
    exact (by decide +kernel :∀ v:Fin 1024,W v.val<<<(16:Nat)=W (65536*v.val)) leaf
  have ly:t.getReg .x21=W (4096*l.val):=by
    change s.getReg .x21<<<(12:Nat)=_;rw [h.layer]
    exact (by decide +kernel :∀ v:Fin 4,W v.val<<<(12:Nat)=W (4096*v.val)) l
  have cap:t.getReg .x15=W (VerifyUpperRound.w71 l).val:=by
    change s.getReg .x25+(-1)=_;rw [h.radix]
    exact (by decide +kernel :∀ v:Fin 4,W (htW v)+(-1)=W (VerifyUpperRound.w71 v).val) l
  have hdr:t.getReg .x17=VerifyUpperChain.base l.val leaf.val 0 0:=by
    change t.getReg .x13+t.getReg .x21=_;rw [hr,ly]
    unfold W VerifyUpperChain.base
    rw [BitVec.ofNat_add_ofNat];congr 1 <;> omega
  exact ⟨first.trans second,rfl,rfl,⟨rfl,rfl,h.adr,cap,rfl,hdr,h.node,h.digits,h.count,h.ends⟩,
    h.out,h.index,hr,ly,h.height,fun _=>rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue.after_clear
