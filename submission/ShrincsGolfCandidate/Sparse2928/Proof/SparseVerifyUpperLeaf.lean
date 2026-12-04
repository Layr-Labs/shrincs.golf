import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperPacket20
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperPacket21
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperPacket22
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyUpperLeafQuery VerifyUpperBlocks
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

theorem run (ans:Tape) (index:Nat) (s:MachineState) (l:Fin 4) (leaf:Nat) (tree:Word) (f:Fin (htL l)→Node129)
    (hi:leaf<1024) (h:Ready s l.val leaf (htL l) tree f) :
    ∃ k c t, Trace Images.verifyImage ans index s k c 6 1 t ∧ k≤305 ∧ c≤1085 ∧
      Done s t (ans index (Frames.leafRequest l.val leaf tree f)) := by
  fin_cases l
  · exact VerifyUpperPacket21.run ans index s _ leaf tree f (by decide) hi h
  · exact VerifyUpperPacket21.run ans index s _ leaf tree f (by decide) hi h
  · exact VerifyUpperPacket22.run ans index s _ leaf tree f (by decide) hi h
  · exact VerifyUpperPacket20.run ans index s _ leaf tree f (by decide) hi h

shrincs_block save := symRunAux {} (Images.verifyCode.drop 946) 0x1ec8 6
  (pin (pin SymState.init .x2 sp) .x8 0xffeae8)

theorem save_result (u:MachineState) (l:Fin 4) (a:BitVec 256) (pc:u.pc=0x1ec8) (stk:u.getReg .x2=sp)
    (out:u.getReg .x8=0xffeae8) (height:u.getReg .x22=BitVec.ofNat 64 (htH l))
    (lo:u.getMem 0xffe838=a.extractLsb' 0 64) (hi:u.getMem 0xffe840=a.extractLsb' 64 64) :
    let t:=save.res.toState u
    Steps Images.verifyImage u 6 6 t ∧ t.pc=0x1ee0 ∧ t.getMem 0xffeae8=a.extractLsb' 0 64 ∧
    t.getMem 0xffeaf0=a.extractLsb' 64 64 ∧ t.getMem 0xffeaf8=0 ∧
    (∀ r:Reg,r∉[Reg.x10,.x11] → t.getReg r=u.getReg r) ∧
    ∀ ad:Word, ad.toNat<0xffeae8 ∨ 0xffeb00≤ad.toNat → t.getMem ad=u.getMem ad := by
  intro t
  have branch:t.pc=(if CmpOp.ge.eval 0 (u.getReg .x22) then 0x1fd4 else 0x1ee0) := by rfl
  have positive:CmpOp.ge.eval 0 (BitVec.ofNat 64 (htH l))=false := (by decide +kernel : ∀ l:Fin 4,CmpOp.ge.eval 0 (BitVec.ofNat 64 (htH l))=false) l
  refine ⟨block_steps save (codeAt_drop Images.verifyImage 0x1ec8 946 rfl (by decide)) trivial
    (pin_entry (pin_entry (init_entry u pc) stk) out),?_,lo,hi,rfl,?_,?_⟩
  · rw [branch,height,positive];rfl
  · intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | exact stk.symm | exact out.symm | rfl
  · intro ad ha;exact result_frame_outside_constants save.res u 0xffeae8 0xffeb00 ad ha (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf.run
