import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfig
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

theorem run (s:MachineState) (sk:SecretKey) (l:Fin 4) (lf:BitVec 12) (target:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71)
    (targetWord:lf.setWidth 64=W target.val)
    (inputs:SignTreeEntry.Arguments s l lf tree (fun j=>(ds j).val)) (data:SignDecodeData.Present s)
    (lo:s.getMem 16=(Frames.seed sk).1) (hi:s.getMem 24=(Frames.seed sk).2):
    ∃ t,Steps Images.signImage s 5235 5235 t ∧ Initialized s t sk l target tree ds:=by
  obtain ⟨u,load,ldr⟩:=loaded s l lf tree _ inputs data
  obtain ⟨v,clearLoop,fr,ready⟩:=SignHtArrayClear.allRows u ldr.row
  have on (a:Word)(ok:frame a):v.getMem a=s.getMem a:=(fr.mem a (by unfold frame at ok;unfold SignHtArrayClear.outside;omega)).trans (ldr.mem a ok)
  have lr:(BitVec.ofNat 4 l.val).setWidth 64=W l.val:=by clear * - l;revert l;decide +kernel
  have carry(r:Reg)(ne:r≠.x10):v.getReg r=u.getReg r:=fr.regs r (by cases r <;> first |rfl|exact False.elim (ne rfl))
  have saved:SignHtReturn.Saved v s:=by
    intro i;apply (fr.mem _ ?_).trans (ldr.saved i);unfold SignHtArrayClear.outside;clear * - i;revert i;decide +kernel
  have word(j:Fin (htL l)):v.getWord32 (SignHtSeedChoice.loc j.val)=(W (ds j).val).truncate 32:=by
    apply Eq.trans _ (inputs.word j);apply congrArg (fun w:Word=>extractWord32 w (byteOffset (SignHtSeedChoice.loc j.val)/4))
    have shape(d:Fin 22):frame (alignToDword (SignHtSeedChoice.loc d.val)):=by unfold frame;clear * - d;revert d;decide +kernel
    exact on _ (shape (SignHtEnds.asDigit j))
  have pre:PreConfig s v sk l target tree ds:=⟨(carry _ (by decide)).trans ldr.stack,(carry _ (by decide)).trans ldr.count,
    (carry _ (by decide)).trans (ldr.layer.trans lr),(carry _ (by decide)).trans (ldr.target.trans targetWord),
    (carry _ (by decide)).trans ldr.treeReg,(carry _ (by decide)).trans ldr.out,(carry _ (by decide)).trans ldr.width,
    (carry _ (by decide)).trans ldr.buffer,(carry _ (by decide)).trans ldr.height,(carry _ (by decide)).trans ldr.digits,
    (fr.mem _ (by unfold SignHtArrayClear.outside;decide)).trans ldr.save,(fr.mem _ (by unfold SignHtArrayClear.outside;decide)).trans ldr.ptr,(fr.mem _ (by unfold SignHtArrayClear.outside;decide)).trans ldr.secret,
    (on _ (by unfold frame;decide)).trans lo,(on _ (by unfold frame;decide)).trans hi,word,saved,on⟩
  obtain ⟨t,p,cfg⟩:=configured s v sk l target tree ds pre ready.pc
  exact ⟨t,(load.trans clearLoop).trans p,cfg⟩
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtActivate.run
