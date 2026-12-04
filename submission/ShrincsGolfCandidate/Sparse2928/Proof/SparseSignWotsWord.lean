import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsDecode
namespace ShrincsGolfCandidate.Sparse2928.SignWotsWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsDigitStep SignWotsBodies SignWotsLoops SignWotsExit
set_option maxHeartbeats 550000
set_option maxRecDepth 15000

theorem run (answer:Tape) (i:Nat) (s:MachineState) (l:Fin 4) (lf:BitVec 12) (ctr:BitVec 24)
    (tree:Word) (root:Node129) (input:SignWotsRequest.Input s l lf ctr tree root)
    (ra:s.getReg .x1=0x29d0) (tab:SignDecodeData.Present s) :
    let q:=_root_.Sparse2928.wordQ l lf.toNat ctr.toNat tree (PublicVerify.flatten root)
    let a:=answer i q
    let lo:=a.extractLsb' 0 64
    let hi:=a.extractLsb' 64 64
    ∃ k c t, Trace Images.signImage answer i s k c 1 1 t ∧ k≤355 ∧ c≤604 ∧
      t.pc=0x29d0 ∧ t.getReg .x2=SignWotsBlocks.caller ∧ t.getReg .x10=(if wotsAccept l lo hi then 1 else 0) ∧
      Saved s t ∧ (∀ ad:Word, (ad.toNat<0xffde80 ∨ 0xffdee0≤ad.toNat) ∧ (ad.toNat<0xffdf18 ∨ 0xffdf78≤ad.toNat) → t.getMem ad=s.getMem ad) ∧
      (wotsAccept l lo hi=true → ∀ j:Fin (htL l),
        VerifyDecodeReadback.read32 t.mem (slot j.val)=(W (extractDigit l lo hi j)).truncate 32) := by
  intro q a lo hi
  let u:=writeHash (SignWotsBlocks.request.res.toState s) a
  obtain ⟨event,pc,sp,ptr,layer⟩ := SignWotsRequest.query input answer i
  obtain ⟨saved,ura,loRead,hiRead,frame⟩ := SignWotsFrame.request s a
  have utab:SignDecodeData.Present u := fun ad bounds =>
    (frame ad (Or.inr (by omega))).trans (tab ad bounds)
  have layer':u.getReg .x17=W l.val:=layer.trans (input.layer.trans ((by decide +kernel : ∀ a:Fin 4, (BitVec.ofNat 4 a.val).setWidth 64=W a.val) l))
  obtain ⟨k,c,t,p,kb,cb,done⟩:=SignWotsDecode.run u l lo hi pc sp layer' ptr (ura.trans ra) utab loRead hiRead
  have tr:=event.trans (Trace.ofSteps p)
  refine ⟨_,_,t,tr,by omega,by omega,done.pc,done.sp,done.output,SignWotsFrame.trans saved done.saved,?_,done.result⟩
  intro ad h
  exact (done.frame ad (by unfold SignWotsDecode.Outside;omega)).trans (frame ad (by omega))

end ShrincsGolfCandidate.Sparse2928.SignWotsWord
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsWord.run
