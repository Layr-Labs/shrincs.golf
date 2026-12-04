import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterCases
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open SignController (cost)
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

theorem fixedInputs (h:Hash)(sk:SecretKey)(m:Message)(res:Option (Nat×DigestGate.Coordinates)×Nat)
    (val:run h (scan (nonce h sk m) m)=SignDigestSearch.publicResult res.1)(cnt:Spec.hashCalls h (scan (nonce h sk m) m)=res.2):
    let r:=nonce h sk m
    (∀b,cost b h (sign sk m)=1+res.2+cost b h (finish sk r (SignDigestSearch.publicResult res.1))) ∧
    run h (sign sk m)=(run h (finish sk r (SignDigestSearch.publicResult res.1))).map Wire.encodeNodes:=by
  intro r
  have costs'(b:Bool):cost b h (sign sk m)=1+res.2+cost b h (finish sk r (SignDigestSearch.publicResult res.1)):=by
    rw [costs];change 1+Spec.hashCalls h (scan r m)+cost b h (finish sk r (run h (scan r m)))=_;rw [cnt,val]
  have value':run h (sign sk m)=(run h (finish sk r (SignDigestSearch.publicResult res.1))).map Wire.encodeNodes:=by
    rw [value];change (run h (finish sk r (run h (scan r m)))).map Wire.encodeNodes=_;rw [val]
  exact ⟨costs',value'⟩

theorem dispatched (bottom:Bottom)(h:Hash)(off:Nat)(sk:SecretKey)(m:Message)
    (res:Option (Nat×DigestGate.Coordinates)×Nat)
    (ent:let r:=nonce h sk m
         ∃ k c s,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c (1+res.2) (1+res.2) s ∧
         k≤28000+690*res.2 ∧ c≤28000+690*res.2 ∧ res.2≤2^25 ∧ SignForestEnter.CarryPost s sk r res.1)
    (val:run h (scan (nonce h sk m) m)=SignDigestSearch.publicResult res.1)(cnt:Spec.hashCalls h (scan (nonce h sk m) m)=res.2):
    ∃t k c,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c
      (cost true h (sign sk m)) (cost false h (sign sk m)) t ∧ k+1<CYCLE_LIMIT ∧ c+1<CYCLE_LIMIT ∧
      SignController.Halt t (run h (sign sk m)):=by
  obtain ⟨k,c,s,trace,kb,cb,lim,post⟩:=ent
  have eq:=fixedInputs h sk m res val cnt
  exact physicalCases bottom h off sk m _ res k c s trace kb cb lim post val eq.1 eq.2
end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.dispatched
