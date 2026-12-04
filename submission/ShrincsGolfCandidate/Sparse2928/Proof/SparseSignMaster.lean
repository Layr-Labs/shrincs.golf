import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterFixed
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open SignController (cost)
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

theorem atFuel (h:Hash)(m:Message)(r:BitVec 128)(off fuel:Nat):
    let res:=SignDigestSearch.scan (fun _=>h) m r (off+1) 0 fuel
    let p:=SignDigestSearch.publicSearch m r fuel 0
    run h p=SignDigestSearch.publicResult res.1 ∧ Spec.hashCalls h p=res.2:=
  SignDigestSearch.fixed h m r fuel (off+1) 0

theorem actualScan (h:Hash)(m:Message)(r:BitVec 128)(off:Nat):
    let res:=SignDigestSearch.scan (fun _=>h) m r (off+1) 0 (2^25)
    run h (scan r m)=SignDigestSearch.publicResult res.1 ∧ Spec.hashCalls h (scan r m)=res.2:=
  atFuel h m r off (2^25)

noncomputable def answerAt (h:Hash)(off:Nat)(sk:SecretKey)(m:Message) :=SignDigestSearch.scan (fun _=>h) m (nonce h sk m) (off+1) 0 (2^25)
def FrontPacket (h:Hash)(off:Nat)(sk:SecretKey)(m:Message)(res:Option (Nat×DigestGate.Coordinates)×Nat):Prop:=
    ∃ k c s,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c (1+res.2) (1+res.2) s ∧
        k≤28000+690*res.2 ∧ c≤28000+690*res.2 ∧ res.2≤2^25 ∧ SignForestEnter.CarryPost s sk (nonce h sk m) res.1
def AnswerPacket (h:Hash)(sk:SecretKey)(m:Message)(res:Option (Nat×DigestGate.Coordinates)×Nat):Prop:=
    run h (scan (nonce h sk m) m)=SignDigestSearch.publicResult res.1 ∧ Spec.hashCalls h (scan (nonce h sk m) m)=res.2

theorem actualFront (front:Front)(h:Hash)(off:Nat)(sk:SecretKey)(m:Message):
    FrontPacket h off sk m (answerAt h off sk m):=front h off sk m
theorem actualAnswer (h:Hash)(off:Nat)(sk:SecretKey)(m:Message):
    AnswerPacket h sk m (answerAt h off sk m):=actualScan h m (nonce h sk m) off
theorem actualCase (bottom:Bottom)(h:Hash)(off:Nat)(sk:SecretKey)(m:Message)(res:Option (Nat×DigestGate.Coordinates)×Nat)
    (start:FrontPacket h off sk m res)(fixed:AnswerPacket h sk m res):
    ∃t k c,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c
      (cost true h (sign sk m)) (cost false h (sign sk m)) t ∧ k+1<CYCLE_LIMIT ∧ c+1<CYCLE_LIMIT ∧
      SignController.Halt t (run h (sign sk m)):=dispatched bottom h off sk m res start fixed.1 fixed.2

theorem physical (front:Front)(bottom:Bottom)(h:Hash)(off:Nat)(sk:SecretKey)(m:Message):
    ∃t k c,Trace Images.signImage (fun _=>h) off (SignFront.loaded sk m) k c
      (cost true h (sign sk m)) (cost false h (sign sk m)) t ∧ k+1<CYCLE_LIMIT ∧ c+1<CYCLE_LIMIT ∧
      SignController.Halt t (run h (sign sk m)):=actualCase bottom h off sk m (answerAt h off sk m) (actualFront front h off sk m) (actualAnswer h off sk m)
end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.physical
