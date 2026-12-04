import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestAgreement
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify OracleComp
open SignController (cost bindCost)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

def nonce (h:Hash)(sk:SecretKey)(m:Message):BitVec 128:=_root_.Sparse2928.nonceOf (h (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
noncomputable def scan (r:BitVec 128)(m:Message) :=SignDigestSearch.publicSearch m r (2^25) 0
noncomputable def first (h:Hash)(sk:SecretKey)(t:SampleTape.Fields):Acc:=
  let v:=run h (forestSign sk t)
  ⟨v.1,v.2,fun _=>0⟩
noncomputable def Upper (sk:SecretKey)(t:SampleTape.Fields)(r:BitVec 128)(f:Nat)(v:Label×List Label):M (Option Wire.Decoded):=do
  let a←SignController.rest sk t.1 (List.finRange 4) (some ⟨v.1,v.2,fun _=>0⟩)
  return a.map (decoded r f)
noncomputable def finish (sk:SecretKey)(r:BitVec 128):Option (Nat×SampleTape.Fields)→M (Option Wire.Decoded)
  | none=>pure none
  | some (n,t)=>forestSign sk t >>= Upper sk t r n

theorem unpack (sk:SecretKey)(m:Message):
    signDecoded sk m=Spec.queryH (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m) >>= fun a=>
    scan (_root_.Sparse2928.nonceOf a) m >>= finish sk (_root_.Sparse2928.nonceOf a):=by
  unfold signDecoded;apply congrArg (fun cont=>Spec.queryH _ >>= cont);funext a
  apply congrArg (fun cont=>scan (_root_.Sparse2928.nonceOf a) m >>= cont)
  funext v;cases v with
  | none=>rfl
  | some z=>obtain ⟨n,t⟩:=z;apply congrArg (fun cont=>forestSign sk t >>= cont);funext x;cases x;rfl

theorem runBind {α β:Type}(h:Hash)(v:M α)(fn:α→M β):run h (v >>= fn)=run h (fn (run h v)):=by simp only [run,evalWithAnswerFn_bind]
theorem scan_blocks (r:BitVec 128)(m:Message)(h:Hash)(b:Bool):
    cost b h (scan r m)=Spec.hashCalls h (scan r m):=by
  change cost b h (PublicSign.search _ _ _ _)=cost false h (PublicSign.search _ _ _ _)
  unfold cost;rw [SignCost.search_trials h b _ _ (fun _=>by cases b <;>rfl),SignCost.search_trials h false _ _ (fun _=>rfl)]

theorem costs (h:Hash)(sk:SecretKey)(m:Message)(b:Bool):cost b h (sign sk m)=
    1+Spec.hashCalls h (scan (nonce h sk m) m)+cost b h (finish sk (nonce h sk m) (run h (scan (nonce h sk m) m))):=by
  rw [sign,map_eq_bind_pure_comp,bindCost];change _+0=_;rw [Nat.add_zero]
  rw [unpack,bindCost,bindCost,scan_blocks]
  have one:cost b h (Spec.queryH (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))=1:=by cases b <;>rfl
  rw [one,Nat.add_assoc];rfl

theorem value (h:Hash)(sk:SecretKey)(m:Message):run h (sign sk m)=
    (run h (finish sk (nonce h sk m) (run h (scan (nonce h sk m) m)))).map Wire.encodeNodes:=by
  unfold sign;change (evalWithAnswerFn h (_ <$> _))=_
  rw [evalWithAnswerFn_map];congr 1
  rw [unpack];exact (runBind ..).trans (runBind ..)

theorem positiveCost (h:Hash)(sk:SecretKey)(r:BitVec 128)(n:Nat)(t:SampleTape.Fields)(b:Bool):
   cost b h (finish sk r (some (n,t)))=cost b h (forestSign sk t)+cost b h (SignController.program sk t.1 r n (first h sk t)):=by
  unfold finish;rw [bindCost];congr 1
  unfold Upper SignController.program;rw [bindCost,bindCost];rfl
theorem positiveValue (h:Hash)(sk:SecretKey)(r:BitVec 128)(n:Nat)(t:SampleTape.Fields):
   (run h (finish sk r (some (n,t)))).map Wire.encodeNodes=run h (SignController.program sk t.1 r n (first h sk t)):=by
  unfold finish;rw [runBind];unfold Upper SignController.program;rw [runBind,runBind]
  change ((run h (SignController.rest sk t.1 (List.finRange 4) (some (first h sk t)))).map (decoded r n)).map Wire.encodeNodes=_
  rw [Option.map_map];rfl
end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.costs
