import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditTrace
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore JointSecurity PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def wordCalls (h:Hash)(q:Nat→Query)(l:Fin 4):Nat→Nat→List Query
  | 0,_=>[]
  | n+1,i=>q i::match readDigits l (h (q i)) with
    | some _=>[]
    | none=>wordCalls h q l n (i+1)

theorem raw_read {D:Type}(g:Table D)(base h:Hash)(q:Nat→Query)(same:∀i, @Eq (BitVec 256) (base (q i)) (h (q i)))
    (l:Fin 4)(fuel i:Nat):Reads g base (UpperSecurity.rawWordSearch q l fuel i)
    (run h (search q (readDigits l) fuel i)) (wordCalls h q l fuel i):=by
  induction fuel generalizing i with
  | zero=>exact .done _
  | succ n ih=>
    simp only [UpperSecurity.rawWordSearch,search,simulateQ_bind,run,evalWithAnswerFn_bind,eval_queryH,wordCalls]
    apply Reads.sha (q i)
    rw [same]
    cases res:readDigits l (h (q i)) with
    | none=>exact ih (i+1)
    | some d=>exact .done _

theorem word_size (h:Hash)(q:Nat→Query)(l:Fin 4)(fuel i:Nat):
    (wordCalls h q l fuel i).length=Spec.hashCalls h (search q (readDigits l) fuel i):=by
  induction fuel generalizing i with
  | zero=>rfl
  | succ n ih=>
    rw [wordCalls,search,Spec.hashCalls_bind,Spec.hashCalls_queryH,eval_queryH]
    cases e:readDigits l (h (q i)) with
    | some d=>rfl
    | none=>change _+1=1+_;rw [ih,Nat.add_comm]
def rowCalls(h:Hash)(pos:Position)(l:Fin 4)(a:Acc):=wordCalls h (UpperSecurity.signQuery pos l a) l (_root_.Sparse2928.trialCount (some l)) 0

theorem row_exists (g:Table UpperSecurity.Site)(raw h:Hash)(pos:Position)(l:Fin 4)(a:Acc)(hist:List UpperSecurity.Issued)(r:Record UpperSecurity.Site)
    (same:∀i,@Eq (BitVec 256) (raw (UpperSecurity.signQuery pos l a i)) (h (UpperSecurity.signQuery pos l a i))):
    ∃ b,Reads g raw (UpperSecurity.openRow hist pos l a r) b (rowCalls h pos l a):=by
  unfold UpperSecurity.openRow
  have trial:=raw_read g raw h (UpperSecurity.signQuery pos l a) same l (_root_.Sparse2928.trialCount (some l)) 0
  generalize hv:run h (search (UpperSecurity.signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=z at trial
  cases z with
  | none=>
    refine ⟨(none,hist,r),?_⟩;rw [←List.append_nil (rowCalls h pos l a)]
    apply trial.bind
    exact .done _
  | some nd=>
    rcases nd with ⟨n,d⟩
    refine ⟨?_,?proof⟩
    case proof =>
      rw [←List.append_nil (rowCalls h pos l a)]
      apply trial.bind
      apply (reveals g raw _ r).bind (b:=[])
      exact .done _
end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.row_exists
