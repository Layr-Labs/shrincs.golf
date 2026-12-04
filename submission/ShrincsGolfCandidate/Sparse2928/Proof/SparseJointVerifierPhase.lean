import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierSuffix
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCoupling
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.SparseBlindGame V3.BlindCore
open JointSecurity JointCoupling PublicVerify
open V3.SecTransfer (extend)
open V3.SecPlanting (Words)
open V3.SecFinish (queryTrace)
variable {E:Finset Query}
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 440000
set_option maxRecDepth 8500
set_option exponentiation.threshold 520

structure Phase (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (m:Message) (pk:PublicKey) (wire:Wire.Signature) (out:Running) (last:SparseAdvance.State)
    (p:Wire.Decoded) (y:BitVec 256):Prop where
  parsed:Wire.decodeNodes wire=some p
  driver:last=digestState d (UpperSecurity.msgQuery m p) y
  hist:out.hist=s.hist
  log:out.log=s.log
  links:Links t (memo.cacheQuery (UpperSecurity.msgQuery m p) y) last (rawNext s (UpperSecurity.msgQuery m p) y)
  fixed : ∀w:Words E,
    let q:=UpperSecurity.msgQuery m p
    let h:=t.complete (memo.cacheQuery q y) w
    PublicSign.run h (verify m pk wire)=some () ∧ last.cache q=some (h q) ∧
      KnownCalls h t.lo (asPast s.hist.1) s.hist.2 (queryTrace h (verify m pk wire)) ∧
      out.credit.calls=(queryTrace h (verify m pk wire)).reverse++s.credit.calls

private theorem raw_move (t:Tables E) (s:Running) (d:JointForward.Driver) (mo:Monitor) (q:Query)
    (tag:_root_.Sparse2928.tag q=3) (y:BitVec 256) (next:Running) (mn:Monitor) (dn:JointForward.Driver)
    (path:(((some y,next),mn),dn)∈support (JointForward.run t.lo t.normal (move t.hi (.inl (.inr q)) s) (mo,d))):
    (y,dn.1)∈support (SparseAdvance.raw q d.1) ∧ mn=mo ∧ next=rawNext s q y ∧ dn.2=d.2 :=by
  by_cases empty:s.credit.left=0
  · simp only [move,empty,if_true,JointForward.run_pure,mem_support_pure_iff] at path;cases path
  · simp only [move,empty,if_false,tag,if_true,JointForward.run_bind,JointForward.tape_query,
      JointForward.run_pure,mem_support_bind_iff,mem_support_pure_iff] at path
    obtain ⟨_,⟨⟨a,drv⟩,arr,rfl⟩,rest⟩:=path
    cases rest
    change (_,drv)∈support (do let z←SparseAdvance.raw q d.1;pure (z.1,z.2,d.2 || decide (JointCost.advanceMark d.1 (.inl (.inr q)) z.1))) at arr
    simp only [mem_support_bind_iff,mem_support_pure_iff] at arr
    obtain ⟨⟨v,dr⟩,real,e⟩:=arr
    cases e
    exact ⟨real,rfl,rfl,by rw [show decide (JointCost.advanceMark d.1 (.inl (.inr q)) v)=false from decide_eq_false (fun a=>a),Bool.or_false]⟩

private theorem post_fixed (t:Tables E) (memo:QueryCache HashSpec) (s:Running) (dn:SparseAdvance.State)
    (m:Message) (pk:PublicKey) (wire:Wire.Signature) (p:Wire.Decoded) (y:BitVec 256)
    (parsed:Wire.decodeNodes wire=some p) (out:Running) (flag adv:Bool) (mz:Monitor)
    (links:Links t (memo.cacheQuery (UpperSecurity.msgQuery m p) y) dn (rawNext s (UpperSecurity.msgQuery m p) y))
    (cell:dn.cache (UpperSecurity.msgQuery m p)=some y) (w:Words E)
    (path:((((some (some ()),out),mz),(dn,adv)))∈support (JointForward.run t.lo t.normal
      (play t.hi (liftPublic (afterDigest pk p y)) (rawNext s (UpperSecurity.msgQuery m p) y))
      ((s.shadow.seen,flag),(dn,adv)))) (clear:mz.2=false):
    let q:=UpperSecurity.msgQuery m p
    let h:=t.complete (memo.cacheQuery q y) w
    PublicSign.run h (verify m pk wire)=some () ∧ dn.cache q=some (h q) ∧
      KnownCalls h t.lo (asPast s.hist.1) s.hist.2 (queryTrace h (verify m pk wire)) ∧
      out.credit.calls=(queryTrace h (verify m pk wire)).reverse++s.credit.calls:=by
  intro q h
  let dig:=extend E ∅ w
  let base:=V3.SparseSignedCache.signedHash (splitHash t.key t.normal dig) t.key dn
  let res:=seedResidual (Frames.seed t.key) t.lower t.upper base
  let sn:=rawNext s q y
  have hy:hybrid (Frames.seed t.key) t.lower t.upper base=h:=
    completed_hash t.key t.lower t.upper t.normal E _ w dn links.memo_agrees
  have href:reference JointSecurity.registered t.lo t.hi res=h:=(as_reference ..).symm.trans hy
  have tag:_root_.Sparse2928.tag q=3:=_root_.Sparse2928.digest_domain ..
  have comp (a:Query) (clean:¬UpperSecurity.SecretHit t.key a):@Eq (BitVec 256) (res a) (plainResidual t.normal dig dn a):=
    secret_free t.key t.lower t.upper t.normal dig dn a clean
  have normal (a:Query) (dom:Domain a):@Eq (BitVec 256) (t.normal a) (res a):=by
    have no:_root_.Sparse2928.tag a≠3:=by rcases dom with e|e <;> rw [e] <;> decide
    rw [comp a (by rintro (⟨eq,_⟩|⟨eq,_⟩) <;> rcases dom with tag|tag <;> omega),plainResidual,if_neg no]
  have cy:h q=y:=by
    rw [←href,reference,registered_ordinary q (by omega)]
    change res q=y
    rw [comp q (by rintro (⟨eq,_⟩|⟨eq,_⟩) <;> omega),plainResidual,if_pos tag,cell];rfl
  let prog:=afterDigest pk p y
  have prior:Coherent JointSecurity.registered t.lo res sn.shadow:=
    replace_residual t.lo _ _ _ (links.circuit dig) (fun a z hit=>(comp a (links.safe a z hit)).symm)
  have eff:=billed_path t.lo t.hi t.normal res normal prog (tail_only ..) sn (sn.shadow.seen,flag) (dn,adv) (some ()) out mz (dn,adv) path
  obtain ⟨vals,_,_,calls⟩:=clear_hash_run t.lo t.hi res (asPast s.hist.1) s.hist.2 (billed prog sn.credit.calls)
    sn.shadow prior links.synced flag (((some (),out.credit.calls),out.shadow),mz) eff.2.2.2 clear
  rw [href,billed_value] at vals
  rw [href,billed_trace] at calls
  have answer:PublicSign.run h prog=some ():= (congrArg Prod.fst vals).symm
  have bill:out.credit.calls=(queryTrace h prog).reverse++(q::s.credit.calls):=congrArg Prod.snd vals
  rw [parse_program m pk wire p parsed,split_verifier]
  have qh:evalWithAnswerFn h (V3.Spec.queryH q)=y:=cy
  have trace:queryTrace h (V3.Spec.queryH q >>= afterDigest pk p)=q::queryTrace h prog:=by
    change q::queryTrace h (afterDigest pk p (h q))=q::queryTrace h prog;rw [cy]
  change PublicSign.run h (V3.Spec.queryH q >>= afterDigest pk p)=some () ∧ _ ∧ _ ∧ _
  rw [trace]
  refine ⟨?_,by rw [cy];exact cell,?_,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using bill⟩
  · simpa only [PublicSign.run,evalWithAnswerFn_bind,qh] using answer
  · intro a mem;rcases List.mem_cons.mp mem with rfl|later
    · intro f impossible;rw [registered_ordinary _ (by omega)] at impossible;cases impossible
    · exact calls a later

theorem accepted (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (links:Links t memo d s) (m:Message) (pk:PublicKey) (wire:Wire.Signature)
    (out:Running) (mz:Monitor) (dz:JointForward.Driver) (flag adv:Bool)
    (path:(((some (some ()),out),mz),dz)∈support (JointForward.run t.lo t.normal (play t.hi (liftPublic (verify m pk wire)) s)
      ((s.shadow.seen,flag),(d,adv)))) (clear:mz.2=false):
    ∃p y, Phase t memo d s m pk wire out dz.1 p y ∧ dz.2=adv:=by
  cases parsed:Wire.decodeNodes wire with
  | none=>
    have no:verify m pk wire=pure none:=by simp only [verify,parsed]
    rw [no,play_ret,JointForward.run_pure,mem_support_pure_iff] at path;cases path
  | some p=>
    let q:=UpperSecurity.msgQuery m p
    have tag:_root_.Sparse2928.tag q=3:=_root_.Sparse2928.digest_domain ..
    rw [parse_program m pk wire p parsed,split_verifier] at path
    change _∈support (JointForward.run _ _ (play _ (liftPublic (HashSpec.query q >>= afterDigest pk p)) _) _) at path
    rw [play_step,JointForward.run_bind,mem_support_bind_iff] at path
    obtain ⟨⟨⟨⟨v,next⟩,mo⟩,dr⟩,first,rest⟩:=path
    cases v with
    | none=>rw [JointForward.run_pure,mem_support_pure_iff] at rest;cases rest
    | some y=>
      obtain ⟨raw,rfl,rfl,ad⟩:=raw_move t s (d,adv) (s.shadow.seen,flag) q tag y next mo dr first
      change _∈support (JointForward.run t.lo t.normal (play t.hi (liftPublic (afterDigest pk p y)) (rawNext s q y)) _) at rest
      have group:=suffix_path t.lo t.hi t.normal t.normal (fun _ _=>rfl) (afterDigest pk p y) (tail_only ..) _ _ _ (some ()) out mz dz rest
      obtain ⟨driverEq,hs,ls,_⟩:=group
      subst dz
      obtain ⟨dr,fl⟩:=dr
      change fl=adv at ad;subst fl
      have ln:=links_digest t memo d s links q tag (y,dr) raw
      exact ⟨p,y,⟨parsed,raw_state q d (y,dr) raw,hs,ls,ln,fun w=>post_fixed t memo s dr m pk wire p y parsed out flag adv mz ln (SparseAdvance.raw_extends d q (y,dr) raw).2 w rest clear⟩,rfl⟩

end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.accepted
