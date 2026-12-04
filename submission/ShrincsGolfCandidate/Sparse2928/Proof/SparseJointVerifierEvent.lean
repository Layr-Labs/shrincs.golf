import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierPhase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointComparison
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.SparseBlindGame V3.BlindCore
open JointSecurity JointCoupling PublicVerify
open V3.SecTransfer (extend)
open V3.SecPlanting (Words)
open V3.SecFinish (queryTrace)
variable {E:Finset Query}
set_option maxHeartbeats 490000
set_option maxRecDepth 9000
set_option exponentiation.threshold 530

noncomputable def threatHash (t:Tables E) (d:SparseAdvance.State):Hash:=
  hybrid (Frames.seed t.key) t.lower t.upper (V3.SparseSignedCache.signedHash (splitHash t.key t.normal (fun _=>0)) t.key d)

def Event {α:Type} (t:Tables E) (z:Outcome α):Prop:=
  Sticky.Hit t.key z.1.1.2 (z.1.2,z.2) ∨
  (∃q∈z.1.1.2.credit.calls,UpperSecurity.WordThreat (threatHash t z.2.1) t.key q) ∨
  (Origins z.2.1 z.1.1.2 ∧ ¬CertifiedDigestCache z.1.1.2.hist.1 z.2.1)

theorem includes {α:Type} (t:Tables E):Includes (α:=α) t (Event t):=fun _=>Or.inl

noncomputable abbrev pk (t:Tables E):PublicKey:=issuedPublicKey (stored t.lo (asPast []) [])

private def successLog (log:SigningLog Images.sizes):List (Message×Wire.Signature):=
  log.filterMap (fun e=>e.2.map (fun w=>(e.1,w)))

private theorem log_from (log:SigningLog Images.sizes) (m:Message) (w:Wire.Signature):
    (m,w)∈successLog log ↔ log.Contains m w:=by
  rw [successLog,List.mem_filterMap]
  constructor
  · rintro ⟨e,mem,g⟩
    obtain ⟨v,hv,eq⟩:=Option.map_eq_some_iff.mp g
    obtain ⟨a,b⟩:=Prod.mk.inj eq
    exact ⟨e,mem,a,b ▸ hv⟩
  · rintro ⟨e,mem,em,ew⟩
    exact ⟨e,mem,by rw [ew];change some (e.1,w)=some (m,w);rw [em]⟩

private theorem recorded_entry (log:SigningLog Images.sizes) (m:Message) (res:Option Wire.Signature)
    (sig:Wire.Signature) (mem:(Sigma.mk (β:=(SigningSpec Images.sizes).Range) m res)∈log)
    (hit:res=some sig):log.Contains m sig:=
  ⟨Sigma.mk (β:=(SigningSpec Images.sizes).Range) m res,mem,rfl,hit⟩

theorem phase_event {α:Type} (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (m:Message) (wire:Wire.Signature) (v:Option α) (out:Running) (mz:Monitor) (dz:JointForward.Driver)
    (p:Wire.Decoded) (y:BitVec 256) (phase:Phase t memo d s m (pk t) wire out dz.1 p y)
    (fresh:¬out.log.Contains m wire):Event t (((v,out),mz),dz):=by
  classical
  by_cases word:∃q∈out.credit.calls,UpperSecurity.WordThreat (threatHash t dz.1) t.key q
  · exact .inr (.inl word)
  let q:=UpperSecurity.msgQuery m p
  let old:=rawNext s q y
  let w:Words E:=fun _=>0
  let h:=t.complete (memo.cacheQuery q y) w
  obtain ⟨yes,cell,known,bill⟩:=phase.fixed w
  have zE:extend E ∅ w=fun _=>0:=by
    funext a;change (none:Option (BitVec 256)).getD (if _ : a∈E then (0:BitVec 256) else 0)=0;simp
  have hEq:threatHash t dz.1=h:=by
    have same:=completed_hash t.key t.lower t.upper t.normal E (memo.cacheQuery q y) w dz.1 phase.links.memo_agrees
    rw [zE] at same;exact same
  have traces:queryTrace h (verify m (pk t) wire)⊆out.credit.calls:=by
    rw [bill];intro a mem;exact List.mem_append_left _ (List.mem_reverse.mpr mem)
  have safe:∀ a∈queryTrace h (verify m (pk t) wire),¬UpperSecurity.WordThreat h t.key a:=
    fun a mem no=>word ⟨a,traces mem,hEq.symm ▸ no⟩
  have pkeq:pk t=PublicSign.run h (PublicKeygen.keygen t.key):=
    (publickey_stable t.key t.lower t.upper t.normal _).symm
  have parsed:=parse_program m (pk t) wire p phase.parsed
  rw [parsed,pkeq] at yes safe known
  have fact:=accepted_facts t.lower t.upper _ t.key s.hist.2 (asPast s.hist.1) m p h hEq.symm
    (upper_clear h t.lower t.upper _ _ _ known) (phase.links.recorded w) safe
    (lower_clear h t.lower t.upper _ _ _ known) yes
  have logged (m':Message) (r:SparseAdvance.Row) (hr:dz.1.signed m'=some r) (sig:Wire.Signature)
      (issued:PublicSign.run h (PublicSign.sign t.key m')=some sig):(m',sig)∈successLog out.log:=by
    apply (log_from ..).mpr
    rw [phase.log]
    exact recorded_entry s.log m' (PublicSign.run h (PublicSign.sign t.key m')) sig
      (phase.links.issued m' r hr w) issued
  have origins:Origins dz.1 out:=by
    intro a entry
    exact phase.links.origins a (phase.hist ▸ entry)
  refine .inr (.inr ⟨origins,?_⟩)
  intro certified
  rcases prior_or_fresh_logged t.lower t.upper (splitHash t.key t.normal (fun _=>0)) t.key dz.1
    phase.links.digestOK h hEq.symm (successLog out.log) s.hist.1 logged m wire p phase.parsed fact with copied|unseen
  · exact fresh ((log_from ..).mp copied)
  · apply unseen.1
    exact certified q (h q) (_root_.Sparse2928.digest_domain ..) cell (phase.hist.symm ▸ unseen.2)

end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.phase_event
