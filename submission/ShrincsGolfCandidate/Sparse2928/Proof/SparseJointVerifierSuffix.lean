import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierDomains
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointForward
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.SparseBlindGame V3.BlindCore
open JointSecurity
set_option maxHeartbeats 360000
set_option maxRecDepth 7200

theorem request_at (g : Table Site) (hi : HighTable Site) (a b : Hash) (q : Query)
    (same : @Eq (BitVec 256) (a q) (b q)) (s : State Site) (flag : Bool) (record:Record Site) :
    (simulateQ (fixedMonitor g a) (request JointSecurity.registered hi q s)).run (record,flag)=
    (simulateQ (fixedMonitor g b) (request JointSecurity.registered hi q s)).run (record,flag) := by
  have read (dest : Option Site) (bad : Bool) :
      (simulateQ (fixedMonitor g a) (readResidual q dest s)).run (record,bad)=
      (simulateQ (fixedMonitor g b) (readResidual q dest s)).run (record,bad) := by
    cases dest <;>
      simp only [readResidual,raw,test,simulateQ_bind,simulateQ_spec_query,
        simulateQ_pure,fixedMonitor,records,StateT.run_bind,StateT.run_pure,StateT.run,pure_bind,same]
  cases hc:s.cache q with
  | some y => simp only [request,hc,simulateQ_pure]
  | none =>
    cases hf:JointSecurity.registered q with
    | none => simpa only [request,hc,hf] using read none flag
    | some f =>
      cases he:inspect s.seen f.inputs with
      | different => exact (by simpa only [request,hc,hf,he] using read (some f.site) flag)
      | known =>
        simp only [request,hc,hf,he,disclose,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
          fixedMonitor,records,StateT.run]
      | guess d x =>
        simp only [request,hc,hf,he,probe,simulateQ_bind,simulateQ_spec_query,
          fixedMonitor,records,StateT.run_bind,StateT.run,pure_bind]
        apply read

def liftPublic {α:Type} (p:PublicVerify.M α):OracleComp Play α:=liftM (liftM p:OracleComp World α)

theorem play_step {α:Type} (hi:HighTable Site) (q:Query) (k:BitVec 256→PublicVerify.M α) (s:Running):
    play hi (liftPublic (HashSpec.query q >>=k)) s =
      move hi (.inl (.inr q)) s >>= fun o=>match o.1 with
        | none=>pure (none,o.2)
        | some y=>play hi (liftPublic (k y)) o.2:=by
  simp only [liftPublic,liftM_bind]
  change play hi (Play.query (.inl (.inr q)) >>= _) s=_
  rw [play,construct_query_bind]
  apply congrArg (fun f=>move hi (.inl (.inr q)) s >>= f);funext o;cases o with | mk val st=>cases val <;> rfl

theorem play_ret {α:Type} (hi:HighTable Site) (x:α) (s:Running):
    play hi (liftPublic (pure x)) s=pure (some x,s):=by simp only [liftPublic,liftM_pure,play,construct_pure]

/-- After the single H_MSG request, every physical oracle step uses the original
blind monitor. The credit cutoff can remove a path. Every returned path is a
path of the unrestricted public computation with exactly the same steps. -/
theorem suffix_path {α:Type} (g:Table Site) (hi:HighTable Site) (normal r:Hash)
    (agree:∀ q,Domain q→ @Eq (BitVec 256) (normal q) (r q))
    (p:PublicVerify.M α) (domains:Only p) (s:Running) (mo:JointSecurity.Monitor) (d:JointForward.Driver)
    (v:α) (out:Running) (mz:JointSecurity.Monitor) (dz:JointForward.Driver)
    (ran:(((some v,out),mz),dz) ∈ support (JointForward.run g normal (play hi (liftPublic p) s) (mo,d))):
    dz=d ∧ out.hist=s.hist ∧ out.log=s.log ∧
      ((v,out.shadow),mz)∈support ((simulateQ (fixedMonitor g r) (publicHash hi p s.shadow)).run mo) :=by
  induction p using OracleComp.inductionOn generalizing s mo d with
  | pure x=>
    rw [play_ret,JointForward.run_pure] at ran
    simp only [mem_support_pure_iff] at ran
    have e:=ran
    cases e
    exact ⟨rfl,rfl,rfl,by simp only [publicHash,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff]⟩
  | query_bind q k ih=>
    change Domain q ∧ ∀ y,Only (k y) at domains
    obtain ⟨dom,others⟩:=domains
    have off:_root_.Sparse2928.tag q≠3:=by rcases dom with eq|eq <;> rw [eq] <;> decide
    rw [play_step,JointForward.run_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨⟨⟨first,mid⟩,mo1⟩,d1⟩,take,rest⟩:=ran
    cases first with
    | none=>
      rw [JointForward.run_pure,mem_support_pure_iff] at rest;cases rest
    | some y=>
      change _∈support (JointForward.run g normal (play hi (liftPublic (k y)) mid) (mo1,d1)) at rest
      obtain ⟨dend,hist,log,tail⟩:=ih y (others y) mid mo1 d1 rest
      by_cases empty:s.credit.left=0
      · simp only [move,empty,if_true,JointForward.run_pure,mem_support_pure_iff] at take;cases take
      · simp only [move,empty,if_false,off,JointForward.run_bind,JointForward.blind_run,mem_support_bind_iff,
          support_map,List.mem_map,Set.mem_image,JointForward.run_pure,mem_support_pure_iff] at take
        obtain ⟨_,⟨⟨⟨a,z⟩,rec⟩,first,rfl⟩,eq⟩:=take
        cases eq
        change ((a,z),rec)∈support ((simulateQ (fixedMonitor g normal) (request JointSecurity.registered hi q s.shadow)).run mo) at first
        have row:=request_at g hi normal r q (agree q dom) s.shadow mo.2 mo.1
        rw [row] at first
        refine ⟨dend,hist,log,?_⟩
        simp only [publicHash,construct_query_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff]
        exact ⟨((a,z),rec),first,tail⟩


def billed {α:Type} (p:PublicVerify.M α):List Query→PublicVerify.M (α×List Query):=
  OracleComp.construct (fun x qs=>pure (x,qs)) (fun q _ next qs=>HashSpec.query q >>= fun y=>next y (q::qs)) p

theorem billed_value {α:Type} (h:Hash) (p:PublicVerify.M α) (qs:List Query):
    PublicSign.run h (billed p qs)=(PublicSign.run h p,(V3.SecFinish.queryTrace h p).reverse++qs):=by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure x=>rfl
  | query_bind q k ih=>
    simp only [billed,construct_query_bind,PublicSign.run,evalWithAnswerFn_bind,V3.SecFinish.queryTrace,List.reverse_cons,List.append_assoc]
    exact ih (h q) (q::qs)

theorem billed_trace {α:Type} (h:Hash) (p:PublicVerify.M α) (qs:List Query):
    V3.SecFinish.queryTrace h (billed p qs)=V3.SecFinish.queryTrace h p:=by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure x=>rfl
  | query_bind q k ih=>
    change q::V3.SecFinish.queryTrace h (billed (k (h q)) (q::qs))=q::V3.SecFinish.queryTrace h (k (h q))
    rw [ih]

theorem billed_path {α:Type} (g:Table Site) (hi:HighTable Site) (normal r:Hash)
    (agree:∀ q,Domain q→ @Eq (BitVec 256) (normal q) (r q))
    (p:PublicVerify.M α) (domains:Only p) (s:Running) (mo:JointSecurity.Monitor) (d:JointForward.Driver)
    (v:α) (out:Running) (mz:JointSecurity.Monitor) (dz:JointForward.Driver)
    (ran:(((some v,out),mz),dz) ∈ support (JointForward.run g normal (play hi (liftPublic p) s) (mo,d))):
    dz=d ∧ out.hist=s.hist ∧ out.log=s.log ∧
      (((v,out.credit.calls),out.shadow),mz)∈support ((simulateQ (fixedMonitor g r) (publicHash hi (billed p s.credit.calls) s.shadow)).run mo) :=by
  induction p using OracleComp.inductionOn generalizing s mo d with
  | pure x=>
    rw [play_ret,JointForward.run_pure] at ran
    simp only [mem_support_pure_iff] at ran
    have e:=ran
    cases e
    exact ⟨rfl,rfl,rfl,by simp only [billed,publicHash,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff]⟩
  | query_bind q k ih=>
    change Domain q ∧ ∀ y,Only (k y) at domains
    obtain ⟨dom,others⟩:=domains
    have off:_root_.Sparse2928.tag q≠3:=by rcases dom with eq|eq <;> rw [eq] <;> decide
    rw [play_step,JointForward.run_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨⟨⟨first,mid⟩,mo1⟩,d1⟩,take,rest⟩:=ran
    cases first with
    | none=>
      rw [JointForward.run_pure,mem_support_pure_iff] at rest;cases rest
    | some y=>
      change _∈support (JointForward.run g normal (play hi (liftPublic (k y)) mid) (mo1,d1)) at rest
      obtain ⟨dend,hist,log,tail⟩:=ih y (others y) mid mo1 d1 rest
      by_cases empty:s.credit.left=0
      · simp only [move,empty,if_true,JointForward.run_pure,mem_support_pure_iff] at take;cases take
      · simp only [move,empty,if_false,off,JointForward.run_bind,JointForward.blind_run,mem_support_bind_iff,
          support_map,List.mem_map,Set.mem_image,JointForward.run_pure,mem_support_pure_iff] at take
        obtain ⟨_,⟨⟨⟨a,z⟩,rec⟩,first,rfl⟩,eq⟩:=take
        cases eq
        change ((a,z),rec)∈support ((simulateQ (fixedMonitor g normal) (request JointSecurity.registered hi q s.shadow)).run mo) at first
        have row:=request_at g hi normal r q (agree q dom) s.shadow mo.2 mo.1
        rw [row] at first
        refine ⟨dend,hist,log,?_⟩
        simp only [billed,publicHash,construct_query_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff]
        exact ⟨((a,z),rec),first,tail⟩

end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.suffix_path

#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.billed_path
