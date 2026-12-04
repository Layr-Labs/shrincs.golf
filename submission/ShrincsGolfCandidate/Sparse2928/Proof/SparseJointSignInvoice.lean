import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLegalTests
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditReply
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore V3.SparseBlindGame
set_option maxHeartbeats 600000
set_option maxRecDepth 11000

theorem clip_billed_reads {α:Type}{g:Table Site}{h:Hash}{p:OracleComp (Blind Site) α}{x:α}{qs:List Query}
    (path:SignCredit.Reads g h p x qs)(c:Credit)(d:SparseAdvance.State):
    ∃ (ans:Option α)(paid:Credit),
      billed g (clip h (eraseTape (signingReads p c) d))=pure (((ans,paid),d),0) ∧
      (∀y,ans=some y→y=x) ∧ paid.left≤c.left ∧ ∃pre:List Query, paid.calls=pre++c.calls:=by
  induction path generalizing d c with
  | done x=>
    exact ⟨some x,c,rfl,fun _ e=>(Option.some.inj e).symm,Nat.le_refl _,[],rfl⟩
  | sha q k path ih=>
    unfold raw signingReads
    rw [construct_query_bind]
    by_cases empty:c.left=0
    · simp only [underlying,if_pos empty,eraseTape,construct_pure,clip_pure,billed_pure]
      exact ⟨none,c,rfl,(by intro y e;cases e),Nat.le_refl _,[],rfl⟩
    · simp only [underlying,empty,if_false,eraseTape,construct_query_bind,clip_bind,clip_query,clipStep,pure_bind]
      obtain ⟨ans,paid,run,val,size,pre,preEq⟩:=ih (spend q c) d
      refine ⟨ans,paid,run,val,size.trans (Nat.sub_le _ _),pre++[q],?_⟩
      rw [preEq,List.append_assoc];rfl
  | reveal site k path ih=>
    unfold disclose signingReads
    rw [construct_query_bind]
    simp only [underlying,eraseTape,construct_query_bind,clip_bind,clip_query,clipStep]
    exact ih c d

theorem clip_direct_reads {α:Type}{g:Table Site}{h:Hash}{p:OracleComp (Blind Site) α}{x:α}{qs:List Query}
    (path:SignCredit.Reads g h p x qs):billed g (clip h p)=pure (x,0):=by
  induction path with
  | done x=>rfl
  | sha q k path ih=>rw [raw,clip_bind,clip_query];change billed g (pure (h q) >>= _)=_;rw [pure_bind];exact ih
  | reveal s k path ih=>rw [disclose,clip_bind,clip_query];exact ih

theorem start_invoice (g:Table Site)(normal:Hash)(d:SparseAdvance.State):
    billed g (clip normal (eraseTape (inBlind startDisclosure) d))=
      pure ((stored g (asPast []) [],d),0):=by
  rw [eraseTape_inBlind,clip,simulateQ_map,billed_map]
  have ready:=clip_direct_reads (SignCredit.reveals g normal (scopeSites (Scope (asPast []) [])) (fun _=>none))
  rw [stored_empty_fill] at ready
  change (fun z : Record Site×Nat=>((z.1,d),z.2)) <$> billed g (clip normal startDisclosure)=_
  unfold startDisclosure
  rw [ready,map_pure]

theorem sign_invoice (g:Table Site)(normal:Hash)(old:Histories)(seen:Record Site)(row:SparseAdvance.Row)
    (sound:Sound g seen)(sync:Synchronized (asPast old.1) old.2 seen)(c:Credit)(d:SparseAdvance.State)
    (z:((Option Signed×Credit)×SparseAdvance.State)×Nat)
    (mem:z∈support (billed g (clip normal (eraseTape (signingReads (reply old seen row) c) d)))):
    z.2=0 ∧ z.1.2=d ∧ z.1.1.2.left≤c.left ∧ (∃pre:List Query,z.1.1.2.calls=pre++c.calls) ∧
    ∀sig hs recd,z.1.1.1=some (sig,hs,recd)→ Sound g recd ∧ Synchronized (asPast hs.1) hs.2 recd:=by
  let w:=labelSplit.symm (g,fun _=>0)
  have eq:jointLow w.2 w.1=g:=congrArg Prod.fst (labelSplit.apply_symm_apply (g,fun _=>0))
  rw [←eq] at sound ⊢
  rw [←eq] at mem
  let sel:=rowResult row
  let r:=_root_.Sparse2928.nonceOf row.1
  obtain ⟨x,path⟩:=SignCredit.signed_path w.2 w.1 normal normal (fun _ _=>rfl) 0 old seen sound sync r sel
  change SignCredit.Reads _ normal (reply old seen row) x _ at path
  have exactResult:=signed_at w.2 w.1 normal normal (fun _ _=>rfl) 0 old seen sound sync r sel false
  have value:=SignCredit.fixed_value path exactResult
  obtain ⟨ans,paid,fixed,hit,size,keep⟩:=clip_billed_reads path c d
  rw [fixed,mem_support_pure_iff] at mem
  subst z
  refine ⟨rfl,rfl,size,keep,?_⟩
  intro sig hs recd got
  have result:=(hit _ got).trans value
  have states:=congrArg (fun a:Signed=>(a.2.1,a.2.2)) result
  change (hs,recd)=_ at states
  cases states
  exact ⟨scope_sound _ _,stored_sync _ _ _⟩
end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.sign_invoice
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.start_invoice
