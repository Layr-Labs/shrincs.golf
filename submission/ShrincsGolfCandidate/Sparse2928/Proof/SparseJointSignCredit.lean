import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditReply
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore V3.SparseSignedCache JointSecurity PublicSign PublicVerify
open V3.SecTransfer (extend)
open V3.SecPlanting (Words)
set_option maxHeartbeats 730000
set_option maxRecDepth 12500

private theorem same_pure {α:Type}{x y:α}(eq:(pure x:ProbComp α)=pure y):x=y:=by
  have hy:x∈support (pure y:ProbComp α):=by rw [←eq];simp
  simpa using hy

theorem installed (sk:SecretKey)(lw:LowerWords)(uw:UpperWords)(normal:Hash)
    (E:Finset Query)(memo:QueryCache HashSpec)(w:Words E)(st:SparseAdvance.State)
    (coh:SparseAdvance.Coherent st)(inv:JointOpening.DigestMemo sk memo st)
    (m:Message)(row:SparseAdvance.Row)(entry:st.signed m=some row)
    (old:Histories)(seen:Record Site)(valid:Sound (jointLow lw uw) seen)(sync:Synchronized (asPast old.1) old.2 seen)(bad:Bool):
    let h:=splitHash sk (hybrid (Frames.seed sk) lw uw normal) (extend E memo w)
    let g:=jointLow lw uw
    let qs:=charged h sk (rowResult row)
    let hs:=newHistories h sk old (rowResult row)
    let out:=stored g (asPast hs.1) hs.2
    qs.length≤SecTransfer.calls h (sign sk m) ∧ ∀ c:Credit,qs.length≤c.left→
      project g normal (signingReads (reply old seen row) c) (seen,bad)=
        pure ((some (run h (sign sk m),hs,out),charge qs c),out,bad):=by
  intro h g qs hs out
  let d:=splitHash sk normal (extend E ∅ w)
  let base:=signedHash d sk st
  let hh:=hybrid (Frames.seed sk) lw uw base
  have complete:hh=h:=completed_hash sk lw uw normal E memo w st inv
  have agree(q:Query)(tag:_root_.Sparse2928.tag q=4):@Eq (BitVec 256) (base q) (normal q):=by
    have off:¬DigestRegion sk q:=by
      rintro (a|⟨v,rfl⟩)
      · omega
      · have:=private_tag sk v;omega
    exact (signedHash_outside d sk st q off).trans (if_neg off)
  obtain ⟨y,path⟩:=signed_path lw uw base normal agree sk old seen valid sync (_root_.Sparse2928.nonceOf row.1) (rowResult row)
  change Reads g normal (reply old seen row) y (charged hh sk (rowResult row)) at path
  rw [complete] at path
  have exactResult: (simulateQ (fixedMonitor g normal) (reply old seen row)).run (seen,bad)=
      pure ((run h (sign sk m),hs,out),out,bad):=eager_reply sk lw uw normal E memo w st coh inv m row entry old seen valid sync bad
  have sel:selected h sk m=rowResult row:=by rw [←complete];exact (hybrid_row lw uw d sk st coh m row entry).2
  constructor
  · unfold qs;rw [←sel];exact fee h sk m
  · intro c limit
    obtain ⟨last,prior,paid⟩:=replay path c limit (seen,bad)
    have eq:=same_pure (prior.symm.trans exactResult)
    have ans:y=(run h (sign sk m),hs,out):=congrArg Prod.fst eq
    have finish:last=(out,bad):=congrArg Prod.snd eq
    rw [ans,finish] at paid
    exact paid

end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.installed
