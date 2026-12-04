import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointPlant
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerExtraction
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestLeaves
import ShrincsGolfCandidate.Sparse2928.Proof.SparseStrongReplay
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign LowerSecurity
open V3.SecFinish (queryTrace)
set_option maxHeartbeats 850000
set_option maxRecDepth 9300
variable {I : Type}

theorem checked_leaf (c : TraceContext I Slot) (i : Slot) (s : LowerSecurity.Site) (b : Bool)
    (usingMatch : (readLabel b (c.input i)).Matches (low c.w s)→c.need i) :
    c.Checks (.label i) s b := by
  intro _ _ m j mem
  obtain rfl:=List.mem_singleton.mp mem
  exact usingMatch m

theorem actual_lower (h : Hash) (l : LowerWords) (base : Hash) (sk : SecretKey) (hh : h=LowerSecurity.plantRef (Frames.seed sk) l base)
    (past : I→SampleTape.Fields) (t : SampleTape.Fields) (p : Wire.Decoded) (calls : List Query) (clear : Clear h l past calls)
    (inside : ∀q∈queryTrace h (forest t p),q∈calls) (root : run h (forest t p)=(run h (forestSign sk t)).1) :
    ActualLower h sk t p ∧ SampleTape.registeredRoute past t := by
  have canonical : (run h (forestSign sk t)).1=Frames.asWide (loNode (l (.outer (BitVec.ofNat 64 t.1.val) 0 5))) := by
    rw [hh,Honest.forest_eq]
  have dest:=root.trans canonical
  let c : TraceContext I Slot:=⟨h,l,past,calls,p.nodes,Honest.CompleteLeaf l base sk t p,clear⟩
  have checkedRows : RowChecks c t := by
    constructor
    · intro j;apply checked_leaf c
      exact Honest.terminal_complete l base sk t p j
    · intro s j;apply checked_leaf c
      exact Honest.middle_complete l base sk t p s j
  have checkedSiblings : SideChecks c t := by
    intro j;apply checked_leaf c
    exact Honest.outer_complete l base sk t p j
  have every:=all_slots c t p checkedRows checkedSiblings rfl inside dest
  refine ⟨?_,real_routed h l past t p calls clear inside dest⟩
  intro k hk
  exact hh ▸ every k hk

/-- Both parts use the same oracle on every raw request. A clear accepted wire identifies
the genuine 60 lower nodes and the priced 54 registered disclosures, plus all four upper words. -/
theorem accepted_facts (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (hist : List UpperSecurity.Issued) (prior : I→SampleTape.Fields) (m : Message) (p : Wire.Decoded)
    (h : Hash) (hh : h=hybrid (Frames.seed sk) l u base)
    (up : UpperSecurity.Guarded h (UpperSecurity.lowTable u) hist
      (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (recorded : UpperSecurity.Recorded (UpperSecurity.signedTable h sk) hist)
    (word : ∀q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p),¬UpperSecurity.WordThreat h sk q)
    (lo : Clear h l prior (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (accepted : run h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)=some ()) :
    ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute prior t := by
  obtain ⟨t,found,root,rows,inside⟩:=UpperSecurity.accepted_forest u (LowerSecurity.plantRef (Frames.seed sk) l base)
    sk hist m p h hh up recorded word accepted
  obtain ⟨genuine,priced⟩:=actual_lower h l (UpperSecurity.plantRef (Frames.seed sk) u base) sk
    (hh.trans (hybrid_lower ..)) prior t p _ lo inside root
  exact ⟨t,found,rows,genuine,priced⟩

private noncomputable def runDecoded (m : Message) (pk : PublicKey) : Option Wire.Decoded→M (Option Unit)
  | none=>pure none
  | some p=>verifyDecoded m pk p

private theorem on_decoded (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Signature) (p : Wire.Decoded)
    (decoded : Wire.decodeNodes s=some p) : run h (verify m pk s)=run h (verifyDecoded m pk p) := by
  change run h (runDecoded m pk (Wire.decodeNodes s))=_
  exact congrArg (fun value=>run h (runDecoded m pk value)) decoded

attribute [local irreducible] UpperSecurity.Guarded Clear ActualRows ActualLower hybrid

theorem prior_replay (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (hist : List UpperSecurity.Issued) (prior : I→SampleTape.Fields) (h : Hash) (hh : h=hybrid (Frames.seed sk) l u base)
    (m m' : Message) (s s' : Wire.Signature) (p p' : Wire.Decoded)
    (dp : Wire.decodeNodes s=some p) (dp' : Wire.decodeNodes s'=some p') (old : run h (sign sk m')=some s')
    (i : Nat) (inPrefix : i≤p'.forest.toNat) (seen : UpperSecurity.msgQuery m p=_root_.Sparse2928.digestQ i p'.nonce m')
    (up : UpperSecurity.Guarded h (UpperSecurity.lowTable u) hist (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (recorded : UpperSecurity.Recorded (UpperSecurity.signedTable h sk) hist)
    (word : ∀q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p),¬UpperSecurity.WordThreat h sk q)
    (lo : Clear h l prior (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (accepted : run h (verify m (run h (PublicKeygen.keygen sk)) s)=some ()) : m=m' ∧ s=s' := by
  have parsed:=(on_decoded h m _ s p dp).symm.trans accepted
  obtain ⟨t,yes,rows,genuine,_⟩:=accepted_facts l u base sk hist prior m p h hh up recorded word lo parsed
  exact replay_from_facts h sk m m' s s' p p' dp dp' t i inPrefix seen old yes rows genuine
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.accepted_facts
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.prior_replay
