import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointReply
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifier
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SparseAdvance PublicSign PublicVerify
set_option maxHeartbeats 220000
set_option maxRecDepth 6800

def InstalledPrefix (st : V3.SparseAdvance.State) (q : Query) : Prop :=
  ∃ m row,st.signed m=some row ∧ ∃ k : Counter,Active row k ∧ digestQuery m row k=q

theorem charged_where (hist : List SampleTape.Fields) (t : SampleTape.Fields) (x : BitVec 256)
    (eq : SampleTape.decode x=some t) (route : SampleTape.registeredRoute (asPast hist) t) :
    SampleTape.listed hist x :=
  ⟨t,eq,SampleTape.route_mono _ _ (fun i=>⟨⟨hist.get i,List.get_mem ..⟩,rfl⟩) t route⟩

private theorem row_stop {row : Row} {c : Nat} {t : SampleTape.Fields} (e : rowResult row=some (c,t)) :
    stop row=some c := by
  unfold rowResult at e
  obtain ⟨i,hi,hit⟩:=Option.bind_eq_some_iff.mp e
  obtain ⟨_,_,pair⟩:=Option.map_eq_some_iff.mp hit
  exact hi.trans (congrArg some (congrArg Prod.fst pair))

theorem prior_or_fresh (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (st : V3.SparseAdvance.State) (coh : V3.SparseAdvance.Coherent st)
    (h : Hash) (hh : h=hybrid (Frames.seed sk) l u (V3.SparseSignedCache.signedHash base sk st))
    (log : List (Message × Wire.Signature)) (hist : List SampleTape.Fields)
    (issued : ∀ m row,st.signed m=some row→∃ s,(m,s)∈log ∧ run h (sign sk m)=some s)
    (m : Message) (s : Wire.Signature) (p : Wire.Decoded) (parsed : Wire.decodeNodes s=some p)
    (facts : ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute (asPast hist) t) :
    (m,s)∈log ∨ (¬InstalledPrefix st (UpperSecurity.msgQuery m p) ∧ SampleTape.listed hist (h (UpperSecurity.msgQuery m p))) := by
  classical
  by_cases existsOld:InstalledPrefix st (UpperSecurity.msgQuery m p)
  · left
    obtain ⟨old,r,entry,i,inside,eq⟩:=existsOld
    obtain ⟨oldS,mem,signed⟩:=issued old r entry
    obtain ⟨oldP,t,dp,nonce,found,_⟩:=UpperSecurity.returned_signature h sk old oldS signed
    obtain ⟨salt,choice⟩:=hybrid_row l u base sk st coh old r entry
    rw [←hh] at salt choice
    have good : selected h sk old=some (oldP.forest.toNat,t):=by
      unfold selected;rw [←nonce];exact found
    have stopAt:=row_stop (choice.symm.trans good)
    have addr : UpperSecurity.msgQuery m p=_root_.Sparse2928.digestQ i.val oldP.nonce old := by
      rw [←eq,nonce,salt]
      unfold digestQuery wireDigest;rw [pack_loNode]
    obtain ⟨rfl,rfl⟩:=facts_replay h sk m old s oldS p oldP parsed dp i.val (inside _ stopAt) addr signed _ facts
    exact mem
  · right
    obtain ⟨t,seen,_,_,registered⟩:=facts
    exact ⟨existsOld,charged_where hist t _ seen registered⟩

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.prior_or_fresh
