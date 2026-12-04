import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSigner
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 260000
set_option maxRecDepth 6300

noncomputable def reply (hist : Histories) (seen : Record Site) (row : V3.SparseAdvance.Row) :=
  openSigned hist seen (_root_.Sparse2928.nonceOf row.1) (rowResult row)

theorem reply_fixed (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey) (m : Message)
    (st : V3.SparseAdvance.State) (coh : V3.SparseAdvance.Coherent st)
    (row : V3.SparseAdvance.Row) (entry : st.signed m=some row) (old : Histories)
    (seen : Record Site) (valid : Sound (jointLow l u) seen) (sync : Synchronized (asPast old.1) old.2 seen)
    (bad : Bool) :
    let raw:=V3.SparseSignedCache.signedHash base sk st
    let k:=Frames.seed sk
    let h:=hybrid k l u raw
    let g:=jointLow l u
    let hs:=newHistories h sk old (rowResult row)
    let out:=stored g (asPast hs.1) hs.2
    (simulateQ (fixedMonitor g (seedResidual k l u raw)) (reply old seen row)).run (seen,bad)=
      pure ((run h (sign sk m),hs,out),out,bad) := by
  intro raw k h g hs out
  have exactSign:=sign_from_search h sk m
  obtain ⟨r,t⟩:=hybrid_row l u base sk st coh m row entry
  change UpperSecurity.salt h sk m=_ at r
  change selected h sk m=_ at t
  rw [r,t] at exactSign
  rw [exactSign]
  exact openSigned_fixed l u raw sk old seen valid sync _ _ bad

def issuedPublicKey (r : Record Site) : PublicKey :=
  ((r (.inr (UpperSecurity.nodePos 3 0 0 (htH 3)))).getD 0).extractLsb' 0 128

theorem key_from_record (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (hist : Histories) :
    issuedPublicKey (stored (jointLow l u) (asPast hist.1) hist.2)=
      run (hybrid (Frames.seed sk) l u base) (PublicKeygen.keygen sk) := by
  rw [physical_pk]
  have vis : UpperSecurity.Visible hist.2 (UpperSecurity.nodePos 3 0 0 (htH 3)) := by
    rw [UpperSecurity.nodePos_small _ _ _ _ (by decide) (by decide),UpperSecurity.merkle_visible]
    exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  let top:=UpperSecurity.nodePos 3 0 0 (htH 3)
  have got:=stored_at (jointLow l u) (asPast hist.1) hist.2 (.inr top) vis
  unfold issuedPublicKey; rw [got,Option.getD_some];rfl

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.reply_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.key_from_record
