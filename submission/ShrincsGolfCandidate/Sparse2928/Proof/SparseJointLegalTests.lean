import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignOnly
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointErase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointClip
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore V3.SparseBlindGame
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
theorem erased_signOnly {α:Type}(p:OracleComp (Blind Site) α)(ok:SignOnly p)(c:Credit)(d:SparseAdvance.State):
    SignOnly (eraseTape (signingReads p c) d):=by
  induction p using OracleComp.inductionOn generalizing c d with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [signingReads,construct_query_bind]
    cases eq:underlying q with
    | none=>
      simp only [eq,eraseTape,construct_query_bind]
      exact ⟨ok.1,fun y=>ih y (ok.2 y) c d⟩
    | some addr=>
      by_cases empty:c.left=0
      · simp only [eq,empty,if_true,eraseTape,construct_pure,SignOnly,construct_pure]
      · simp only [eq,empty,if_false,eraseTape,construct_query_bind]
        exact ⟨ok.1,fun y=>ih y (ok.2 y) (spend addr c) d⟩

theorem erased_inBlind_signOnly {α:Type}(p:OracleComp (Blind Site) α)(ok:SignOnly p)(d:SparseAdvance.State):
    SignOnly (eraseTape (inBlind p) d):=by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>
    simp only [inBlind,simulateQ_bind,simulateQ_spec_query,eraseTape,construct_query_bind]
    exact ⟨ok.1,fun y=>ih y (ok.2 y)⟩

theorem sign_legal (old:Histories)(seen:Record Site)(row:SparseAdvance.Row)(c:Credit)(d:SparseAdvance.State):
    SignOnly (eraseTape (signingReads (reply old seen row) c) d):=
  erased_signOnly _ (reply_signOnly ..) c d
theorem start_legal (d:SparseAdvance.State):SignOnly (eraseTape (inBlind startDisclosure) d):=
  erased_inBlind_signOnly _ start_signOnly d

def Untargeted {α:Type}(p:OracleComp (Blind Site) α):Prop:=
  OracleComp.construct (fun _=>True) (fun q _ rec=>(∀t:Targeted,q≠.inr t) ∧ ∀v,rec v) p

theorem SignOnly.untargeted {α:Type}{p:OracleComp (Blind Site) α}(ok:SignOnly p):Untargeted p:=by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>
    refine ⟨?_,fun y=>ih y (ok.2 y)⟩
    rintro t rfl
    exact ok.1

theorem signOnly_zero {α:Type}(g:Table Site)(normal:Hash)(p:OracleComp (Blind Site) α)
    (ok:SignOnly p)(z:α×Nat)(mem:z∈support (billed g (clip normal p))):z.2=0:=by
  induction p using OracleComp.inductionOn with
  | pure x=>
    simp only [clip_pure,billed_pure,mem_support_pure_iff] at mem
    rw [mem]
  | query_bind q k ih=>
    rw [clip_bind,clip_query] at mem
    rcases q with ((w|d|t)|⟨q,t⟩)
    · cases w with
      | inl n=>exact False.elim ok.1
      | inr q=>
        change z∈support (billed g (pure (normal q) >>= _)) at mem
        rw [pure_bind] at mem
        exact ih _ (ok.2 _) mem
    · change z∈support (billed g (clip normal (k (g d)))) at mem
      exact ih _ (ok.2 _) mem
    · exact False.elim ok.1
    · exact False.elim ok.1

theorem sign_zero (g:Table Site)(normal:Hash)(old:Histories)(seen:Record Site)(row:SparseAdvance.Row)
    (c:Credit)(d:SparseAdvance.State)(z:_)(mem:z∈support (billed g (clip normal (eraseTape (signingReads (reply old seen row) c) d)))):
    z.2=0:=signOnly_zero g normal _ (sign_legal ..) z mem

theorem start_zero (g:Table Site)(normal:Hash)(d:SparseAdvance.State)(z:_)
    (mem:z∈support (billed g (clip normal (eraseTape (inBlind startDisclosure) d)))):
    z.2=0:=signOnly_zero g normal _ (start_legal ..) z mem
end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.sign_zero
