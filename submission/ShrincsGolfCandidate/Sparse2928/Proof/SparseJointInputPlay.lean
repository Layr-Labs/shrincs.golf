import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputAccounting
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignInvoice
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
set_option maxHeartbeats 360000
set_option maxRecDepth 9500

def InputMove (g:Table Site)(hi:HighTable Site)(h:Hash):Prop:=
  ∀ (q:Play.Domain)(s:Running)(d:SparseAdvance.State),Informed g s→
    ∀z∈support (priced g h (move hi q s) d),GoodStep g s z

theorem input_play_of {α:Type}(g:Table Site)(hi:HighTable Site)(h:Hash)(bound:InputMove g hi h)
    (p:OracleComp Play α)(s:Running)(d:SparseAdvance.State)(know:Informed g s)(z:_)
    (ran:z∈support (priced g h (play hi p s) d)):GoodStep g s z:=by
  induction p using OracleComp.inductionOn generalizing s d z with
  | pure x=>
    simp only [play,construct_pure,priced_pure,mem_support_pure_iff] at ran
    rw [ran]
    exact ⟨fun _=>know,by simp [invoice]⟩
  | query_bind q k ih=>
    rw [play,construct_query_bind,priced_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨⟨⟨v,next⟩,state⟩,w⟩,step,after⟩:=ran
    rw [support_map] at after
    obtain ⟨out,rest,rfl⟩:=after
    have first:=bound q s d know _ step
    rcases v with _|y
    · change out∈support (priced g h (pure (none,next)) state) at rest
      rw [priced_pure,mem_support_pure_iff] at rest
      rw [rest]
      refine ⟨(by intro impossible;cases impossible),?_⟩
      simpa only [invoice,Nat.zero_add] using first.2
    · change out∈support (priced g h (play hi (k y) next) state) at rest
      have later:=ih y next state (first.1 rfl) out rest
      refine ⟨later.1,?_⟩
      have add:invoice (out.1,out.2+w)=(w:ENNReal)*unitRisk+invoice out:=invoice_add out w
      change totalFee s.credit+invoice (out.1,out.2+w)≤totalFee out.1.1.2.credit
      rw [add,←add_assoc]
      exact (add_le_add first.2 (le_refl (invoice out))).trans later.2

theorem input_game_of (g:Table Site)(hi:HighTable Site)(h:Hash)(bound:InputMove g hi h)
    (a:Adversary Images.sizes)(Q:Nat)(z:_)
    (ran:z∈support (priced g h (jointGame a hi Q) SparseAdvance.initial)):
    invoice z ≤ totalFee z.1.1.2.credit:=by
  rw [jointGame,priced_bind,mem_support_bind_iff] at ran
  obtain ⟨pre,begins,rest⟩:=ran
  change pre∈support (billed g (clip h (eraseTape (inBlind startDisclosure) SparseAdvance.initial))) at begins
  rw [start_invoice,mem_support_pure_iff] at begins
  subst pre
  rw [support_map] at rest
  obtain ⟨out,tail,rfl⟩:=rest
  let seen:=stored g (asPast []) []
  let s:Running:=⟨⟨seen,∅⟩,([],[]),⟨Q-364031,[]⟩,[]⟩
  have know:Informed g s:=⟨stored_sync g (asPast []) [],scope_sound g _⟩
  have final:=(input_play_of g hi h bound (proposal a (issuedPublicKey seen)) s SparseAdvance.initial know out tail).2
  change invoice (out.1,out.2+0)≤totalFee out.1.1.2.credit
  have empty:totalFee s.credit=0:=rfl
  rw [empty,zero_add] at final
  exact final
end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.input_game_of
