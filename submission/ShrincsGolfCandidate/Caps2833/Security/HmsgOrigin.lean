import ShrincsGolfCandidate.Caps2833.Security.JournalSaltState
import ShrincsGolfCandidate.Caps2833.Security.ReplayDonor

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
open CacheWalk AdaptiveBalance SaltAccount
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

open private ActiveIndex replayPrefix_cache from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
theorem accepted_install (m:Message)(x:Advance.Answer)(c:ResidualCache)(a:Advance.Answers)(v:Good)(q:Query)(y:Advance.Answer)
 (hit:(install m x c a v).2 q=some y)(ok:Advance.hmsgAccept y=true):
 c q=some y ∨ ∃j,(install m x c a v).1=some j ∧ wire m x j=q ∧ y=v.val:=by
 cases prior:c q with
 | some b=>
    have cached:=keeps_before m x c a v q b prior
    exact Or.inl (congrArg some (Option.some.inj (cached.symm.trans hit)))
 | none=>
    right
    let row:=installed (rowMemo m x c) a v
    let ans:=fun i:Nat=>row (Fin.ofNat (2^25) i)
    let stop:=(install m x c a v).1
    have read:=replayPrefix_cache (wire m x) Advance.hmsgAccept ans (2^25) 0 c
      (fun i j _ upper less=>distinct _ _ _ _ (by omega) (by omega) (by omega))
    have search:F5_2871.Spec.findCtrAux (fun i=>Advance.hmsgAccept (ans i)) (2^25) 0=stop:=
      (replayPrefix_stop (wire m x) Advance.hmsgAccept ans (2^25) 0 c).symm
    have someVisit:∃i, ActiveIndex (2^25) 0 stop i ∧ wire m x i=q:=by
      by_contra denial
      have stable: (install m x c a v).2 q=c q:=read.2 q (fun i hi eq=>denial ⟨i,hi,eq⟩)
      rw [stable,prior] at hit;contradiction
    obtain ⟨i,active,addr⟩:=someVisit
    have real: ans i=y:=Option.some.inj ((read.1 i active).symm.trans (addr ▸ hit))
    have passed:Advance.hmsgAccept (ans i)=true:=real ▸ ok
    cases atStop:stop with
    | none=>
       have bad:=F5_2871.Selective.findCtrAux_none' _ _ _ (search.trans atStop) i active.1 active.2.1
       rw [passed] at bad;contradiction
    | some j=>
       have first:=F5_2871.Selective.findCtrAux_spec' _ _ _ _ (search.trans atStop)
       have le:=active.2.2 j atStop
       have same:i=j:=by
         by_contra unequal
         have fail:=first.2.2.2 i active.1 (by omega)
         rw [passed] at fail;contradiction
       subst j
       refine ⟨i,atStop,addr,?_⟩
       have trueValue:=billed_winner m x c a v i atStop (addr ▸ prior)
       exact Option.some.inj (hit.symm.trans (addr ▸ trueValue))

/-- An accepted raw oracle value introduced by a private signing action is
exactly its unique winner, seeded by the preallocated accepted reservoir cell. -/
theorem accepted_row (E:Finset Query)(s:SaltAccount.State)(m:Message)
 (o:Transition (Advance.Answer×Option Nat) SaltAccount.State)(ho:o∈support (SaltAccount.step E (.inr m) s))
 (q:Query)(y:Advance.Answer)(present:o.state.cache q=some y)(accept:Advance.hmsgAccept y=true):
 s.cache q=some y ∨ ∃i,o.result.2=some i ∧ wire m o.result.1 i=q:=by
 cases h:s.seeds m <;>simp only [SaltAccount.step,h,support_map] at ho <;>obtain ⟨⟨⟨x,a⟩,v⟩,_,rfl⟩:=ho <;>
  rcases accepted_install m x s.cache a v q y present accept with old|⟨i,j,addr,_⟩
 all_goals first|exact Or.inl old|exact Or.inr ⟨i,j,addr⟩

theorem raw_origin (E:Finset Query)(s:SaltAccount.State)(r:Query)(o:Transition Advance.Answer SaltAccount.State)
 (ho:o∈support (SaltAccount.step E (.inl r) s))(q:Query)(y:Advance.Answer)(present:o.state.cache q=some y):
 s.cache q=some y ∨ (r=q ∧ r∈E ∧ s.cache r=none ∧ o.result=y):=by
 by_cases inc:r∈E
 · cases h:s.cache r with
   | some a=>simp [SaltAccount.step,inc,h] at ho;subst o;exact Or.inl present
   | none=>
      simp only [SaltAccount.step,if_pos inc,h,support_map] at ho
      obtain ⟨a,_,rfl⟩:=ho
      by_cases eq:r=q
      · subst q;exact Or.inr ⟨rfl,inc,rfl,Option.some.inj ((QueryCache.cacheQuery_self s.cache r a).symm.trans present)⟩
      · exact Or.inl ((QueryCache.cacheQuery_of_ne s.cache a (Ne.symm eq)).symm.trans present)
 · simp [SaltAccount.step,inc] at ho;subst o;exact Or.inl present
#print axioms accepted_install
#print axioms accepted_row
#print axioms raw_origin
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
