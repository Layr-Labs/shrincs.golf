import ShrincsGolfCandidate.Caps2833.Security.PledgedWinner

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecPlantedTransfer F5_2871.SecFinalTransfer
open Advance (Answer Answers Counter hmsgAccept)
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def prior (c:ResidualCache) (m:Message) (x:Answer) (a:Answers) (v:Good):Prop:=
 ∃k,(installRow m x c (installed (rowMemo m x c) a v)).1=some k ∧ (c (wire m x k)).isSome=true

private theorem first_entry (r:Answers) (k:Counter) (ok:first r=some k): Advance.First r k := by
   unfold first at ok
   let f:=fun i:Nat=>hmsgAccept (r (Fin.ofNat _ i))
   cases stop:F5_2871.Spec.findCtrAux f (2^25) 0 with
   | none=>change (F5_2871.Spec.findCtrAux f (2^25) 0).map _=some k at ok;rw [stop] at ok;contradiction
   | some j=>
     change (F5_2871.Spec.findCtrAux f (2^25) 0).map _=some k at ok
     rw [stop] at ok
     have eq:=Option.some.inj ok
     have found:=F5_2871.Selective.findCtrAux_spec' f _ _ _ stop
     have small:j<2^25:=by omega
     have kj:k.val=j:=by rw [←eq];exact Nat.mod_eq_of_lt small
     refine ⟨?_,?_⟩
     · rw [←eq];exact found.1
     · intro i lt
       have below:=found.2.2.2 i.val (Nat.zero_le _) (by omega)
       have fi:(Fin.ofNat (2^25) i.val:Counter)=i:=by exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
       simpa only [f,fi] using below

theorem prior_conflict (c:ResidualCache) (m:Message) (x:Answer) (a:Answers) (v:Good)
 (h:prior c m x a v): Advance.advance ⟨c⟩ m (x,a) := by
   obtain ⟨k,win,old⟩:=h
   let r:=installed (rowMemo m x c) a v
   have stop:=replayPrefix_stop (wire m x) hmsgAccept (fun i=>r (Fin.ofNat _ i)) (2^25) 0 c
   have found:F5_2871.Spec.findCtrAux (fun i=>hmsgAccept (r (Fin.ofNat _ i))) (2^25) 0=some k:=stop.symm.trans win
   have small:k<2^25:=by have z:=(F5_2871.Selective.findCtrAux_spec' _ _ _ _ found).2.2.1;omega
   let j:Counter:=⟨k,small⟩
   have fin:(Fin.ofNat (2^25) k:Counter)=j:=by exact Fin.ext (Nat.mod_eq_of_lt small)
   have fst:first r=some j:=by unfold first;rw [found];simp only [Option.map_some,fin]
   have same:=installed_first (rowMemo m x c) a v
   exact ⟨j,first_entry _ j (same.symm.trans fst),old⟩

private theorem constant_event {A:Type} (p:ProbComp A) (b:Prop) [Decidable b]:
 Pr[fun _=>b | p]=(if b then 1 else 0):=by by_cases h:b <;>simp [h]

/-- At the first signing of this message, the full adaptive prefix is fixed
already. The independent physical seed and donor-row sampling can only hit
a previously public winning address at the price of this message's escrow. -/
theorem first_bill (c:ResidualCache) (m:Message) (L:List Advance.Entry)
 (covers:∀ q z, Advance.Addresses m q→c q=some z→(q,hmsgAccept z)∈L):
 Pr[fun r:Advance.Row×Good=>prior c m r.1.1 r.1.2 r.2 |
      (do let s←Advance.draw;let v←$ᵗ Good;pure (s,v))]≤Advance.escrow L := by
   apply le_trans _ (Advance.sign_charge ⟨c⟩ m L covers)
   calc
    _≤Pr[fun r:Advance.Row×Good=>Advance.advance ⟨c⟩ m r.1 |
        (do let s←Advance.draw;let v←$ᵗ Good;pure (s,v))] := probEvent_mono (fun r _ h=>prior_conflict c m _ _ _ h)
    _=_:=by
       simp only [probEvent_bind_eq_expectedValue,probEvent_pure,constant_event,expectedValue_ite_one]

#print axioms first_bill
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
