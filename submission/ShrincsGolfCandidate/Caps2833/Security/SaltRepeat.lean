import ShrincsGolfCandidate.Caps2833.Security.SaltOpening

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Forest.Evaluation Signer
open F5_2871.Spec (findCtrAux)
open F5_2871.SecPlantedTransfer F5_2871.SecPlanting F5_2871.SecFinalTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Agreement is needed only on the visited prefix.  On total failure, the
prefix is the complete allocated row. -/
theorem select_prefix (p q:Nat→Bool) (k n:Nat)
 (same : ∀ i : Nat, k ≤ i → i < k+n → (∀ j, findCtrAux p n k = some j → i ≤ j) → q i = p i) :
 findCtrAux q n k = findCtrAux p n k := by
  induction n generalizing k with
  | zero=>rfl
  | succ n ih=>
    have start : ∀ j, findCtrAux p (n+1) k = some j → k ≤ j := by
      intro j hit;exact (F5_2871.Selective.findCtrAux_spec' p _ _ j hit).2.1
    have head:=same k le_rfl (by omega) start
    cases e:p k with
    | true=>simp only [findCtrAux,head,e,if_true]
    | false=>
      simp only [findCtrAux,head,e,Bool.false_eq_true,if_false]
      apply ih
      intro i hlo hhi live
      apply same i (by omega) (by omega)
      intro j stop
      apply live
      simpa only [findCtrAux,e,Bool.false_eq_true,if_false] using stop

open private ActiveIndex replayPrefix_cache from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
/-- A later table completion repeats every prior accepted or failed search
when it retains the SHA entries written by that search. -/
theorem repeat_stop (m:Message) (x:Advance.Answer) (a:Nat→Advance.Answer) (c:ResidualCache) (h:Hash)
  (consistent:∀q v,(replayPrefix (wire m x) Advance.hmsgAccept a (2^25) 0 c).2 q=some v→h q=v) :
  costop h m x=(replayPrefix (wire m x) Advance.hmsgAccept a (2^25) 0 c).1 := by
  have different (i j:Nat) (_ : 0 ≤ i) (hj : j < 0+2^25) (ne : i < j) : wire m x i≠wire m x j:=distinct _ _ _ _ (by omega) (by omega) (by omega)
  have facts:=replayPrefix_cache (wire m x) Advance.hmsgAccept a (2^25) 0 c different
  have atStop:=replayPrefix_stop (wire m x) Advance.hmsgAccept a (2^25) 0 c
  rw [atStop]
  change findCtrAux (fun i=>Advance.hmsgAccept (h (wire m x i))) (2^25) 0 = _
  apply select_prefix
  intro i lo hi end_
  apply congrArg Advance.hmsgAccept
  apply consistent _ _ (facts.1 i ⟨lo,hi,fun j e=>end_ j (atStop.symm ▸ e)⟩)

#print axioms select_prefix
#print axioms repeat_stop
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
