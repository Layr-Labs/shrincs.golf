import ShrincsGolfCandidate.Caps2833.Security.SaltPrice
import ShrincsGolfCandidate.F5_2871.SaltTape
import ShrincsGolfCandidate.Caps2833.Signer.ForestEval

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.Spec (findCtrAux)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
abbrev Pick := Option (Nat×Nat×Decoded)

def selected {A:Type} (t:Nat→Option A) (salt:Nat→Nat) (pos:Option Nat) : Option (Nat×Nat×A) :=
  pos.bind (fun i=>(t i).map (fun d=>(salt i,i+1,d)))

theorem select_eq {A:Type} (t:Nat→Option A) (s:Nat→Nat) (k n:Nat) :
  FirstHit.first t s k n=selected t s (findCtrAux (fun i=>(t i).isSome) n k) := by
  induction n generalizing k with
  | zero=>rfl
  | succ n ih=>
     cases pick:t k with
     | none=>simp only [FirstHit.first,pick,findCtrAux,Option.isSome_none,Bool.false_eq_true,if_false,ih]
     | some d=>simp only [FirstHit.first,pick,findCtrAux,Option.isSome_some,if_true,selected,Option.bind_some,Option.map_some]

theorem seek_direct (h:Hash) (msg:Message) (salt k n:Nat) :
  seekSalt (m:=Id) h msg salt k n=selected (FirstHit.trial h msg salt) (fun j=>salt^^^j)
    (findCtrAux (fun i=>(FirstHit.trial h msg salt i).isSome) n k) :=
  (FirstHit.faithful h msg salt k n).trans (select_eq (FirstHit.trial h msg salt) (fun j=>salt^^^j) k n)

#print axioms seek_direct
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.Spec (findCtrAux)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Forest.Evaluation Signer

theorem seek_ordered (h:Hash) (msg:Message) (salt k n:Nat) :
  evalWithAnswerFn h (seekSalt ask msg salt k n) = selected (FirstHit.trial h msg salt) (fun j=>salt^^^j)
    (findCtrAux (fun i=>(FirstHit.trial h msg salt i).isSome) n k) :=
  (eval_seek h msg salt k n).trans (seek_direct h msg salt k n)

#print axioms seek_ordered
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end
