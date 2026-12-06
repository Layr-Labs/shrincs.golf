import ShrincsGolfCandidate.Caps2833.Security.PledgedOnline
import ShrincsGolfCandidate.Caps2833.Security.SaltRepeat

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecPlantedTransfer F5_2871.SecFinalTransfer
open Advance (Answer Answers Counter hmsgAccept)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section



open private replayPrefix_cache ActiveIndex from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
private theorem install_winner (m:Message) (x:Answer) (c:ResidualCache) (r:Answers) (k:Nat)
 (out:(installRow m x c r).1=some k):
 (installRow m x c r).2 (wire m x k)=some (r (Fin.ofNat _ k)) := by
   have all:=replayPrefix_cache (wire m x) hmsgAccept (fun i=>r (Fin.ofNat _ i)) (2^25) 0 c
      (fun i j _ upper less=>distinct _ _ _ _ (by omega) (by omega) (by omega))
   have stop:=replayPrefix_stop (wire m x) hmsgAccept (fun i=>r (Fin.ofNat _ i)) (2^25) 0 c
   have got:=F5_2871.Selective.findCtrAux_spec' _ _ _ _ (stop.symm.trans out)
   apply all.1
   change 0≤k ∧ k<0+2^25 ∧ ∀n,(installRow m x c r).1=some n→k≤n
   exact ⟨Nat.zero_le _,got.2.2.1,fun j fj=>le_of_eq (Option.some.inj (out.symm.trans fj))⟩

theorem billed_winner (m:Message) (x:Answer) (c:ResidualCache) (a:Answers) (v:Good) (k:Nat)
 (out:(installRow m x c (installed (rowMemo m x c) a v)).1=some k) (fresh:c (wire m x k)=none):
  (installRow m x c (installed (rowMemo m x c) a v)).2 (wire m x k)=some v.val := by
   let r:=installed (rowMemo m x c) a v
   have found:=replayPrefix_stop (wire m x) hmsgAccept (fun i=>r (Fin.ofNat _ i)) (2^25) 0 c
   have found':F5_2871.Spec.findCtrAux (fun i=>hmsgAccept (r (Fin.ofNat _ i))) (2^25) 0=some k := found.symm.trans out
   have lt:k<2^25:=by have z:=(F5_2871.Selective.findCtrAux_spec' _ _ _ _ found').2.2.1;omega
   let j:Counter:=⟨k,lt⟩
   have fin:(Fin.ofNat (2^25) k:Counter)=j:=by apply Fin.ext;exact Nat.mod_eq_of_lt lt
   have fst:first r=some j:=by unfold first;rw [found'];simp only [Option.map_some,fin]
   have output:r j=v.val:=installed_good (rowMemo m x c) a v j fst (by unfold rowMemo;exact fresh)
   have cache:= install_winner m x c r k out
   rw [fin,output] at cache;exact cache
#print axioms billed_winner
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
