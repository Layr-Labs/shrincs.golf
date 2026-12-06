import ShrincsGolfCandidate.Caps2833.Security.PledgedWinner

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

def Keeps (c d:ResidualCache):Prop:=∀q y,c q=some y→d q=some y
theorem Keeps.trans {c d e:ResidualCache} (cd:Keeps c d) (de:Keeps d e):Keeps c e:=fun q y h=>de q y (cd q y h)
def install (m:Message) (x:Answer) (c:ResidualCache) (a:Answers) (v:Good):Option Nat×ResidualCache:=
 installRow m x c (installed (rowMemo m x c) a v)

theorem respects (m:Message) (x:Answer) (a:Answers) (v:Good) (c:ResidualCache)
 (i:Counter) (y:Answer) (hit:c (wire m x i.val)=some y): installed (rowMemo m x c) a v i=y:=by
  simp only [installed,overlay,rowMemo,hit,Option.getD_some]

open private ActiveIndex replayPrefix_cache from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
theorem keeps_before (m:Message) (x:Answer) (c:ResidualCache) (a:Answers) (v:Good):
 Keeps c (install m x c a v).2:=by
   let r:=installed (rowMemo m x c) a v
   let ans:=fun i:Nat=>r (Fin.ofNat (2^25) i)
   have result:=replayPrefix_cache (wire m x) hmsgAccept ans (2^25) 0 c
      (fun i j _ upper less=>distinct _ _ _ _ (by omega) (by omega) (by omega))
   intro q y old
   by_cases active:∃i, ActiveIndex (2^25) 0 (install m x c a v).1 i ∧ wire m x i=q
   · obtain ⟨i,hi,rfl⟩:=active
     have read:=result.1 i hi
     have lt:i<2^25:=by exact hi.2.1
     let j:Counter:=⟨i,lt⟩
     have eq:(Fin.ofNat (2^25) i:Counter)=j:=Fin.ext (Nat.mod_eq_of_lt lt)
     exact read.trans (congrArg some (show ans i=y by unfold ans;rw [eq];exact respects m x a v c j y old))
   · exact (result.2 q (fun i hi eq=>active ⟨i,hi,eq⟩)).trans old

open private ActiveIndex replayPrefix_cache from ShrincsGolfCandidate.F5_2871.SecPlantedTransfer in
/-- Additional raw SHA probes and independent signing rows cannot change the
returned HMSG counter of a previously signed message. This includes failed
searches at the full physical search limit. -/
theorem later (m:Message) (x:Answer) (c after:ResidualCache) (a a':Answers) (v v':Good)
 (stable:Keeps (install m x c a v).2 after):
 (install m x after a' v').1=(install m x c a v).1 := by
   let r:=installed (rowMemo m x c) a v
   let s:=installed (rowMemo m x after) a' v'
   let ans:=fun i:Nat=>r (Fin.ofNat (2^25) i)
   let laterAns:=fun i:Nat=>s (Fin.ofNat (2^25) i)
   have result:=replayPrefix_cache (wire m x) hmsgAccept ans (2^25) 0 c
      (fun i j _ upper less=>distinct _ _ _ _ (by omega) (by omega) (by omega))
   have first:=replayPrefix_stop (wire m x) hmsgAccept ans (2^25) 0 c
   have second:=replayPrefix_stop (wire m x) hmsgAccept laterAns (2^25) 0 after
   refine second.trans ((select_prefix (hmsgAccept ∘ ans) (hmsgAccept ∘ laterAns) 0 (2^25) ?_).trans first.symm)
   intro i lo hi end_
   have alive:ActiveIndex (2^25) 0 (install m x c a v).1 i:=⟨lo,hi,fun j fj=>end_ j (first.symm.trans fj)⟩
   have cached:=stable _ _ (result.1 i alive)
   let j:Counter:=⟨i,hi⟩
   have eq:(Fin.ofNat (2^25) i:Counter)=j:=Fin.ext (Nat.mod_eq_of_lt hi)
   apply congrArg hmsgAccept
   change s (Fin.ofNat (2^25) i)=ans i
   rw [eq];exact respects m x a' v' after j (ans i) cached

#print axioms keeps_before
#print axioms later
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
