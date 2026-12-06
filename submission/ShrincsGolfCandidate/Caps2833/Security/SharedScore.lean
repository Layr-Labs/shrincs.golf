import ShrincsGolfCandidate.Caps2833.Security.SharedPlay
import ShrincsGolfCandidate.Caps2833.Security.CappedEvent

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def publicCode (plan:Plan) : Prepared Bool:=fun z=>publicPlay (staged verifier z.1 z.2) plan

def eventCode (plan:Plan) (Q:Nat) := QueryLimit.capped (publicCode plan) Q

private theorem billed_win (h:Hash) (p:OracleComp HashSpec Bool) (Q:Nat) :
 win Q (billed h p 0) = QueryLimit.answer (if calls h p≤Q then some (evalWithAnswerFn h p) else none) := by
   by_cases good:calls h p≤Q
   · cases ok:evalWithAnswerFn h p <;>simp [win,billed,QueryLimit.answer,ok,good]
   · simp [win,billed,QueryLimit.answer,good]

attribute [local irreducible] publicPlay PacketHybrid.extend JointCells.raw PacketWords.familyOf
theorem score_point (D:Finset Query) (inc:∀k x,loc k x∈D) (sk:SecretKey) (t:D→Digest)
   (plan:Plan) (Q:Nat) :
  let h:=PacketHybrid.extend D t
  let z:=(readSeeds D inc (Salt.halves sk) t,readFamily D inc (Salt.halves sk) t)
  win Q (trial h (GameLog.entries h (policy h verifier)) sk plan 0)=
   QueryLimit.answer (evalWithAnswerFn h (eventCode plan Q z)) := by
   let h:=PacketHybrid.extend D t
   have seeds:readSeeds D inc (Salt.halves sk) t=Labelled.realSeeds h sk:=
     funext (fun m=>(physical_replay D inc sk t m).1)
   have labels:=(physical_replay D inc sk t (0:Message)).2
   have eq:=plan_billed h sk _ _ (real_code h sk verifier (verified h)) plan 0
   dsimp only
   rw [←eq];unfold eventCode QueryLimit.capped publicCode;rw [seeds,labels,QueryLimit.stop_eval]
   exact billed_win h _ Q
#print axioms score_point
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
