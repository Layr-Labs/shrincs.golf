import ShrincsGolfCandidate.Caps2833.Security.SmallBudget
import ShrincsGolfCandidate.Caps2833.Security.Ledger

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog SharedCoins F5_2871.SecTransfer
open F5_2871.SecPlanting F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private def outcome (E:Finset Query) (sk:SecretKey) (plan:Plan) (f:E→BitVec 256):Bool×Nat:=
 let h:=F5_2871.SecTransfer.extend E ∅ f
 trial h (GameLog.entries h (policy h verifier)) sk plan 0

private def done (Q:Nat) (u:Bool×Nat):Prop:=u.1=true ∧ u.2≤Q

private theorem by_key (E:Finset Query) (all:structuredQueries⊆E) (sk:SecretKey) (plan:Plan) (Q:Nat):
 Pr[fun f=>done Q (outcome E sk plan f) | $ᵗ (E→BitVec 256)] ≤
 Pr[fun f=>done Q (outcome E sk (cleanPlan plan) f) | $ᵗ (E→BitVec 256)]+FAILURE:=by
 let μ:=($ᵗ (E→BitVec 256))
 let bad:=fun f:E→BitVec 256=>∃m,Logical.sign (F5_2871.SecTransfer.extend E ∅ f) sk m=none
 let ok:=fun f=>done Q (outcome E sk (cleanPlan plan) f)
 apply (probEvent_mono (q:=fun f=>ok f ∨ bad f) _).trans
 · exact (probEvent_or_le μ _ _).trans (add_le_add le_rfl (actual_failure E all sk))
 · intro f _ win
   by_cases fail:bad f
   · exact Or.inr fail
   · left;unfold ok outcome
     rw [actual_trial _ _ (fun m eq=>fail ⟨m,eq⟩)];exact win

open private tableDraw tableSampler from ShrincsGolfCandidate.F5_2871.SecTransfer in
private def physical (E:Finset Query) (plan:Plan):ProbComp (Bool×Nat):=do
 let f←tableDraw E;let sk←$ᵗ SecretKey;pure (outcome E sk plan f)

open private tableDraw tableSampler from ShrincsGolfCandidate.F5_2871.SecTransfer in
private theorem exchange (E:Finset Query) (plan:Plan) (Q:Nat):
 Pr[done Q | physical E plan] = expectedValue ($ᵗ SecretKey)
   (fun sk=>Pr[fun f=>done Q (outcome E sk plan f) | $ᵗ (E→BitVec 256)]) :=by
 unfold physical
 rw [←probEvent_evalSPMF,evalSPMF_bind_bind_swap,probEvent_evalSPMF,probEvent_bind_eq_expectedValue]
 apply congrArg (expectedValue _);funext sk
 rw [←map_eq_pure_bind,probEvent_map]
 rfl

open private expectedValue_add expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger in
theorem per_plan (E:Finset Query) (all:structuredQueries⊆E) (plan:Plan) (Q:Nat):
 Pr[done Q | physical E plan] ≤ Pr[done Q | physical E (cleanPlan plan)]+FAILURE:=by
 rw [exchange,exchange]
 refine (expectedValue_mono _ (fun sk=>by_key E all sk plan Q)).trans_eq ?_
 rw [expectedValue_add,expectedValue_const]

#print axioms per_plan
end
end ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
