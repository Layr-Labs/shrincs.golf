import ShrincsGolfCandidate.Caps2833.Security.SharedReplay
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLimit

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

open private tableDraw from ShrincsGolfCandidate.F5_2871.SecTransfer in
def publicExperiment (a:Adversary sizes) (D:Finset Query) (e:Hash→Entries sizes) : ProbComp (Bool×Nat) := do
   let plan←sample a
   let t←tableDraw D
   let sk←$ᵗ SecretKey
   let h:=extend D ∅ t
   pure (trial h (e h) sk plan 0)

open private tableDraw from ShrincsGolfCandidate.F5_2871.SecTransfer in
theorem experiment_eq (a:Adversary sizes) (D:Finset Query) (covers:footprint (count (submission.game a) 0)⊆D)
 (e:Hash→Entries sizes) :
  𝒮[idealExperiment submission e a D]=𝒮[publicExperiment a D e] := by
   unfold idealExperiment publicExperiment
   rw [Finset.union_eq_right.mpr covers]
   calc
    _ = 𝒮[do let t←tableDraw D;let sk←$ᵗ SecretKey;let plan←sample a
              let h:=extend D ∅ t;pure (trial h (e h) sk plan 0)] := by
        apply evalSPMF_bind_congr' _;intro t
        dsimp only
        rw [specGame_run_key]
        apply evalSPMF_bind_congr' _;intro sk
        simpa only [map_eq_pure_bind] using key_replay (extend D ∅ t) (e (extend D ∅ t)) a sk 0
    _ = 𝒮[do let t←tableDraw D;let plan←sample a;let sk←$ᵗ SecretKey
              let h:=extend D ∅ t;pure (trial h (e h) sk plan 0)] := by
        apply evalSPMF_bind_congr' _;intro t
        rw [evalSPMF_bind_bind_swap]
    _ = _ := by rw [evalSPMF_bind_bind_swap]

/-- The measured physical win is dominated by a deterministic public adversary
plan sampled independently of **all** real and subsequently planted labels.
The remaining probability concerns only such public deterministic strategies. -/
theorem counted_shared (cert:LabelSession.Runs) (a:Adversary sizes) (Q:Nat) :
 Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
 Pr[fun z=>z.1=true ∧ z.2≤Q | publicExperiment a (LabelSession.domain a)
     (fun h=>entries h (LabelSession.policy h LabelSession.verifier))] := by
   have e:=idealExperiment_dom submission _ (LabelSession.entries_real cert) a (LabelSession.domain a) Q
   apply e.trans_eq
   have same:=experiment_eq a (LabelSession.domain a) (LabelSession.domain_spec a).1
      (fun h=>entries h (LabelSession.policy h LabelSession.verifier))
   simpa only [probEvent_evalSPMF] using congrArg (fun μ=>Pr[fun z=>z.1=true ∧ z.2≤Q | μ]) same

#print axioms experiment_eq
#print axioms counted_shared
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
