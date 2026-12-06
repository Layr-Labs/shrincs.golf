import ShrincsGolfCandidate.Caps2833.Security.GameWin
import ShrincsGolfCandidate.Caps2833.Images

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.GameLog
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

structure Record where
  oracle : Hash
  sk : SecretKey
  forgery : Forgery sizes
  log : SigningLog sizes

def record (h:Hash) (bill:Bills) (a:Adversary sizes) (sk:SecretKey) (u:Nat) :
    ProbComp (Option Record×Nat) := do
  let pk:=Logical.keygen h sk
  let ((final,log),n) ← ((simulateQ (handlers h bill sk) (a pk)).run).run (u+bill .keygen sk)
  match final with
  | none=>return (none,n)
  | some f=>
    let ok:=decide log.WithinLifetime && (Logical.verify h pk f.message f.signature && decide (¬log.Contains f.message f.signature))
    return (if ok then some ⟨h,sk,f,log⟩ else none,n+bill .verify (f.message,pk,f.signature))

def won (z:Option Record×Nat) := (z.1.isSome,z.2)

private theorem end_flag (a b c:Bool) (x:Record) :
    (a && ((if b then some () else none).isSome && c)) =
    (if a && (b && c) then some x else none).isSome := by
   cases a <;> cases b <;> cases c <;> rfl

theorem record_exact (h:Hash) (bill:Bills) (a:Adversary sizes) (sk:SecretKey) (u:Nat) :
    (specGameWithKey h (entries h bill) a sk).run u=won <$> record h bill a sk u := by
   simp only [specGameWithKey,StateT.run_bind,entry_run,entries,pure_bind,record,map_bind]
   apply bind_congr
   rintro ⟨⟨(_|f),log⟩,n⟩
   · rfl
   · simp only [StateT.run_bind,entry_run,entries,pure_bind,StateT.run_pure,map_pure,won]
     exact congrArg (fun z=>pure (z,n+bill .verify (f.message,Logical.keygen h sk,f.signature))) (end_flag _ _ _ _)

open private tableDraw from ShrincsGolfCandidate.F5_2871.SecTransfer in
def observed (bill:Hash→Bills) (a:Adversary sizes) (extra:Finset Query) : ProbComp (Option Record×Nat) :=
   let D:=footprint (count (submission.game a) 0)∪extra
   tableDraw D >>= fun g=>do
     let h:=extend D ∅ g
     let sk←$ᵗ SecretKey
     record h (bill h) a sk 0

theorem ideal_exact (bill:Hash→Bills) (a:Adversary sizes) (extra:Finset Query) :
    idealExperiment submission (fun h=>entries h (bill h)) a extra=won <$> observed bill a extra := by
   simp only [idealExperiment,observed,map_bind,specGame_run_key]
   set_option maxRecDepth 8192 in
   apply bind_congr; intro g
   apply bind_congr; intro sk
   exact record_exact _ _ _ _ _

/-- All private coins, cache hits, failed and successful signing requests, and
the original random key are retained. The final observable includes the actual
message/signature pair and the complete signing log on that very run. -/
theorem physical_dominated (bill:Hash→Bills)
    (refines:∀h,EntryRefines h submission (entries h (bill h)))
    (a:Adversary sizes) (extra:Finset Query) (Q:Nat) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
    Pr[fun z=>z.1.isSome=true ∧ z.2≤Q | observed bill a extra] := by
   have e:=idealExperiment_dom submission (fun h=>entries h (bill h)) refines a extra Q
   rw [ideal_exact,probEvent_map] at e
   exact e

#print axioms record_exact
#print axioms physical_dominated
end
end ShrincsGolfCandidate.Caps2833.Security.GameLog
