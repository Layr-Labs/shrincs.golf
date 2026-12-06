import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.GameObserved

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev CounterState:=SigningLog sizes × Nat
abbrev CountedSig:=Message→Option (Bytes 2833) × Nat

def reply (h:Hash) (sign:CountedSig) : Reply CounterState
 | .inl q,(log,n)=>(h q,log,n+1)
 | .inr m,(log,n)=>let (v,c):=sign m;(v,log++[⟨m,v⟩],n+c)

open private specHandlers from ShrincsGolfCandidate.F5_2871.SecTransfer in
abbrev original (h:Hash) (e:Entries sizes) (sk:SecretKey) := specHandlers h e sk

open private logging_run from ShrincsGolfCandidate.F5_2871.SecTransfer in
private theorem handle_sign (h:Hash) (e:Entries sizes) (sk:SecretKey) (m:Message) (n:Nat) :
  (((original h e sk (.inr m)).run).run n)=pure (((e .sign (sk,m)).1,([⟨m,(e .sign (sk,m)).1⟩]:SigningLog sizes)),n+(e .sign (sk,m)).2) := by
   change (((QueryImpl.withLogging (spec:=SigningSpec sizes) (fun m=>entry e .sign (sk,m)) m).run).run n)=_
   rw [logging_run,StateT.run_map,entry_run,map_pure]

private theorem handle_world (h:Hash) (e:Entries sizes) (sk:SecretKey) (w:World.Domain) (n:Nat) :
  (((original h e sk (.inl w)).run).run n)=(fun x=>((x,([]:SigningLog sizes)),n+hashCost w)) <$> fixed h w := by
    change ((fun a=>(a,([]:SigningLog sizes))) <$> fixedRun h (liftM (World.query w) : OracleComp World _)).run n=_
    rw [StateT.run_map]
    have eq: (fixedRun h (liftM (World.query w):OracleComp World _)).run n=(fun y=>(y,n+hashCost w)) <$> fixed h w := by
       conv_lhs=>rw [← bind_pure (liftM (World.query w):OracleComp World _)]
       rw [fixedRun_query]
       simp only [fixedRun_pure,StateT.run_pure,map_eq_pure_bind]
    rw [eq,Functor.map_map]

/-- The stateful replies supplied to the common-coin sampler reproduce precisely
the benchmark's ordered signing log and number of true physical (or bounded
replacement) calls for each fixed oracle and secret key. -/
theorem session {A:Type} (h:Hash) (e:Entries sizes) (sk:SecretKey) (p:OracleComp Mixed A)
 (log:SigningLog sizes) (n:Nat) :
 mixed (reply h (fun m=>e .sign (sk,m))) p (log,n)=
   (fun z:(A×SigningLog sizes)×Nat=>(z.1.1,log++z.1.2,z.2)) <$>
       (((simulateQ (original h e sk) p).run).run n) := by
  induction p using OracleComp.inductionOn generalizing log n with
  | pure x=>simp only [mixed,construct_pure,simulateQ_pure,WriterT.run_pure,StateT.run_pure,map_pure,show (∅:SigningLog sizes)=[] from rfl,List.append_nil]
  | query_bind q k ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,StateT.run_bind,map_bind]
    rcases q with ((coin|req)|m)
    · rw [handle_world]
      simp only [mixed,construct_query_bind,bind_map_left,hashCost,Nat.add_zero,fixed,StateT.run_map,Functor.map_map,Function.comp_def,List.nil_append]
      exact bind_congr fun x=>ih x log n
    · rw [handle_world]
      simp only [mixed,construct_query_bind,bind_map_left,hashCost,fixed,pure_bind,StateT.run_map,Functor.map_map,Function.comp_def,List.nil_append,reply]
      exact ih _ log _
    · rw [handle_sign]
      simp only [mixed,construct_query_bind,reply,pure_bind,StateT.run_map,Functor.map_map,Function.comp_def]
      let result:Option (Bytes 2833):=(e .sign (sk,m)).1
      let extra:SigningLog sizes:=[⟨m,result⟩]
      let next:=n+(e .sign (sk,m)).2
      refine (ih result (log++extra) next).trans ?_
      apply congrArg (fun f:(A×SigningLog sizes)×Nat→A×CounterState=>f <$> (((simulateQ (original h e sk) (k result)).run).run next))
      funext z
      exact congrArg (fun newLog:SigningLog sizes=>(z.1.1,newLog,z.2)) (List.append_assoc log extra z.1.2)

#print axioms session
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
