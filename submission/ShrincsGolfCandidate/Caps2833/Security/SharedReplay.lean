import ShrincsGolfCandidate.Caps2833.Security.SharedSession
import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.LabelHt
import ShrincsGolfCandidate.Caps2833.Security.CoinTable
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def finish (e:Entries sizes) (pk:PublicKey) : Option (Forgery sizes)×CounterState→Bool×Nat
 | (none,_,used)=>(false,used)
 | (some f,log,used)=>
   let v:=e .verify (f.message,pk,f.signature)
   (decide log.WithinLifetime && (v.1.isSome && decide (¬ log.Contains f.message f.signature)),used+v.2)

def trial (h:Hash) (e:Entries sizes) (sk:SecretKey) (plan:Plan) (u:Nat) : Bool×Nat :=
  let v:=e .keygen sk
  match v.1 with
  | none=>(false,u+v.2)
  | some pk=>finish e pk (run (reply h (fun m=>e .sign (sk,m))) (plan pk) ([],u+v.2))

/-- The measured game at any fixed real hash and key can draw one common
deterministic private-coin plan before seeing the key or hash. All three entry
points, signing failures, repeated requests and the final freshness test remain
in the equality of joint output-and-cost laws. -/
theorem key_replay (h:Hash) (e:Entries sizes) (a:Adversary sizes) (sk:SecretKey) (u:Nat) :
  𝒮[(specGameWithKey h e a sk).run u]=𝒮[(fun p=>trial h e sk p u) <$> sample a] := by
   cases pk:(e .keygen sk).1 with
   | none=>
     simp only [specGameWithKey,StateT.run_bind,entry_run,pure_bind,pk,StateT.run_pure,trial,map_eq_pure_bind]
     exact (CoinTable.ignore (sample a) (pure (false,u+(e .keygen sk).2))).symm
   | some key=>
     let f : (Option (Forgery sizes)×CounterState)→ProbComp (Bool×Nat):=fun r=>pure (finish e key r)
     have same:=sample_run a key (reply h (fun m=>e .sign (sk,m))) ([],u+(e .keygen sk).2) f
     rw [session h e sk,bind_map_left] at same
     simp only [specGameWithKey,StateT.run_bind,entry_run,pure_bind,pk,trial,map_eq_pure_bind]
     refine Eq.trans ?_ same.symm
     apply evalSPMF_bind_congr' _
     rintro ⟨⟨(_|out),log⟩,used⟩
     · simp [f,finish,StateT.run_pure]
     · simp only [f,finish,StateT.run_bind,entry_run,pure_bind,StateT.run_pure,List.nil_append]

#print axioms key_replay
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec F5_2871.SecTransfer Logical Signer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem batch_eq {A:Type} (f g:Nat→OracleComp HashSpec A) (n k:Nat)
   (at_:∀j,j < n→f (k+j)=g (k+j)) : batch f n k=batch g n k := by
   induction n generalizing k with
   | zero=>rfl
   | succ n ih=>
      rw [batch,batch,show f k=g k by simpa only [Nat.add_zero] using at_ 0 (Nat.zero_lt_succ n)]
      apply bind_congr;intro x
      rw [ih (k+1) (fun j hj=>by rw [show k+1+j=k+(j+1) by omega];exact at_ _ (by omega))]

theorem leaf_code (a b:StartFn) (r:Bool) (l treeId lf:Nat)
   (eq:∀c,c < (params (leafRoute r l lf) l).len→
      a (leafRoute r l lf) l treeId lf c=b (leafRoute r l lf) l treeId lf c) :
    leafProgram a r l treeId lf=leafProgram b r l treeId lf := by
   let cls:=leafRoute r l lf
   let pp:=params cls l
   let f (z:StartFn) (c:Nat):=chainProgram l treeId lf c (pp.cap c) 0 (z cls l treeId lf c)
   have chunks:batch (f a) pp.len 0=batch (f b) pp.len 0 := by
     apply batch_eq
     intro i hi
     simp only [f,Nat.zero_add,cls,eq i hi]
   change (batch (f a) pp.len 0 >>= _)=(batch (f b) pp.len 0 >>= _)
   rw [chunks]

theorem tree_calls (h:Hash) (sk:SecretKey) (seeds:StartFn) (r:Bool) (l:Fin 4) (tid:Nat) (sel:Option Nat)
   (eq:∀lf,lf < leafCount r l→∀c,c < (params (leafRoute r l lf) l).len→
     seeds (leafRoute r l lf) l tid lf c=start h sk (leafRoute r l lf) l tid lf c) :
   Erases h (Labelled.tree seeds r l tid sel) (treeProgram sk r l tid sel) := by
   have leq (i:Nat) (hi:i < leafCount r l) :
       leafProgram seeds r l tid i=leafProgram (startsFrom (tapeFor h sk r l tid)) r l tid i := by
     apply leaf_code
     intro c hc
     exact (eq i hi c hc).trans (start_tape h sk r l tid i c hi hc).symm
   have b:=batch_eq (leafProgram seeds r l tid) (leafProgram (startsFrom (tapeFor h sk r l tid)) r l tid)
      (leafCount r l) 0 (fun j hj=>by simpa only [Nat.zero_add] using leq j hj)
   unfold treeProgram
   apply Erases.unbilled
   simp only [eval_batch,Nat.zero_add,eval_ask]
   unfold Labelled.tree
   rw [b]
   apply Erases.same

#print axioms tree_calls
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.WorldTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Pre-sample private coins independently on every branch of an adaptive
benchmark world program. This changes neither the resulting output nor the
ordered list of public hash reads under any fixed answer function. -/
def prepare {A:Type} [Inhabited A] (p:OracleComp World A) : ProbComp (OracleComp HashSpec A) :=
   OracleComp.construct (fun a=>pure (pure a)) (fun q _ tails=>match q with
    | .inl coin=> query (spec:=unifSpec) coin >>= tails
    | .inr req=>do
       let tree ← CoinTable.all tails
       pure (HashSpec.query req >>= tree)) p

def trace {A:Type} (h:Hash) (p:OracleComp World A) : ProbComp (A×List Query) :=
   OracleComp.construct (fun a=>pure (a,[])) (fun q _ tails=>match q with
    | .inl coin=>query (spec:=unifSpec) coin >>= tails
    | .inr req=> (fun z=>(z.1,req::z.2)) <$> tails (h req)) p

theorem prepare_trace {A B:Type} [Inhabited A] (h:Hash) (p:OracleComp World A)
    (k:A×List Query→ProbComp B) :
    𝒮[prepare p >>= fun t=>k (evalWithAnswerFn h t,SecretRead.reads h t)] =
        𝒮[trace h p >>= k] := by
   induction p using OracleComp.inductionOn generalizing k with
   | pure x=>rfl
   | query_bind q tail ih=>
      cases q with
      | inl coin=>
        simp only [prepare,trace,construct_query_bind,bind_assoc]
        apply evalSPMF_bind_congr' _
        exact fun x=>ih x k
      | inr req=>
        simp only [prepare,trace,construct_query_bind,bind_assoc,pure_bind,bind_map_left]
        let post (t:OracleComp HashSpec A):=k (evalWithAnswerFn h t,req::SecretRead.reads h t)
        calc
          _ = 𝒮[prepare (tail (h req)) >>= post] :=
             CoinTable.project (fun x=>prepare (tail x)) (h req) post
          _ = _ := ih (h req) (fun z=>k (z.1,req::z.2))

#print axioms prepare_trace
end
end ShrincsGolfCandidate.Caps2833.Security.WorldTape
end
