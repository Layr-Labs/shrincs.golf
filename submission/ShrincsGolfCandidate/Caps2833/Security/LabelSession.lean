import ShrincsGolfCandidate.Caps2833.Security.GameLog
import ShrincsGolfCandidate.Caps2833.Security.CoinTable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.LabelSession
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer GameLog
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Each implementation is public code parameterized only by its injected labels. -/
structure Entries where
  key : OracleComp HashSpec PublicKey
  sigs : Message→OracleComp HashSpec (Option (Bytes 2833))
  check : Message→PublicKey→Bytes 2833→OracleComp HashSpec Bool

def handler (e:Entries) : QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    QueryImpl.withLogging (spec:=SigningSpec sizes) (fun m=>(liftM (e.sigs m) : OracleComp World (Option (Bytes 2833))))

def game (e:Entries) (a:Adversary sizes) : OracleComp World Bool := do
   let pk ← liftM e.key
   let (final,log) ← (simulateQ (handler e) (a pk)).run
   let some f:=final | return false
   let ok ← liftM (e.check f.message pk f.signature)
   return decide log.WithinLifetime && (ok && decide (¬ log.Contains f.message f.signature))

structure At (h:Hash) (sk:SecretKey) (bill:Bills) (e:Entries) : Prop where
 key : evalWithAnswerFn h e.key=Logical.keygen h sk
 sign : ∀m,evalWithAnswerFn h (e.sigs m)=Logical.sign h sk m
 verify : ∀m p s,evalWithAnswerFn h (e.check m p s)=Logical.verify h p m s
 keyCalls : calls h e.key=bill .keygen sk
 signCalls : ∀m,calls h (e.sigs m)=bill .sign (sk,m)
 verifyCalls : ∀m p s,calls h (e.check m p s)=bill .verify (m,p,s)

private theorem logging {ι : Type} {S : OracleSpec ι} {m : Type→Type}
    [Monad m] [LawfulMonad m] (so:QueryImpl S m) (q:S.Domain) :
    (QueryImpl.withLogging so q).run=(fun a=>(a,[⟨q,a⟩])) <$> so q := by
   have liftRun (x:m (S.Range q)) :
       (liftM x:WriterT (QueryLog S) m _).run=(fun a=>(a,[])) <$> x:=rfl
   rw [QueryImpl.withLogging_apply,WriterT.run_bind,liftRun]
   simp only [WriterT.run_bind,WriterT.run_tell,WriterT.run_pure,map_eq_pure_bind,bind_assoc,pure_bind]
   rfl

theorem handle_eq (h:Hash) (sk:SecretKey) (bill:Bills) (e:Entries) (valid:At h sk bill e)
    (q:(World+SigningSpec sizes).Domain) :
     fixedRun h ((handler e q).run)=((handlers h bill sk q).run) := by
   cases q with
   | inl w=>
      change fixedRun h ((fun a=>(a,([]:SigningLog sizes))) <$> (liftM (World.query w):OracleComp World _))=_
      rw [fixedRun_map];rfl
   | inr msg=>
      change fixedRun h ((QueryImpl.withLogging (spec:=SigningSpec sizes) (fun m=>(liftM (e.sigs m):OracleComp World (Option (Bytes 2833)))) msg).run)=
         (QueryImpl.withLogging (spec:=SigningSpec sizes) (fun m=>entry (GameLog.entries h bill) .sign (sk,m)) msg).run
      rw [logging,logging (S:=(SigningSpec sizes)) (fun m=>entry (GameLog.entries h bill) .sign (sk,m)) msg,fixedRun_map]
      apply congrArg (fun proc:StateT Nat ProbComp (Option (Bytes 2833))=>(fun a=>(a,([⟨msg,a⟩]:SigningLog sizes))) <$> proc)
      funext u
      exact (fixedRun_lift h (e.sigs msg) u).trans
        (congrArg (fun z:Option (Bytes 2833)×Nat=>(pure z:ProbComp _))
           (Prod.ext (valid.sign msg) (congrArg (u+·) (valid.signCalls msg))))

theorem interact_eq {A:Type} (h:Hash) (sk:SecretKey) (bill:Bills) (e:Entries) (valid:At h sk bill e)
    (p:OracleComp (World+SigningSpec sizes) A) :
    fixedRun h ((simulateQ (handler e) p).run)=(simulateQ (handlers h bill sk) p).run := by
   induction p using OracleComp.inductionOn with
   | pure x=>simp only [simulateQ_pure,WriterT.run_pure,fixedRun_pure]
   | query_bind q k ih=>
      simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind,fixedRun_bind,handle_eq h sk bill e valid]
      apply bind_congr
      rintro ⟨x,log⟩
      rw [fixedRun_map,ih]

theorem game_eq (h:Hash) (sk:SecretKey) (bill:Bills) (e:Entries) (valid:At h sk bill e) (a:Adversary sizes)
   (u:Nat) : (fixedRun h (game e a)).run u=(specGameWithKey h (GameLog.entries h bill) a sk).run u := by
   simp only [game,specGameWithKey,fixedRun_bind,StateT.run_bind,fixedRun_lift,entry_run,
      GameLog.entries,pure_bind,valid.key,valid.keyCalls]
   rw [interact_eq h sk bill e valid]
   apply bind_congr
   rintro ⟨⟨(_|f),log⟩,n⟩
   · rfl
   · simp only [fixedRun_bind,StateT.run_bind,fixedRun_lift,fixedRun_pure,StateT.run_pure,
         entry_run,GameLog.entries,pure_bind,valid.verify,valid.verifyCalls]
     cases Logical.verify h (Logical.keygen h sk) f.message f.signature <;>rfl

#print axioms interact_eq
#print axioms game_eq
end
end ShrincsGolfCandidate.Caps2833.Security.LabelSession
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
set_option autoImplicit false
noncomputable section

@[simp] theorem pure_calls {A:Type} (h:Hash) (a:A) : calls h (pure a)=0:=rfl

theorem bind_calls {A B:Type} (h:Hash) (a:OracleComp HashSpec A) (f:A→OracleComp HashSpec B) :
   calls h (a >>= f)=calls h a+calls h (f (evalWithAnswerFn h a)) := by
   induction a using OracleComp.inductionOn with
   | pure x=>simp
   | query_bind q tail ih=>
      rw [bind_assoc]
      change 1+calls h (tail (h q) >>= f)=1+calls h (tail (h q))+calls h (f (evalWithAnswerFn h (tail (h q))))
      rw [ih];omega

structure Erases {A:Type} (h:Hash) (a b:OracleComp HashSpec A) : Prop where
  value : evalWithAnswerFn h a=evalWithAnswerFn h b
  cost : calls h a≤calls h b

theorem Erases.same {A:Type} (h:Hash) (p:OracleComp HashSpec A) : Erases h p p:=⟨rfl,le_rfl⟩

theorem Erases.next {A B:Type} (h:Hash) {a b:OracleComp HashSpec A} (first:Erases h a b)
   {f g:A→OracleComp HashSpec B} (next:Erases h (f (evalWithAnswerFn h b)) (g (evalWithAnswerFn h b))) :
   Erases h (a >>= f) (b >>= g) := by
   constructor
   · simp only [evalWithAnswerFn_bind,first.value,next.value]
   · simp only [bind_calls,first.value]
     exact Nat.add_le_add first.cost next.cost

theorem Erases.unbilled {A B:Type} (h:Hash) (a:OracleComp HashSpec A) (f:A→OracleComp HashSpec B)
    {p:OracleComp HashSpec B} (same:Erases h p (f (evalWithAnswerFn h a))) : Erases h p (a >>= f) := by
    refine ⟨by simpa only [evalWithAnswerFn_bind] using same.value,?_⟩
    rw [bind_calls];exact same.cost.trans (Nat.le_add_left _ _)

#print axioms Erases.next
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev API:=HashSpec+SigningSpec sizes
abbrev Mixed:=World+SigningSpec sizes
abbrev Plan:=PublicKey→OracleComp API (Option (Forgery sizes))

private def branch {A:Type} [Inhabited A] (q:API.Domain)
 (tails:API.Range q→ProbComp (OracleComp API A)) : ProbComp (OracleComp API A) := by
   cases q with
   | inl req=>exact do let k←CoinTable.all tails; pure (API.query (.inl req) >>= k)
   | inr msg=>exact do let k←CoinTable.all tails; pure (API.query (.inr msg) >>= k)

/-- The private randomness is sampled on the original adversary tree, with
branches indexed only by answers the adversary receives. No secret label,
message seed, key or hidden table is an index into this distribution. -/
def prepare {A:Type} [Inhabited A] (p:OracleComp Mixed A) : ProbComp (OracleComp API A) :=
  OracleComp.construct (fun a=>pure (pure a)) (fun q _ tails=>match q with
    | .inl (.inl coin)=>query (spec:=unifSpec) coin >>= tails
    | .inl (.inr req)=>branch (.inl req) tails
    | .inr msg=>branch (.inr msg) tails) p

def sample (a:Adversary sizes):ProbComp Plan := CoinTable.all (fun pk=>prepare (a pk))

abbrev Reply (S:Type) := (q:API.Domain)→S→API.Range q × S

def run {A S:Type} (step:Reply S) (p:OracleComp API A) : S→A×S :=
  OracleComp.construct (fun a s=>(a,s)) (fun q _ k s=>let (y,next):=step q s;k y next) p

def mixed {A S:Type} (step:Reply S) (p:OracleComp Mixed A) : S→ProbComp (A×S) :=
  OracleComp.construct (fun a s=>pure (a,s)) (fun q _ k s=>match q with
    | .inl (.inl coin)=>query (spec:=unifSpec) coin >>= fun y=>k y s
    | .inl (.inr req)=>let (y,next):=step (.inl req) s;k y next
    | .inr msg=>let (y,next):=step (.inr msg) s;k y next) p

private theorem picked {A B S:Type} [Inhabited A] (step:Reply S) (q:API.Domain)
 (tails:API.Range q→ProbComp (OracleComp API A)) (s:S) (k:A×S→ProbComp B) :
  𝒮[branch q tails >>= fun p=>k (run step p s)] =
  𝒮[tails (step q s).1 >>= fun p=>k (run step p (step q s).2)] := by
    cases q with
    | inl req=>
      simp only [branch,bind_assoc,pure_bind,run,construct_query_bind]
      exact CoinTable.project tails _ (fun tree=>k (run step tree _))
    | inr msg=>
      simp only [branch,bind_assoc,pure_bind,run,construct_query_bind]
      exact CoinTable.project tails _ (fun tree=>k (run step tree _))

/-- All state threaded by real signing, counters, hash tables and the signing
log can be preserved by this sampling, for every fixed initial state. -/
theorem prepare_run {A B S:Type} [Inhabited A] (step:Reply S) (p:OracleComp Mixed A)
 (s:S) (k:A×S→ProbComp B) :
  𝒮[prepare p >>= fun plan=>k (run step plan s)]=𝒮[mixed step p s >>= k] := by
  induction p using OracleComp.inductionOn generalizing s k with
  | pure x=>simp [prepare,mixed,run]
  | query_bind q tail ih=>
    rcases q with ((coin|req)|msg)
    · simp only [prepare,mixed,construct_query_bind,bind_assoc]
      exact evalSPMF_bind_congr' _ fun y=>ih y s k
    · change 𝒮[branch (.inl req) (fun x=>prepare (tail x)) >>= fun tree=>k (run step tree s)]=_
      rw [picked];exact ih _ _ k
    · change 𝒮[branch (.inr msg) (fun x=>prepare (tail x)) >>= fun tree=>k (run step tree s)]=_
      rw [picked];exact ih _ _ k

theorem sample_run {B S:Type} (a:Adversary sizes) (pk:PublicKey) (step:Reply S)
  (s:S) (k:Option (Forgery sizes)×S→ProbComp B) :
  𝒮[sample a >>= fun plan=>k (run step (plan pk) s)]=𝒮[mixed step (a pk) s >>= k] :=
  (CoinTable.project (fun p=>prepare (a p)) pk (fun tree=>k (run step tree s))).trans
    (prepare_run step (a pk) s k)

#print axioms prepare_run
#print axioms sample_run
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
end
