import ShrincsGolfCandidate.Caps2833.Security.ScheduledPhysical
import ShrincsGolfCandidate.Caps2833.Security.AdvanceStep
import ShrincsGolfCandidate.Caps2833.Security.ResidualFence

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5Caps2833.OracleSites (Digest)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev SeedMemo:=Message→Option Digest
abbrev SeedTable:=JointCells.Seeds
def seedFill (c:SeedMemo) (t:SeedTable):SeedTable:=fun m=>(c m).getD (t m)

private theorem pushSeed (c:SeedMemo) (t:SeedTable) (m:Message) (y:Digest) (fresh:c m=none):
 seedFill (Function.update c m (some y)) t=seedFill c (Function.update t m y) := by
   funext i;by_cases eq:i=m
   · subst i;simp [seedFill,fresh]
   · simp [seedFill,Function.update_of_ne eq]

private theorem openSeed {A:Type} (m:Message) (c:SeedMemo) (k:Digest→SeedTable→ProbComp A):
 𝒮[($ᵗ SeedTable) >>=fun t=>k (seedFill c t m) (seedFill c t)]=
 𝒮[match c m with
    | some x=>($ᵗ SeedTable) >>=fun t=>k x (seedFill c t)
    | none=>($ᵗ Digest) >>=fun x=>($ᵗ SeedTable) >>=fun t=>k x (seedFill (Function.update c m (some x)) t)] := by
   cases e:c m with
   | some x=>
      apply evalSPMF_bind_congr' ($ᵗ SeedTable)
      intro t;simp only [seedFill,e,Option.getD_some]
   | none=>
      let k':SeedTable→ProbComp A:=fun t=>k (seedFill c t m) (seedFill c t)
      have norm:=evalSPMF_uniformSample_bind_update (R:=Digest) m
      have ex:=congrArg (fun μ=>μ >>= fun t=>𝒮[k' t]) norm
      have absorbed:𝒮[($ᵗ Digest) >>= fun x=>($ᵗ SeedTable) >>=fun t=>k' (Function.update t m x)]=𝒮[($ᵗ SeedTable) >>= k'] := by
        simpa only [evalSPMF_bind,evalSPMF_pure,bind_assoc,pure_bind] using ex
      refine absorbed.symm.trans ?_
      apply evalSPMF_bind_congr' ($ᵗ Digest);intro x
      apply evalSPMF_bind_congr' ($ᵗ SeedTable);intro t
      have first:seedFill c (Function.update t m x) m=x:=by simp [seedFill,e]
      simp only [k',first,pushSeed c t m x e]

abbrev Job (S:Type):=(q:ScheduleSpec.Domain)→S→ProbComp (ScheduleSpec.Range q×S)
def given {A S:Type} (step:Job S) (z:SeedTable) (p:OracleComp SeedSpec A) : S→ProbComp (A×S) :=
 OracleComp.construct (fun a s=>pure (a,s)) (fun q _ k s=>match q with
 | .inl r=>step r s >>=fun o=>k o.1 o.2
 | .inr m=>k (z m) s) p

def delayed {A S:Type} (step:Job S) (p:OracleComp SeedSpec A) : S→SeedMemo→ProbComp ((A×S)×SeedMemo) :=
 OracleComp.construct (fun a s c=>pure ((a,s),c)) (fun q _ k s c=>match q with
 | .inl r=>step r s >>=fun o=>k o.1 o.2 c
 | .inr m=>match c m with
   | some x=>k x s c
   | none=>($ᵗ Digest) >>=fun x=>k x s (Function.update c m (some x))) p

/-- After an arbitrary interactive prefix, the private salt of every previously
unsigned message is still an independent uniform 256-bit word. Repeated signing
observes exactly the earlier word. The final continuation can inspect all salts. -/
theorem delayed_law {A B S:Type} (step:Job S) (p:OracleComp SeedSpec A) (s:S) (c:SeedMemo)
 (k:(A×S)→SeedTable→ProbComp B) :
 𝒮[($ᵗ SeedTable) >>=fun t=>given step (seedFill c t) p s >>= fun o=>k o (seedFill c t)]=
 𝒮[delayed step p s c >>=fun o=>($ᵗ SeedTable) >>=fun t=>k o.1 (seedFill o.2 t)] := by
   induction p using OracleComp.inductionOn generalizing s c with
   | pure x=>simp only [given,delayed,construct_pure,pure_bind]
   | query_bind q tail ih=>
     cases q with
     | inl req=>
       simp only [given,delayed,construct_query_bind,bind_assoc]
       rw [evalSPMF_bind_bind_swap ($ᵗ SeedTable) (step req s)]
       apply evalSPMF_bind_congr' (step req s);rintro ⟨y,s'⟩;exact ih y s' c
     | inr m=>
       change 𝒮[($ᵗ SeedTable) >>=fun t=>given step (seedFill c t) (tail (seedFill c t m)) s >>=fun o=>k o (seedFill c t)]=_
       refine (openSeed m c (fun y z=>given step z (tail y) s >>= fun o=>k o z)).trans ?_
       cases old:c m with
       | some x=>
         simp only [delayed,construct_query_bind,old]
         exact ih x s c
       | none=>
         simp only [delayed,construct_query_bind,old,bind_assoc]
         apply evalSPMF_bind_congr' ($ᵗ Digest);intro x;exact ih x s _

#print axioms delayed_law
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def job (E:Finset Query):Job ResidualCache
 | .inl r,c=>if r∈E then (HashSpec.randomOracle r).run c else pure ((c r).getD 0,c)
 | .inr (m,x),c=>do
      let a←$ᵗ (Advance.Answers×Good)
      pure (installRow m x c (installed (rowMemo m x c) a.1 a.2))

private theorem allotted_query {A:Type} (E:Finset Query) (q:ScheduleSpec.Domain)
 (tail:ScheduleSpec.Range q→OracleComp ScheduleSpec A) (c:ResidualCache):
 allotted E (ScheduleSpec.query q >>=tail) c=(job E q c >>=fun a=>allotted E (tail a.1) a.2) := by
   cases q with
   | inl req=>
      by_cases inside:req∈E
      · rw [job,if_pos inside]
        simp only [allotted,construct_query_bind,inside,if_true]
        apply bind_congr; rintro ⟨y,c2⟩;rfl
      · rw [job,if_neg inside,pure_bind]
        simp only [allotted,construct_query_bind,inside,if_false]
   | inr arg=>rcases arg with ⟨m,x⟩;simp only [allotted,job,construct_query_bind,bind_assoc,pure_bind]

theorem given_allot {A:Type} (E:Finset Query) (z:SeedTable) (p:OracleComp SeedSpec A) (c:ResidualCache):
 given (job E) z p c=allotted E (projectSeeds z p) c := by
   induction p using OracleComp.inductionOn generalizing c with
   | pure x=>rfl
   | query_bind q tail ih=>
     cases q with
     | inl req=>
       simp only [given,construct_query_bind,projectSeeds,simulateQ_bind,simulateQ_spec_query,inserted]
       exact (bind_congr (x:=job E req c) (fun o=>ih o.1 o.2)).trans (allotted_query E req (fun y=>projectSeeds z (tail y)) c).symm
     | inr m=>
       simp only [given,construct_query_bind,projectSeeds,simulateQ_bind,simulateQ_spec_query,inserted,pure_bind]
       exact ih _ _

/-- All signing nonces are revealed only on the first signing of each actual
message. Every public and private oracle evaluation on the original path,
the budget, and the arbitrary post-run observable are retained. -/
theorem physical_nonces {A:Type} (E:Finset Query) (all:structuredQueries⊆E)
 (t:Table Vertex) (plan:Plan) (k:(Bool×Nat)→Hash→SeedTable→ProbComp A):
 𝒮[($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
     let h:=extend E ∅ b
     let g:=Blind.canonical t decodePublic h
     let p:=publicCode plan (z,familyAt t)
     k (evalWithAnswerFn g p,calls g p) h z]=
 𝒮[delayed (job E) (seedGame t plan) ∅ (fun _=>none) >>=fun out=>
      ($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
      k out.1.1 (extend E out.1.2 b) (seedFill out.2 z)] := by
   let f:=fun (v:(Bool×Nat)×ResidualCache) (z:SeedTable)=>
      ($ᵗ Words E) >>=fun b=>k v.1 (extend E v.2 b) z
   refine Eq.trans ?_ (delayed_law (job E) (seedGame t plan) ∅ (fun _=>none) f)
   apply evalSPMF_bind_congr' ($ᵗ SeedTable);intro z
   rw [given_allot,seed_game]
   exact scheduled_physical E all t z plan (fun v h=>k v h z)

#print axioms physical_nonces
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.SaltAccount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer
open Advance (Answer Answers hmsgAccept Entry Addresses escrow deposit)
open CacheWalk AdaptiveBalance
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def repr (s:State):SeedMemo:=fun m=>(s.seeds m).map BitVec.toFin

theorem repr_signed (s:State) (m:Message) (x:Answer) (a:Answers) (v:Good):
 repr (signed s m x a v)=Function.update (repr s) m (some x.toFin) := by
   funext i;by_cases eq:i=m
   · subst i;simp [repr,signed]
   · simp [repr,signed,Function.update_of_ne eq]

theorem repr_old (s:State) (m:Message) (x:Answer) (a:Answers) (v:Good) (present:s.seeds m=some x):
 repr (signed s m x a v)=repr s := by
 rw [repr_signed]
 funext j;by_cases eq:j=m
 · subst j;simp [repr,present]
 · simp [Function.update_of_ne eq]

def seedEquiv:Fin (2^256) ≃ Answer where
 toFun:=BitVec.ofFin
 invFun:=BitVec.toFin
 left_inv _:=rfl
 right_inv _:=rfl

theorem seed_relabel {A:Type} (k:Answer→ProbComp A):
 𝒮[($ᵗ Fin (2^256)) >>=fun z=>k (BitVec.ofFin z)]=𝒮[($ᵗ Answer) >>=k] := by
 have ident:=evalSPMF_map_bijective_uniform_cross _ seedEquiv seedEquiv.bijective
 have eq:=congrArg (fun μ=>μ >>=fun x=>𝒮[k x]) ident
 simpa only [←evalSPMF_bind,bind_map_left,seedEquiv,Equiv.coe_fn_mk] using eq

theorem parts {A:Type} (k:Answers→Good→ProbComp A):
 𝒮[($ᵗ (Answers×Good)) >>=fun o=>k o.1 o.2]=𝒮[($ᵗ Answers) >>= fun a=>($ᵗ Good) >>=fun x=>k a x] :=by
 have law:=Circuit.uniform_product Answers Good
 have eq:=congrArg (fun μ=>μ >>=fun x=>𝒮[k x.1 x.2]) law
 simpa only [←evalSPMF_bind,bind_assoc,pure_bind] using eq

theorem first_draw {A:Type} (k:Answer→Answers→Good→ProbComp A):
 𝒮[($ᵗ Fin (2^256)) >>=fun z=>($ᵗ (Answers×Good)) >>=fun o=>k (BitVec.ofFin z) o.1 o.2]=
 𝒮[drawNew >>=fun o=>k o.1.1 o.1.2 o.2] :=by
 refine (seed_relabel (fun z=>($ᵗ (Answers×Good)) >>=fun o=>k z o.1 o.2)).trans ?_
 simp only [drawNew,Advance.draw,bind_assoc,pure_bind]
 exact evalSPMF_bind_congr' ($ᵗ Answer) (fun x=>parts (k x))

theorem old_draw {A:Type} (x:Answer) (k:Advance.Row×Good→ProbComp A):
 𝒮[($ᵗ (Answers×Good)) >>=fun o=>k ((x,o.1),o.2)]=𝒮[drawOld x >>=k] :=by
 simp only [drawOld,bind_assoc,pure_bind]
 exact parts (fun a v=>k ((x,a),v))

#print axioms first_draw
#print axioms old_draw
end
end ShrincsGolfCandidate.Caps2833.Security.SaltAccount
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.SaltAccount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer
open Advance (Answer Answers hmsgAccept Entry Addresses escrow deposit)
open CacheWalk AdaptiveBalance
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Core:=ResidualCache×SeedMemo

def core (s:State):Core:=(s.cache,repr s)
def delayReply (E:Finset Query) (q:AtomicSpec.Domain) (c:Core):ProbComp (AtomicSpec.Range q×Core):=
 (fun o=>(o.1.1,o.1.2,o.2)) <$> delayed (job E) (atomHandler q) c.1 c.2

private theorem delayed_bind {A B:Type} (E:Finset Query) (p:OracleComp SeedSpec A) (f:A→OracleComp SeedSpec B)
 (s:ResidualCache) (c:SeedMemo):
 delayed (job E) (p >>=f) s c=(delayed (job E) p s c >>=fun o=>delayed (job E) (f o.1.1) o.1.2 o.2) := by
   induction p using OracleComp.inductionOn generalizing s c with
   | pure x=>simp only [pure_bind,delayed,construct_pure]
   | query_bind q tail ih=>
     rw [bind_assoc]
     cases q with
     | inl req=>
       simp only [delayed,construct_query_bind,bind_assoc]
       exact bind_congr (fun o=>(ih o.1 o.2 c))
     | inr m=>
       cases seen:c m <;>simp only [delayed,construct_query_bind,seen,bind_assoc]
       · exact bind_congr (fun z=>ih z s _)
       · exact ih _ s c

private theorem raw_single (E:Finset Query) (q:Query) (s:ResidualCache) (c:SeedMemo):
 delayed (job E) (atomHandler (.inl q)) s c=(job E (.inl q) s >>= fun o=>pure (o,c)) :=by
  change delayed (job E) ((SeedSpec.query (.inl (.inl q)) : OracleComp SeedSpec _)) s c=_
  conv_lhs=>arg 2;rw [←bind_pure (SeedSpec.query (.inl (.inl q)) : OracleComp SeedSpec _)]
  simp only [delayed,construct_query_bind,construct_pure]
  apply bind_congr;rintro ⟨a,b⟩;rfl

theorem raw_replay {A:Type} (E:Finset Query) (s:State) (q:Query) (k:Answer×Core→ProbComp A) :
 𝒮[delayReply E (.inl q) (core s) >>=k]=
 𝒮[step E (.inl q) s >>=fun o=>k (o.result,core o.state)] := by
   by_cases inside:q∈E
   · cases old:s.cache q with
     | some v=>simp only [delayReply,raw_single,step,job,inside,if_true,core,
                randomOracle.run_eq,old,construct_pure,pure_bind,map_pure,bind_map_left,Function.comp_def]
     | none=>simp only [delayReply,raw_single,step,job,inside,if_true,core,
              randomOracle.run_eq,old,construct_pure,pure_bind,map_pure,bind_map_left,bind_assoc,Function.comp_def,raw,readRaw,repr,map_eq_pure_bind,pure_bind]
             rfl
   · simp only [delayReply,raw_single,step,job,inside,if_false,core,
         construct_pure,pure_bind,map_pure,bind_map_left,Function.comp_def]

private abbrev signReply (m:Message) (c:ResidualCache) (x:Answer) (p:Answers×Good):=
 installRow m x c (installed (rowMemo m x c) p.1 p.2)

private theorem scan_single {A:Type} (E:Finset Query) (s:State) (m:Message)
 (k:(Answer×Option Nat)×Core→ProbComp A):
 (delayReply E (.inr m) (core s) >>=k)=
 (match repr s m with
  | none=>($ᵗ F5Caps2833.OracleSites.Digest) >>=fun z=>($ᵗ (Answers×Good)) >>=fun av=>
      let out:=signReply m s.cache (BitVec.ofFin z) av
      k ((BitVec.ofFin z,out.1),out.2,Function.update (repr s) m (some z))
  | some z=>($ᵗ (Answers×Good)) >>=fun av=>
      let out:=signReply m s.cache (BitVec.ofFin z) av
      k ((BitVec.ofFin z,out.1),out.2,repr s)) := by
   cases known:repr s m <;>
      simp only [delayReply,atomHandler,delayed,construct_query_bind,construct_pure,core,known,job,bind_assoc,pure_bind,
        bind_map_left,Function.comp_def,signReply,map_eq_pure_bind]
   all_goals rfl

theorem signed_replay {A:Type} (E:Finset Query) (s:State) (m:Message) (k:(Answer×Option Nat)×Core→ProbComp A):
 𝒮[delayReply E (.inr m) (core s) >>=k]=
 𝒮[step E (.inr m) s >>=fun o=>k (o.result,core o.state)] := by
   rw [scan_single]
   cases seen:s.seeds m with
   | none=>
     have empty:repr s m=none:=by simp [repr,seen]
     simp only [core,empty,step,seen,
        bind_assoc,pure_bind,bind_map_left,Function.comp_def,after,repr_signed]
     exact first_draw (fun x a v=>k ((x,(signReply m s.cache x (a,v)).1),
       (signReply m s.cache x (a,v)).2,Function.update (repr s) m (some x.toFin)))
   | some x=>
     have old:repr s m=some x.toFin:=by simp [repr,seen]
     simp only [core,old,step,seen,
       bind_assoc,pure_bind,bind_map_left,Function.comp_def,after]
     refine (old_draw x (fun r=>k ((r.1.1,(signReply m s.cache r.1.1 (r.1.2,r.2)).1),
          (signReply m s.cache r.1.1 (r.1.2,r.2)).2,repr s))).trans ?_
     simp only [drawOld,bind_assoc,pure_bind]
     apply evalSPMF_bind_congr' ($ᵗ Answers);intro a
     apply evalSPMF_bind_congr' ($ᵗ Good);intro v
     rw [repr_old s m x a v seen];rfl

theorem terminal {A B:Type} (E:Finset Query) (s:State) (p:OracleComp AtomicSpec A)
 (k:A→Core→ProbComp B) :
 𝒮[delayed (job E) (simulateQ atomHandler p) s.cache (repr s) >>=fun o=>k o.1.1 (o.1.2,o.2)]=
 𝒮[play (step E) p s >>=fun o=>k o.result (core o.state)] := by
    induction p using OracleComp.inductionOn generalizing s with
    | pure x=>simp only [simulateQ_pure,delayed,play,construct_pure,pure_bind,core]
    | query_bind q tail ih=>
      simp only [simulateQ_bind,simulateQ_spec_query,delayed_bind,play,construct_query_bind,bind_assoc,bind_map_left,Function.comp_def,join]
      let next:=fun v:AtomicSpec.Range q×Core=>
         delayed (job E) (simulateQ atomHandler (tail v.1)) v.2.1 v.2.2 >>=fun o=>k o.1.1 (o.1.2,o.2)
      have same:𝒮[delayReply E q (core s) >>=next]=𝒮[step E q s >>=fun o=>next (o.result,core o.state)]:=by
        cases q with
        | inl r=>exact raw_replay E s r next
        | inr m=>exact signed_replay E s m next
      have left:(delayReply E q (core s) >>=next)=
        (delayed (job E) (atomHandler q) s.cache (repr s) >>=fun v=>next (v.1.1,v.1.2,v.2)):=by
          simp only [delayReply,bind_map_left,Function.comp_def,core]
      rw [left] at same
      refine same.trans ?_
      apply evalSPMF_bind_congr' (step E q s);intro o;exact ih o.result o.state

#print axioms terminal
end
end ShrincsGolfCandidate.Caps2833.Security.SaltAccount
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.SaltAccount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins CacheWalk AdaptiveBalance
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- On the exact counted physical adaptive game, expose the fresh/previously
known signing winner flag while preserving the joint final residual hash and
message-secret completion for an arbitrary terminal observer. -/
theorem physical {A:Type} (E:Finset Query) (all:structuredQueries⊆E)
 (t:Table Vertex) (plan:SharedCoins.Plan) (k:(Bool×Nat)→Hash→SeedTable→ProbComp A):
 𝒮[($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
     let h:=extend E ∅ b
     let g:=Blind.canonical t decodePublic h
     let p:=publicCode plan (z,familyAt t)
     k (evalWithAnswerFn g p,calls g p) h z]=
 𝒮[play (step E) (atomicGame t plan) start >>=fun out=>
      ($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
      k out.result (extend E out.state.cache b) (seedFill (repr out.state) z)] := by
   rw [physical_nonces E all t plan k,←atom_game]
   let finish:=fun (v:Bool×Nat) (c:Core)=>($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
      k v (extend E c.1 b) (seedFill c.2 z)
   exact terminal E start (atomicGame t plan) finish

theorem physical_prediction (E:Finset Query) (t:Table Vertex) (plan:SharedCoins.Plan):
 Pr[fun z=>z.flagged=true | play (step E) (atomicGame t plan) start]≤
     expectedValue (play (step E) (atomicGame t plan) start) (fun z=>z.fees):=
 session_bill E (atomicGame t plan)

#print axioms physical
#print axioms physical_prediction
end
end ShrincsGolfCandidate.Caps2833.Security.SaltAccount
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open PublicPlant Blind CacheWalk SaltAccount AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev atomEval {A:Type} (h:Hash) (z:SeedTable) (p:OracleComp AtomicSpec A):A:=
  scheduleEval h (projectSeeds z (simulateQ atomHandler p))

theorem atom_bind {A B:Type} (h:Hash)(z:SeedTable)(p:OracleComp AtomicSpec A)(f:A→OracleComp AtomicSpec B):
    atomEval h z (p >>=f)=atomEval h z (f (atomEval h z p)):=by
  simp only [atomEval,projectSeeds,simulateQ_bind,read_bind]

theorem atom_pure {A:Type}(h:Hash)(z:SeedTable)(a:A):atomEval h z (pure a)=a:=rfl

theorem atom_raw (h:Hash)(z:SeedTable)(r:Query):atomEval h z (AtomicSpec.query (.inl r))=h r:=rfl

private theorem schedule_row (h:Hash)(m:Message)(x:BitVec 256):
    scheduleEval h (ScheduleSpec.query (.inr (m,x)))=costop h m x:=rfl

theorem atom_row (h:Hash)(z:SeedTable)(m:Message):
    atomEval h z (AtomicSpec.query (.inr m))=(BitVec.ofFin (z m),costop h m (BitVec.ofFin (z m))):=by
  simp only [atomEval,simulateQ_spec_query,atomHandler,projectSeeds,simulateQ_bind,inserted,pure_bind,simulateQ_pure,read_bind,schedule_row]
  rfl

theorem eager_law {A B:Type} (E:Finset Query)(rows:withinRow E)(p:OracleComp AtomicSpec A)
    (k:A→Hash→SeedTable→ProbComp B):
    𝒮[($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
        let h:=extend E ∅ b;k (atomEval h z p) h z]=
    𝒮[play (step E) p start >>=fun o=>($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
        k o.result (extend E o.state.cache b) (seedFill (repr o.state) z)]:=by
  let src:=simulateQ atomHandler p
  let finish:=fun (v:A×ResidualCache) (z:SeedTable)=>($ᵗ Words E) >>=fun b=>k v.1 (extend E v.2 b) z
  refine Eq.trans ?_ ((delayed_law (job E) src ∅ (fun _=>none) finish).trans (terminal E start p
    (fun a c=>($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>k a (extend E c.1 b) (seedFill c.2 z))))
  apply evalSPMF_bind_congr' ($ᵗ SeedTable);intro z
  change 𝒮[($ᵗ Words E) >>=fun b=>let h:=extend E ∅ b;k (atomEval h z p) h z]=
    𝒮[given (job E) z src ∅ >>=fun v=>finish v z]
  rw [given_allot]
  refine (schedule_law E rows (projectSeeds z src) ∅ (fun a h=>k a h z)).trans ?_
  have eq:=congrArg (fun μ=>μ >>=fun v=>𝒮[finish v z]) (allot_law E (projectSeeds z src) ∅).symm
  simpa only [finish,evalSPMF_bind] using eq
#print axioms eager_law
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Fence
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev tag (q:Query):Nat:=(address q).1.toNat%256

def extraTag (q:Query):Bool:=[2,3,36,45,46].contains (tag q)

theorem extra_tag (q:Query):extraTag q=true↔tag q=2 ∨ tag q=3 ∨ tag q=36 ∨ tag q=45 ∨ tag q=46:=by simp [extraTag]

theorem extra_empty (q:Query) (yes:extraTag q=true):decodePublic q=none:=by
 have eqs:=(extra_tag q).mp yes
 unfold decodePublic htDecode;dsimp only
 change (if forestKind (tag q) then _ else if tag q=24 then _ else if tag q=28 then _ else if tag q=32 then _ else none)=none
 rcases eqs with h|h|h|h|h <;>simp [h,forestKind]

theorem extra_free [DecidableEq Vertex] (t:Table Vertex) (q:Query) (hs:extraTag q=true)
 (s:Cache Vertex) (v:(BitVec 256×Cache Vertex)×Nat) (out:v∈support (billed t (cached single decodePublic kind q s))):v.2=0:=by
 rw [billed_cached t _ _ _ q s v out];split
 · rfl
 · simp [action,extra_empty q hs,Action.weight]

/-- Record eligible raw calls while executing them. Each such SHA uses one
ordinary budget slot; disclosures and silent guesses remain charged separately. -/
def meter {A:Type} (p:OracleComp Effects A):Nat→OracleComp Effects (A×Nat):=
 OracleComp.construct (fun x n=>pure (x,n)) (fun q _ next n=>match q with
 | .inl r=>do let v←sha r;next v (n+(extraTag r).toNat)
 | .inr d=>do let v←label d;next v n) p

theorem joint_charge [DecidableEq Vertex] {A:Type} (t:Table Vertex) (p:OracleComp Effects A) (Q n:Nat)
 (s:Cache Vertex) (ready:Ready s.seen) (v:((Option A×Nat)×Cache Vertex)×Nat)
 (out:v∈support (billed t (tracked single kind (meter (limited p Q) n) s))):
 v.2+maxWeight*v.1.1.2≤maxWeight*(Q+n):=by
 induction p using OracleComp.inductionOn generalizing Q n s v with
 | pure x=>simp only [limited,construct_pure,meter,construct_pure,tracked,construct_pure,billed_pure,mem_support_pure_iff] at out
           obtain rfl:=out;simp;exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     cases Q with
     | zero=>simp only [limited,construct_query_bind,meter,construct_pure,tracked,construct_pure,billed_pure,mem_support_pure_iff] at out
             obtain rfl:=out;simp
     | succ k=>
       simp only [limited,construct_query_bind,sha,meter,tracked,billed_bind,mem_support_bind_iff,support_map] at out
       obtain ⟨⟨⟨y,s'⟩,spent⟩,first,⟨⟨rest,used⟩,later,rfl⟩⟩:=out
       obtain ⟨fresh,upper⟩:=cached_paid t r s ready ((y,s'),spent) first
       have tailCharge:=ih y k (n+(extraTag r).toNat) s' fresh (rest,used) later
       cases ee:extraTag r with
       | false=>simp only [ee,Bool.toNat_false,Nat.add_zero] at tailCharge
                have plus:=Nat.add_le_add tailCharge upper
                simpa only [Nat.succ_add,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using plus
       | true=>have free:=extra_free t r ee s ((y,s'),spent) first
               change spent=0 at free;subst spent
               simpa only [ee,Bool.toNat_true,Nat.add_zero,Nat.succ_add,Nat.add_assoc,Nat.add_one,Nat.add_succ] using tailCharge
   | inr d=>
     have bill:billed t (reveal d)=pure (t d,0):=rfl
     simp only [limited,construct_query_bind,label,meter,tracked,billed_bind,bill,pure_bind,support_map] at out
     obtain ⟨⟨rest,used⟩,got,rfl⟩:=out
     exact ih (t d) Q n _ (grow _ ready _ (t d)) (rest,used) got

#print axioms joint_charge
end
end ShrincsGolfCandidate.Caps2833.Security.Fence
end
