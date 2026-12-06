import ShrincsGolfCandidate.Caps2833.Security.ReadStep
import ShrincsGolfCandidate.Caps2833.Security.NarrowSites
import ShrincsGolfCandidate.Caps2833.Security.NarrowSigner
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

private theorem fixed_sticky {D:Type} [DecidableEq D] (g:Table D) (res:Residual) (q:(Blind D).Domain)
 (st:Record D) (z:(Blind D).Range q × (Record D×Bool))
 (got:z∈support (((fixedMonitor g res) q).run (st,true))) : z.2.2=true := by
   rcases q with ((((coin|req)|(site|trial))|⟨req,target⟩))
   all_goals simp only [fixedMonitor,records,StateT.run,Bool.true_or,mem_support_pure_iff,support_map] at got
   · obtain ⟨_,_,rfl⟩:=got;rfl
   all_goals subst z;rfl

theorem flag_persists {D A:Type} [DecidableEq D] (g:Table D) (res:Residual) (p:OracleComp (Blind D) A)
 (st:Record D) (z:A×(Record D×Bool))
 (got:z∈support ((simulateQ (fixedMonitor g res) p).run (st,true))) : z.2.2=true := by
   induction p using OracleComp.inductionOn generalizing st z with
   | pure x=>simp only [simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at got;subst z;rfl
   | query_bind q k ih=>
     simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at got
     obtain ⟨⟨x,seen,b⟩,head,tail⟩:=got
     have eq:=fixed_sticky g res q st (x,seen,b) head
     change b=true at eq;subst b
     exact ih x seen z tail

def walk {D A:Type} [DecidableEq D] (paired:Query→Bool) (dec:Decode D) (kind:Query→Form)
  (p:OracleComp HashSpec A) : Cache D→OracleComp (Blind D) (A×Cache D) :=
  OracleComp.construct (fun x s=>pure (x,s))
    (fun q _ next s=>do let (y,s')←cached paired dec kind q s;next y s') p

/-- All adaptive SHA continuations, including verifier failures, run against one
fixed planted hash on clean executions.  A repeated address never draws again. -/
theorem walk_clean {D A:Type} [DecidableEq D] (g:Table D) (res:Residual) (paired:Query→Bool) (dec:Decode D)
  (kind:Query→Form) (p:OracleComp HashSpec A) (s:Cache D)
  (ok:s.Correct g (canonical g dec (fun q=>(res q).1)))
  (z:(A×Cache D)×(Record D×Bool))
  (got:z∈support ((simulateQ (fixedMonitor g res) (walk paired dec kind p s)).run (s.seen,false)))
  (clean:z.2.2=false) :
  z.1.1=evalWithAnswerFn (canonical g dec (fun q=>(res q).1)) p ∧
  z.1.2.Correct g (canonical g dec (fun q=>(res q).1)) ∧ z.2.1=z.1.2.seen := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x=>
    simp only [walk,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at got
    subst z;exact ⟨rfl,ok,rfl⟩
  | query_bind q k ih=>
    obtain ⟨y,s',flag,head,close⟩:=cached_clean g res paired dec kind q s ok
    simp only [walk,construct_query_bind,simulateQ_bind,StateT.run_bind,head,pure_bind] at got
    change z∈support ((simulateQ (fixedMonitor g res) (walk paired dec kind (k y) s')).run (s'.seen,flag)) at got
    cases flag with
    | true=>have impossible:=flag_persists g res _ s'.seen z got;rw [clean] at impossible;contradiction
    | false=>
      obtain ⟨eq,ok'⟩:=close rfl
      subst y
      exact ih _ s' ok' z got clean

#print axioms flag_persists
#print axioms walk_clean
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

structure StateOk (t:Table Vertex) (x:Chain) (k:Nat) (seen:Record Vertex):Prop where
 ready:Ready seen
 sound:Sound t seen
 floor:Floor x k seen

theorem StateOk.initial (t:Table Vertex) (x:Chain):StateOk t x x.cap (opened t):=
 ⟨Hydrate.initial t,Hydrate.sound t,Floor.initial t x⟩

theorem cacheOk [DecidableEq Vertex] {t:Table Vertex} {x:Chain} {k:Nat} (bound:k≤x.cap)
  (res:Residual) (paired:Query→Bool) (kind:Query→Form) (q:Query) (s:Cache Vertex)
  (ok:StateOk t x k s.seen) (flag:Bool) (z:(BitVec 256×Cache Vertex)×(Record Vertex×Bool))
  (run:z∈support ((simulateQ (fixedMonitor t res) (cached paired decodePublic kind q s)).run (s.seen,flag))):
    StateOk t x k z.1.2.seen ∧ z.2.1=z.1.2.seen:=by
  classical
  cases prev:s.memo q with
  | some v=>
    simp only [cached,prev,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at run
    subst z;exact ⟨ok,rfl⟩
  | none=>
    simp only [cached,prev,simulateQ_bind,StateT.run_bind,commit_fixed,pure_bind,simulateQ_pure,
      StateT.run_pure,mem_support_pure_iff] at run
    subst z
    let a:=action paired decodePublic q s.seen
    exact ⟨⟨ok.ready.record t a,action_sound t s.seen ok.sound a,ok.floor.record bound t ok.sound paired q⟩,rfl⟩

theorem walkOk [DecidableEq Vertex] {A:Type} {t:Table Vertex} {x:Chain} {k:Nat} (bound:k≤x.cap)
  (res:Residual) (paired:Query→Bool) (kind:Query→Form) (p:OracleComp HashSpec A) (s:Cache Vertex)
  (ok:StateOk t x k s.seen) (flag:Bool) (z:(A×Cache Vertex)×(Record Vertex×Bool))
  (run:z∈support ((simulateQ (fixedMonitor t res) (walk paired decodePublic kind p s)).run (s.seen,flag))):
    StateOk t x k z.1.2.seen ∧ z.2.1=z.1.2.seen:=by
  induction p using OracleComp.inductionOn generalizing s flag z with
  | pure v=>
    simp only [walk,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at run
    subst z;exact ⟨ok,rfl⟩
  | query_bind q cont ih=>
    simp only [walk,construct_query_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
    obtain ⟨⟨⟨reply,next⟩,record,b⟩,first,tail⟩:=run
    obtain ⟨pres,eq⟩:=cacheOk bound res paired kind q s ok flag _ first
    change record=next.seen at eq
    subst record
    exact ih reply next pres b z tail

#print axioms cacheOk
#print axioms walkOk
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

structure Served where
 pos:Position
 layer:Fin 4
 rank:Nat

def Served.cuts (a:Served):List Cut:=signerCuts a.pos a.layer a.rank
def Served.sameSite (a:Served) (p:Position) (l:Fin 4):Prop:=
 a.layer=l ∧ treeId a.pos a.layer=treeId p l ∧ leafId a.pos a.layer=leafId p l

theorem served_same {a:Served} {p:Position} {l:Fin 4}
   {i:Fin (params (route p) l.val).len} {j:Fin (params (route a.pos) a.layer.val).len}
   (eq:sameChain (actual p l i) (actual a.pos a.layer j)):
    a.sameSite p l ∧ j.val=i.val ∧ route a.pos=route p:=by
  change l=a.layer ∧ treeId p l=treeId a.pos a.layer ∧ leafId p l=leafId a.pos a.layer ∧ i.val=j.val at eq
  obtain ⟨hl,ht,hf,hi⟩:=eq
  have side (p:Position) (l:Fin 4):region l.val (treeId p l) (leafId p l)=route p:=(region_real p l _).trans (leafClass p l)
  exact ⟨⟨hl.symm,ht.symm,hf.symm⟩,hi.symm,by rw [←side a.pos a.layer,←side p l,ht,hf,hl]⟩

theorem floor_isolated (p:Position) (l:Fin 4) (i:Fin (params (route p) l.val).len)
    (log:List Served) (unused:∀a∈log,¬a.sameSite p l):
    minimum (actual p l i) ((params (route p) l.val).cap i.val) (log.flatMap Served.cuts)=
      (params (route p) l.val).cap i.val:=by
 apply minimum_fresh
 intro c hc pair
 obtain ⟨a,old,cast⟩:=List.mem_flatMap.mp hc
 obtain ⟨j,rfl⟩:=List.mem_ofFn.mp cast
 exact unused a old (served_same pair).1

theorem minimum_lower (x:Chain) (base d:Nat) (cs:List Cut) (low:d≤base)
    (floor:∀c∈cs,sameChain x c.chain→d≤c.phase):d≤minimum x base cs:=by
 induction cs generalizing base with
 | nil=>exact low
 | cons c cs ih=>
   rw [minimum]
   apply ih
   · split
     next eq=>exact Nat.le_min.mpr ⟨low,floor c (List.mem_cons_self ..) eq⟩
     next=>exact low
   · exact fun a h=>floor a (List.mem_cons_of_mem _ h)

theorem signed_floor (p:Position) (l:Fin 4) (i:Fin (params (route p) l.val).len) (honest:Nat) (log:List Served)
    (det:∀a∈log,a.sameSite p l→a.rank=honest):
    digits (params (route p) l.val) honest i.val≤minimum (actual p l i) ((params (route p) l.val).cap i.val) (log.flatMap Served.cuts):=by
 apply minimum_lower _ _ _ _ (digits_le ..)
 intro c hc pair
 obtain ⟨a,old,cast⟩:=List.mem_flatMap.mp hc
 obtain ⟨j,rfl⟩:=List.mem_ofFn.mp cast
 obtain ⟨same,idx,rt⟩:=served_same pair
 have val:=det a old same
 change _≤digits (params (route a.pos) a.layer.val) a.rank j.val
 rw [idx,val,rt,same.1]

theorem history_unsigned (p:Position) (l:Fin 4) (rank:Nat) (valid:rank<(params (route p) l.val).words)
    (s:Record Vertex) (log:List Served) (unused:∀a∈log,¬a.sameSite p l)
    (record:∀i:Fin (params (route p) l.val).len,Floor (actual p l i)
      (minimum (actual p l i) ((params (route p) l.val).cap i.val) (log.flatMap Served.cuts)) s):¬CutsRead p l rank s:=by
 apply unsigned _ _ _ valid
 intro i;simpa only [floor_isolated p l i log unused] using record i

theorem history_target (p:Position) (l:Fin 4) (honest sibling v carry rank quotient:Nat)
    (good:honest<(params (route p) l.val).words) (found:readRank (params (route p) l.val) v=some (carry,rank))
    (sib:quotient*(params (route p) l.val).divisor+carry=sibling) (s:Record Vertex) (reads:CutsRead p l rank s)
    (log:List Served) (det:∀a∈log,a.sameSite p l→a.rank=honest)
    (record:∀i:Fin (params (route p) l.val).len,Floor (actual p l i)
      (minimum (actual p l i) ((params (route p) l.val).cap i.val) (log.flatMap Served.cuts)) s):
    v=1+(sibling%(params (route p) l.val).divisor)*(params (route p) l.val).words+honest:=
 signed_target p l honest sibling v carry rank quotient good found sib s reads
   (fun i=>(record i).weaken (signed_floor p l i honest log det))

#print axioms history_unsigned
#print axioms history_target
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

structure DisclosureState (t:Table Vertex) (log:List Served) (seen:Record Vertex):Prop where
 ready:Ready seen
 sound:Sound t seen
 cuts:∀x:Chain,x.Real→Floor x (minimum x x.cap (log.flatMap Served.cuts)) seen

theorem DisclosureState.initial (t:Table Vertex):DisclosureState t [] (opened t):=
 ⟨Hydrate.initial t,Hydrate.sound t,fun x _=>Floor.initial t x⟩

theorem minimum_append (x:Chain) (n:Nat) (a b:List Cut):
    minimum x n (a++b)=minimum x (minimum x n a) b:=by
 induction a generalizing n with
 | nil=>rfl
 | cons c cs ih=>simp only [List.cons_append,minimum,ih]

theorem install_more [DecidableEq Vertex] {t:Table Vertex} {seen:Record Vertex} (ok:Sound t seen) (sites:List Vertex):
    Extends seen (install t sites seen):=by
  intro d v eq
  by_cases mem:d∈sites
  · rw [install,if_pos mem,ok d v eq]
  · simpa [install,mem] using eq

theorem install_sound [DecidableEq Vertex] {t:Table Vertex} {seen:Record Vertex} (ok:Sound t seen) (sites:List Vertex):
    Sound t (install t sites seen):=by
  intro d v ex
  by_cases mem:d∈sites
  · simpa only [install,if_pos mem,Option.some.injEq,eq_comm] using ex
  · exact ok d v (by simpa only [install,if_neg mem] using ex)

theorem Ready.expose [DecidableEq Vertex] {t:Table Vertex} {s:Record Vertex} (h:Ready s) (xs:List Vertex):
    Ready (install t xs s):=by
  intro d active;by_cases m:d∈xs <;>simp [install,m,h _ active]

theorem DisclosureState.signed [DecidableEq Vertex] {t:Table Vertex} {log:List Served} {s:Record Vertex}
    (st:DisclosureState t log s) (receipt:Served):
    DisclosureState t (log++[receipt]) (install t (receipt.cuts.map Cut.vertex) s):=by
  refine ⟨st.ready.expose _,install_sound st.sound _,?_⟩
  intro x real
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,minimum_append]
  exact minimum_floor t x real s _ (st.cuts x real) (minimum_le ..) receipt.cuts

theorem DisclosureState.extra [DecidableEq Vertex] {t:Table Vertex} {log:List Served} {s:Record Vertex}
    (st:DisclosureState t log s) (xs:List Vertex) (only:∀v∈xs,Extra v):
    DisclosureState t log (install t xs s):=
  ⟨st.ready.expose xs,install_sound st.sound xs,fun x real=>(st.cuts x real).extra t xs only⟩

theorem DisclosureState.walk [DecidableEq Vertex] {A:Type} {t:Table Vertex} {log:List Served} (s:Cache Vertex)
    (st:DisclosureState t log s.seen) (res:Residual) (paired:Query→Bool) (kind:Query→Form)
    (p:OracleComp HashSpec A) (flag:Bool) (z:(A×Cache Vertex)×(Record Vertex×Bool))
    (run:z∈support ((simulateQ (fixedMonitor t res) (walk paired decodePublic kind p s)).run (s.seen,flag))):
    DisclosureState t log z.1.2.seen ∧ z.2.1=z.1.2.seen:=by
  have every (x:Chain) (real:x.Real):StateOk t x (minimum x x.cap (log.flatMap Served.cuts)) z.1.2.seen ∧ z.2.1=z.1.2.seen:=
    walkOk (minimum_le ..) res paired kind p s ⟨st.ready,st.sound,st.cuts x real⟩ flag z run
  let p0:Position:=(0,0)
  let c:Fin (params (route p0) (0:Fin 4).val).len:=⟨0,by decide⟩
  obtain ⟨one,synced⟩:=every (actual p0 0 c) (real_actual p0 0 c)
  exact ⟨⟨one.ready,one.sound,fun x real=>(every x real).1.floor⟩,synced⟩

theorem DisclosureState.unsigned {t:Table Vertex} {log:List Served} {s:Record Vertex}
    (st:DisclosureState t log s) (p:Position) (l:Fin 4) (rank:Nat) (good:rank<(params (route p) l.val).words)
    (unused:∀a∈log,¬a.sameSite p l):¬CutsRead p l rank s:=by
  apply history_unsigned p l rank good s log unused
  intro i
  simpa only [actual_cap] using st.cuts (actual p l i) (real_actual p l i)

theorem DisclosureState.target {t:Table Vertex} {log:List Served} {s:Record Vertex}
    (st:DisclosureState t log s) (p:Position) (l:Fin 4) (honest sibling v carry rank quotient:Nat)
    (good:honest<(params (route p) l.val).words) (found:readRank (params (route p) l.val) v=some (carry,rank))
    (sib:quotient*(params (route p) l.val).divisor+carry=sibling) (reads:CutsRead p l rank s)
    (det:∀a∈log,a.sameSite p l→a.rank=honest):
    v=1+(sibling%(params (route p) l.val).divisor)*(params (route p) l.val).words+honest:=by
  apply history_target p l honest sibling v carry rank quotient good found sib s reads log det
  intro i
  simpa only [actual_cap] using st.cuts (actual p l i) (real_actual p l i)

#print axioms DisclosureState.signed
#print axioms DisclosureState.walk
#print axioms DisclosureState.target
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def ExtMemo (old new:Memory):Prop:=∀q y,old q=some y→new q=some y

private theorem cached_step {D:Type} [DecidableEq D] (g:Table D) (res:Residual) (paired:Query→Bool) (dec:Decode D)
  (kind:Query→Form) (q:Query) (s:Cache D)
  (correct:s.Correct g (canonical g dec (fun q=>(res q).1))) (origins:Origins g dec kind res s) :
  ∃ (y:BitVec 256) (s':Cache D) (flag:Bool),
     (simulateQ (fixedMonitor g res) (cached paired dec kind q s)).run (s.seen,false)=pure ((y,s'),s'.seen,flag) ∧
     (flag=false→Origins g dec kind res s' ∧ ExtMemo s.memo s'.memo ∧ s'.memo q=some y) := by
   classical
   cases prev:s.memo q with
   | some v=>exact ⟨v,s,false,by simp [cached,prev,simulateQ_pure,StateT.run_pure],fun _=>⟨origins,fun _ _ h=>h,prev⟩⟩
   | none=>
    let a:=action paired dec q s.seen
    let y:=a.out g (fun q=>(res q).1) q
    let next:Cache D:=⟨a.record g s.seen,Function.update s.memo q (some y)⟩
    refine ⟨y,next,(a.silentBit g s.seen || a.outputBit g (kind q) (res q)),?_,?_⟩
    · simp only [cached,prev,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,commit_fixed,pure_bind,Bool.false_or,y,a,next]
    · intro clean
      have c₁:¬a.silent g s.seen:=fun e=>by simp only [(a.silentBit_iff g s.seen).mpr e,Bool.true_or,Bool.true_eq_false] at clean
      have c₂:¬a.outputHit g (kind q) (res q):=fun e=>by simp only [(a.outputBit_iff g (kind q) (res q)).mpr e,Bool.or_true,Bool.true_eq_false] at clean
      refine ⟨origins_insert g paired dec q s kind res y origins correct.1 c₁ c₂,?_,Function.update_self ..⟩
      intro k v h;by_cases e:k=q
      · subst k;rw [prev] at h;contradiction
      · simpa only [next,Function.update_of_ne e] using h

/-- All SHA queries actually made by this continuation occupy the final shared
cache, where their historical inputs and mismatching output tags can be audited. -/
theorem traced {D A:Type} [DecidableEq D] (g:Table D) (res:Residual) (paired:Query→Bool) (dec:Decode D)
  (kind:Query→Form) (p:OracleComp HashSpec A) (s:Cache D)
  (ok:s.Correct g (canonical g dec (fun q=>(res q).1))) (origin:Origins g dec kind res s)
  (z:(A×Cache D)×(Record D×Bool))
  (got:z∈support ((simulateQ (fixedMonitor g res) (walk paired dec kind p s)).run (s.seen,false)))
  (clean:z.2.2=false) :
  Origins g dec kind res z.1.2 ∧ ExtMemo s.memo z.1.2.memo ∧
    ∀q∈SecretRead.reads (canonical g dec (fun q=>(res q).1)) p,
      z.1.2.memo q=some (canonical g dec (fun q=>(res q).1) q) := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x=>
    simp only [walk,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at got
    subst z;exact ⟨origin,fun _ _ e=>e,by simp [SecretRead.reads]⟩
  | query_bind q k ih=>
    obtain ⟨y,s',flag,head,close⟩:=cached_step g res paired dec kind q s ok origin
    obtain ⟨y₂,s₂,b₂,h₂,cor⟩:=cached_clean g res paired dec kind q s ok
    rw [head] at h₂
    have result:((y,s'),s'.seen,flag)=((y₂,s₂),s₂.seen,b₂):=by simpa only [pure_inj] using h₂
    simp only [Prod.mk.injEq] at result
    obtain ⟨⟨rfl,rfl⟩,_,rfl⟩:=result
    simp only [walk,construct_query_bind,simulateQ_bind,StateT.run_bind,head,pure_bind] at got
    change z∈support ((simulateQ (fixedMonitor g res) (walk paired dec kind (k y) s')).run (s'.seen,flag)) at got
    cases flag with
    | true=>have impossible:=flag_persists g res _ s'.seen z got;rw [clean] at impossible;contradiction
    | false=>
      obtain ⟨rfl,sound⟩:=cor rfl
      obtain ⟨o,m,now⟩:=close rfl
      obtain ⟨final,ext,seen⟩:=ih _ s' sound o z got clean
      refine ⟨final,fun j v hj=>ext j v (m j v hj),?_⟩
      intro j hj
      change j∈_::_ at hj
      rcases List.mem_cons.mp hj with rfl|old
      · exact ext _ _ now
      · exact seen _ old

#print axioms traced
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end
